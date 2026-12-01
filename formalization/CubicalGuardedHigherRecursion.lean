import CubicalHigherCodeTemplate
import CubicalGuardedPathReadback

namespace NatCubical.HigherRecursion.Guarded

open BoundSides (CubeSub Dimension)
open Glue.Sections (GeneratedGuard Extent)
open Glue.Sections.NormalCodeComparison (Recipe)
open Glue.Sections.GuardedReadback (endpointGuard)
open Glue.Sections.FibreAxes (specialize)

private theorem corePrint_reindex (t : Term Γ d A) (sub : CubeSub d e) :
    (t.reindex sub).normalizeWithEta.result.print = t.normalizeWithEta.result.print := by
  rw [Term.normalizeWithEta_reindex, Term.print_reindex]

/-- A finite priority program whose every alternative is an indexed ordinary
term. Ordinary term formers combine programs without choosing a chart. -/
inductive Program (Γ : List Ty) (d : Nat) (A : Ty) where
  | pure : Term Γ d A → Program Γ d A
  | choose : GeneratedGuard d → Program Γ d A → Program Γ d A → Program Γ d A

namespace Program

def pick (sub : CubeSub d e) : Program Γ d A → Term Γ d A
  | .pure t => t
  | .choose guard yes no => if guard.check sub then yes.pick sub else no.pick sub

def read (p : Program Γ d A) (sub : CubeSub d e) : Term Γ e A := (p.pick sub).reindex sub

def reindex (sub : CubeSub d e) : Program Γ d A → Program Γ e A
  | .pure t => .pure (t.reindex sub)
  | .choose guard yes no => .choose (guard.reindex sub) (yes.reindex sub) (no.reindex sub)

def termCode (d : Nat) (term : Term Γ d A) : Recipe d :=
  .fixed (CodeTemplate.encode d term.normalizeWithEta.result.print)

def toRecipe : Program Γ d A → Recipe d
  | .pure t => termCode d t
  | .choose guard yes no => .choose guard yes.toRecipe no.toRecipe

theorem toRecipe_read (p : Program Γ d A) (sub : CubeSub d e) :
    p.toRecipe.read sub = (CodeTemplate.encode d (p.read sub).normalizeWithEta.result.print).read sub := by
  induction p with
  | pure t => simp [toRecipe, termCode, Recipe.read, read, pick, corePrint_reindex]
  | choose guard yes no hy hn =>
    by_cases h : guard.check sub = true
    · have selected : (Program.choose guard yes no).pick sub = yes.pick sub := by
        rw [pick, ite_eq_left h]
      have selectedRecipe : (.choose guard yes.toRecipe no.toRecipe : Recipe d).read sub = yes.toRecipe.read sub := by
        rw [Recipe.read, ite_eq_left h]
      change (.choose guard yes.toRecipe no.toRecipe : Recipe d).read sub = _
      rw [selectedRecipe, read, selected]
      exact hy
    · have selected : (Program.choose guard yes no).pick sub = no.pick sub := by
        rw [pick, ite_eq_right h]
      have selectedRecipe : (.choose guard yes.toRecipe no.toRecipe : Recipe d).read sub = no.toRecipe.read sub := by
        rw [Recipe.read, ite_eq_right h]
      change (.choose guard yes.toRecipe no.toRecipe : Recipe d).read sub = _
      rw [selectedRecipe, read, selected]
      exact hn

theorem toRecipe_reindex (p : Program Γ d A) (sub : CubeSub d e) :
    (p.reindex sub).toRecipe = p.toRecipe.reindex sub := by
  induction p with
  | pure t => simp [reindex, toRecipe, termCode, Recipe.reindex, corePrint_reindex,
      CodeTemplate.encode_eq_under_reindex]
  | choose guard yes no hy hn => simp [reindex, toRecipe, Recipe.reindex, hy, hn]

theorem pick_reindex (p : Program Γ d A) (sub : CubeSub d e) (later : CubeSub e f) :
    (p.reindex sub).pick later = (p.pick (sub.thenDo later)).reindex sub := by
  induction p with
  | pure => rfl
  | choose guard yes no hy hn =>
    rw [reindex, pick, pick, guard.check_reindex]
    split <;> assumption

theorem pick_congruent (p : Program Γ d A) {first next : CubeSub d e}
    (same : Glue.Sections.CubeEquivalent first next) : p.pick first = p.pick next := by
  induction p with
  | pure => rfl
  | choose guard yes no hy hn =>
    rw [pick, pick, guard.check_congruent same]
    split <;> assumption

private theorem compareConv (first next : Term Γ d A) :
    first.normalizeWithEta.result.print = next.normalizeWithEta.result.print ↔
      ExtensionalConversion first next := by
  rw [← checkConversionWithEta_iff]
  simp [checkConversionWithEta]

/-- Exact finite comparison over every signed map through the ambient face,
after all steps of ordinary typed reduction and functional/product eta. -/
def check (mask : Dimension d) (first next : Program Γ d A) : Bool :=
  Recipe.checkEquality mask first.toRecipe next.toRecipe

theorem check_iff (mask : Dimension d) (first next : Program Γ d A) :
    check mask first next = true ↔
      ∀ {e} (sub : CubeSub d e), (Extent.formula mask).holds sub →
        ExtensionalConversion (first.read sub) (next.read sub) := by
  unfold check
  rw [Recipe.checkEquality_iff]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro sub
  apply imp_congr_right
  intro _
  rw [toRecipe_read, toRecipe_read, CodeTemplate.reads_eq_iff]
  exact compareConv _ _

theorem check_reindex {mask : Dimension d} {first next : Program Γ d A}
    (same : check mask first next = true) (sub : CubeSub d e) :
      check (mask.subst sub) (first.reindex sub) (next.reindex sub) = true := by
  unfold check at *
  rw [toRecipe_reindex, toRecipe_reindex]
  exact Recipe.checkEquality_reindex same sub

theorem check_reads_congruent {p : Program Γ d A} {first next : CubeSub d e}
    (same : Glue.Sections.CubeEquivalent first next) :
    ExtensionalConversion (p.read first) (p.read next) := by
  apply (compareConv _ _).mp
  unfold read
  rw [corePrint_reindex, corePrint_reindex, pick_congruent p same]

def bind (f : Term Γ d A → Program Δ d B) : Program Γ d A → Program Δ d B
  | .pure t => f t
  | .choose guard yes no => .choose guard (yes.bind f) (no.bind f)

def map (f : Term Γ d A → Term Δ d B) (p : Program Γ d A) : Program Δ d B :=
  p.bind (fun t => .pure (f t))

theorem pick_bind (p : Program Γ d A) (f : Term Γ d A → Program Δ d B) (sub : CubeSub d e) :
    (p.bind f).pick sub = (f (p.pick sub)).pick sub := by
  induction p with
  | pure t => rfl
  | choose guard yes no hy hn =>
    cases active : guard.check sub
    · simpa [bind, pick, active] using hn
    · simpa [bind, pick, active] using hy

theorem pick_map (p : Program Γ d A) (f : Term Γ d A → Term Δ d B) (sub : CubeSub d e) :
    (p.map f).pick sub = f (p.pick sub) :=
  pick_bind p (fun t => .pure (f t)) sub

def lam (body : Program (A :: Γ) d B) : Program Γ d (.arrow A B) :=
  body.map Term.lam

def app (function : Program Γ d (.arrow A B)) (argument : Program Γ d A) : Program Γ d B :=
  function.bind fun f => argument.map (Term.app f)

def pair (first : Program Γ d A) (next : Program Γ d B) : Program Γ d (.product A B) :=
  first.bind fun a => next.map (Term.pair a)

def first (p : Program Γ d (.product A B)) : Program Γ d A :=
  p.map Term.first

def second (p : Program Γ d (.product A B)) : Program Γ d B :=
  p.map Term.second

def eliminate (input : Program Γ d .nat) (atZero : Program Γ d A)
    (method : Program Γ d (.arrow .nat (.arrow A A))) : Program Γ d A :=
  input.bind fun i => atZero.bind fun z => method.map (Term.eliminate i z)

theorem read_lam (body : Program (A :: Γ) d B) (sub : CubeSub d e) :
    (body.lam).read sub = .lam (body.read sub) := by
  simp only [lam, read, pick_map, Term.reindex]

theorem read_app (function : Program Γ d (.arrow A B)) (argument : Program Γ d A) (sub : CubeSub d e) :
    (function.app argument).read sub = .app (function.read sub) (argument.read sub) := by
  simp only [app, read, pick_bind, pick_map, Term.reindex]

theorem read_pair (first : Program Γ d A) (next : Program Γ d B) (sub : CubeSub d e) :
    (first.pair next).read sub = .pair (first.read sub) (next.read sub) := by
  simp only [pair, read, pick_bind, pick_map, Term.reindex]

theorem read_first (p : Program Γ d (.product A B)) (sub : CubeSub d e) :
    p.first.read sub = .first (p.read sub) := by
  simp only [first, read, pick_map, Term.reindex]

theorem read_second (p : Program Γ d (.product A B)) (sub : CubeSub d e) :
    p.second.read sub = .second (p.read sub) := by
  simp only [second, read, pick_map, Term.reindex]

theorem read_eliminate (input : Program Γ d .nat) (atZero : Program Γ d A)
    (method : Program Γ d (.arrow .nat (.arrow A A))) (sub : CubeSub d e) :
    (input.eliminate atZero method).read sub =
      .eliminate (input.read sub) (atZero.read sub) (method.read sub) := by
  simp only [eliminate, read, pick_bind, pick_map, Term.reindex]

def subst (env : Environment Γ Δ d) (p : Program Γ d A) : Program Δ d A :=
  p.map (Term.subst env)

theorem read_subst (p : Program Γ d A) (env : Environment Γ Δ d) (sub : CubeSub d e) :
    (p.subst env).read sub = (p.read sub).subst (fun {_} name => (env name).reindex sub) := by
  simp only [subst, read, pick_map, Term.subst_reindex]

theorem check_subst {mask : Dimension d} {first next : Program Γ d A}
    (same : check mask first next = true) (env : Environment Γ Δ d) :
    check mask (first.subst env) (next.subst env) = true := by
  apply (check_iff _ _ _).mpr
  intro e sub face
  rw [read_subst, read_subst]
  exact .subst _ ((check_iff mask first next).mp same sub face)

/-- Partial endpoint computations, with the interior program retained at
cubes that do not force either endpoint. Guards remain in the resulting
ordinary program when it is combined with an ordinary eliminator. -/
def endpointFallback (position : Dimension d) (atZero atOne interior : Program Γ d A) : Program Γ d A :=
  .choose (endpointGuard position false) atZero (.choose (endpointGuard position true) atOne interior)

private theorem endpoint_disjoint (position : Dimension d) (sub : CubeSub d e)
    (zero : (endpointGuard position false).extent.holds sub)
    (one : (endpointGuard position true).extent.holds sub) : False := by
  let valuation : CCHMGeometry.Literal → Bool := fun _ => false
  exact Bool.noConfusion ((zero valuation).symm.trans (one valuation))

theorem endpointFallback_read_zero (position : Dimension d) (atZero atOne interior : Program Γ d A)
    (sub : CubeSub d e) (active : (endpointGuard position false).extent.holds sub) :
    (endpointFallback position atZero atOne interior).read sub = atZero.read sub := by
  simp [endpointFallback, read, pick, (GeneratedGuard.check_iff ..).mpr active]

theorem endpointFallback_read_one (position : Dimension d) (atZero atOne interior : Program Γ d A)
    (sub : CubeSub d e) (active : (endpointGuard position true).extent.holds sub) :
    (endpointFallback position atZero atOne interior).read sub = atOne.read sub := by
  have zero : (endpointGuard position false).check sub = false := by
    cases h : (endpointGuard position false).check sub
    · rfl
    · exact (endpoint_disjoint position sub ((GeneratedGuard.check_iff ..).mp h) active).elim
  simp [endpointFallback, read, pick, zero, (GeneratedGuard.check_iff ..).mpr active]

theorem endpointFallback_read_interior (position : Dimension d) (atZero atOne interior : Program Γ d A)
    (sub : CubeSub d e) (zero : (endpointGuard position false).check sub = false)
    (one : (endpointGuard position true).check sub = false) :
    (endpointFallback position atZero atOne interior).read sub = interior.read sub := by
  simp [endpointFallback, read, pick, zero, one]

/-- Path beta on a presented guarded line is specialization of its genuine
fresh dimension, including the dimensions occurring in branch tests. -/
def pathBeta (line : Program Γ (d+1) A) (position : Dimension d) : Program Γ d A :=
  line.reindex (specialize position)

theorem read_reindex (p : Program Γ d A) (sub : CubeSub d e) (later : CubeSub e f) :
    ExtensionalConversion ((p.reindex sub).read later) (p.read (sub.thenDo later)) := by
  apply (compareConv _ _).mp
  unfold read
  rw [corePrint_reindex, corePrint_reindex, pick_reindex, corePrint_reindex]

theorem pathBeta_natural (line : Program Γ (d+1) A) (position : Dimension d)
    (sub : CubeSub d e) (later : CubeSub e f) :
    ExtensionalConversion (((line.pathBeta position).reindex sub).read later)
      (((line.reindex sub.lift).pathBeta (position.subst sub)).read later) := by
  have left := read_reindex (line.pathBeta position) sub later
  have right := read_reindex (line.reindex sub.lift) (specialize (position.subst sub)) later
  have leftLine := read_reindex line (specialize position) (sub.thenDo later)
  have rightLine := read_reindex line sub.lift ((specialize (position.subst sub)).thenDo later)
  rw [← Glue.Sections.cube_compose, Glue.Sections.PathLine.Member.specialize_restrict,
    Glue.Sections.cube_compose] at leftLine
  exact .trans left (.trans leftLine (.symm (.trans right rightLine)))

def checkEndpoints (line : Program Γ (d+1) A) (atZero atOne : Program Γ d A) : Bool :=
  check .top (line.reindex (CubeSub.close false)) atZero &&
    check .top (line.reindex (CubeSub.close true)) atOne

private theorem specialize_forced (position : Dimension d) (side : Bool) (sub : CubeSub d e)
    (active : (endpointGuard position side).extent.holds sub) :
    Glue.Sections.CubeEquivalent ((specialize position).thenDo sub) ((CubeSub.close side).thenDo sub) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  cases side <;> exact active valuation

/-- A checked endpoint annotation agrees with the actual scoped higher-term
beta reduct even when a signed refinement makes the endpoint true. -/
theorem pathBeta_onEndpoint (line : Program Γ (d+1) A) (endpoint : Program Γ d A)
    (side : Bool) (accepted : check .top (line.reindex (CubeSub.close side)) endpoint = true)
    (position : Dimension d) (sub : CubeSub d e)
    (active : (endpointGuard position side).extent.holds sub) :
    ExtensionalConversion ((line.pathBeta position).read sub) (endpoint.read sub) := by
  have written := (check_iff _ _ _).mp accepted sub (by rfl)
  unfold pathBeta
  exact .trans (read_reindex line (specialize position) sub)
    (.trans (check_reads_congruent (p := line) (specialize_forced position side sub active))
      (.trans (.symm (read_reindex line (CubeSub.close side) sub)) written))

/-- The two priorities have identical typed normal readings on every
generalized cube. This remains true after mixing with the ordinary term
formers, so choosing the available endpoint never bypasses the line beta. -/
theorem endpointPriority_check (line : Program Γ (d+1) A) (atZero atOne : Program Γ d A)
    (accepted : checkEndpoints line atZero atOne = true) (position : Dimension d) :
    check .top (endpointFallback position atZero atOne (line.pathBeta position))
      (line.pathBeta position) = true := by
  obtain ⟨zeroOK, oneOK⟩ := Bool.and_eq_true_iff.mp accepted
  apply (check_iff _ _ _).mpr
  intro e sub _
  by_cases zero : (endpointGuard position false).extent.holds sub
  · rw [endpointFallback_read_zero _ _ _ _ _ zero]
    exact .symm (pathBeta_onEndpoint line atZero false zeroOK position sub zero)
  by_cases one : (endpointGuard position true).extent.holds sub
  · rw [endpointFallback_read_one _ _ _ _ _ one]
    exact .symm (pathBeta_onEndpoint line atOne true oneOK position sub one)
  have notChecked (side : Bool) (inactive : ¬(endpointGuard position side).extent.holds sub) :
      (endpointGuard position side).check sub = false := by
    cases checked : (endpointGuard position side).check sub
    · rfl
    · exact (inactive ((GeneratedGuard.check_iff ..).mp checked)).elim
  rw [endpointFallback_read_interior _ _ _ _ _ (notChecked false zero) (notChecked true one)]
  exact .refl _

theorem check_app_arg {first next : Program Γ d A} {mask : Dimension d}
    (same : check mask first next = true) (function : Program Γ d (.arrow A B)) :
    check mask (function.app first) (function.app next) = true := by
  apply (check_iff _ _ _).mpr
  intro e sub active
  rw [read_app, read_app]
  obtain ⟨common, left, right⟩ := ((check_iff _ _ _).mp same sub active).joinable
  let f := function.read sub
  exact (joinWithEta_iff_conversion _ _).mp
    ⟨f.app common,
      left.lift (Term.app f) (fun move => .single (move.appArg f)),
      right.lift (Term.app f) (fun move => .single (move.appArg f))⟩

namespace Example

private def coordinate : Dimension 1 := .literal 0 true

private def number (n : Nat) : Term Γ d .nat := Term.zero.addOffset n

private def low : Program [] 1 .nat := .pure (number 1)
private def high : Program [] 1 .nat := .pure (number 2)

private def line : Program [] 2 .nat :=
  .choose (endpointGuard (.literal 0 true) false) (.pure (number 1)) (.pure (number 2))

private def twice : Program [] 1 (.arrow .nat .nat) :=
  .pure (.lam (.succ (.succ (.var .here))))

private def application : Program [] 1 .nat :=
  twice.app (endpointFallback coordinate low high (line.pathBeta coordinate))

private theorem lineEndpoints : checkEndpoints line low high = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply (check_iff _ _ _).mpr
    intro e sub _
    have active := (GeneratedGuard.check_iff (endpointGuard (.literal 0 true) false) _).mpr
      (by intro valuation; rfl : (endpointGuard (.literal 0 true) false).extent.holds
        ((CubeSub.close false : CubeSub 2 1).thenDo sub))
    unfold read
    rw [pick_reindex]
    simp only [line, low, pick, active, ite_true]
    exact .refl _
  · apply (check_iff _ _ _).mpr
    intro e sub _
    have inactive : (endpointGuard (.literal 0 true) false).check ((CubeSub.close true : CubeSub 2 1).thenDo sub) =
        false := by
      cases h : (endpointGuard (.literal 0 true) false).check ((CubeSub.close true : CubeSub 2 1).thenDo sub)
      · rfl
      · exact Bool.noConfusion (((GeneratedGuard.check_iff ..).mp h) (fun _ => false))
    unfold read
    rw [pick_reindex]
    simp only [line, high, pick, inactive, Bool.false_eq_true, ite_false]
    exact .refl _

#guard !(checkEndpoints line high low)

example : check .top (endpointFallback coordinate low high (line.pathBeta coordinate)) (line.pathBeta coordinate) =
    true := endpointPriority_check line low high lineEndpoints coordinate

-- The generic result agrees with four; an actual endpoint changes the
-- argument before the ordinary lambda is evaluated.
#guard checkConversionWithEta (application.read CubeSub.identity) (number 4)
#guard checkConversionWithEta (application.read (fun _ => .bottom : CubeSub 1 0)) (number 3)
#guard !(check .top application (.pure (number 4)))

private def variableFun : Term [.arrow .nat .nat] 1 (.arrow .nat .nat) := .var .here
private def etaExpanded : Term [.arrow .nat .nat] 1 (.arrow .nat .nat) :=
  .lam (.app variableFun.weaken (.var .here))

#guard check .top (.choose (endpointGuard coordinate false) (.pure etaExpanded) (.pure variableFun))
  (.pure variableFun)

end Example

end Program
end NatCubical.HigherRecursion.Guarded
