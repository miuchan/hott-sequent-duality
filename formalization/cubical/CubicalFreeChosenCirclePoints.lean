import CubicalFreeChosenCircle
import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.FreeChosenCirclePoints

open BoundSides (CubeSub Dimension Profile profileDimension)
open NatCubical.DependentVectors (CircleAtom)
open NatCubical.DependentVectors.RecursiveCircle
  (Expr SystemTyped systemTyped_reindex systemTyped_hcomp_iff endpoint_lt_box)
open FreeCircleInterpretation (terminal forget Compatible node)
open FreeChosenCircle (Algebra Syntax Rows Valid ValidRows Cube observe ext)
open ScheduledCircleSystems (WholeRow systemExtent systemExtent_iff systemExtent_allowed gluedWall_onRow)

private theorem bottom_false (sub : CubeSub d e) : ¬ (Extent.formula (.bottom : Dimension d)).holds sub :=
  fun impossible => Bool.noConfusion impossible

private def noSides (family : Presheaf.{0}) : Wall family (Extent.formula (.bottom : Dimension d)) where
  value sub active := False.elim (bottom_false sub active)
  natural sub _ active _ := False.elim (bottom_false sub active)
  congruent := by
    intro e sub next _ active _
    exact False.elim (bottom_false sub active)

/-- The empty homogeneous box on the indicated cap. -/
def emptyBox (family : Presheaf.{0}) (cap : family.At d) : Box (forget.{0,0} family) d where
  parameter := PUnit.unit
  extent := Extent.formula .bottom
  cap := cap
  side := noSides family
  capAt := rfl
  sideAt _ _ := rfl
  lower sub active := False.elim (bottom_false sub active)

theorem emptyAllowed (family : Presheaf.{0}) (cap : family.At d) :
    Cofibrations.original.allows (emptyBox family cap).extent :=
  ⟨.bottom, rfl⟩

/-- At dimension zero every generalized cube is a weakening of the
generic point. An extent missing the generic point is empty. -/
private theorem extent_zero_empty (extent : Extent 0) (missing : ¬ extent.holds CubeSub.identity) :
    extent = Extent.formula (.bottom : Dimension 0) := by
  apply Extent.ext_holds
  intro e sub
  refine ⟨fun here => False.elim (missing ?_), fun impossible => False.elim (bottom_false sub impossible)⟩
  let close : CubeSub e 0 := fun _ => .bottom
  have same : sub.thenDo close = CubeSub.identity := funext fun name => name.elim0
  exact same ▸ extent.stable here close

private theorem cube_zero_right (sub : CubeSub d 0) :
    sub.thenDo (CubeSub.identity : CubeSub 0 0) = sub :=
  cube_right_identity sub

theorem pulled_empty {family : Presheaf.{0}} (box : Box (forget.{0,0} family) d) (sub : CubeSub d 0)
    (off : ¬ box.extent.holds sub) :
    box.pull sub = emptyBox family (family.restrict box.cap sub) := by
  have extent : (box.pull sub).extent = Extent.formula (.bottom : Dimension 0) :=
    extent_zero_empty _ (fun claims => off (cube_zero_right sub ▸ claims))
  apply Box.ext_components
  · rfl
  · exact extent
  · rfl
  · intro e next _ active
    exact False.elim (bottom_false next active)

def depthValue (alg : Algebra) : Nat → alg.space.At 0
  | 0 => alg.point
  | n+1 => alg.kan.compose (emptyBox alg.space (depthValue alg n)) (emptyAllowed _ _)

private theorem any_profile0 (profile : Profile 0) : profile = [] := by
  cases profile with
  | nil => rfl
  | cons literal _ => exact literal.1.elim0

private theorem identity0 : (Fin.elim0 : CubeSub 0 0) = CubeSub.identity :=
  funext fun name => name.elim0

private theorem atom_zero (alg : Algebra) (atom : CircleAtom 0) :
    (alg.interpreter.eliminate (.atom atom)).value = alg.point := by
  rw [alg.interpreter.eliminate_atom]
  have base : alg.interpreter.methods.atomValue (.base : CircleAtom 0) = alg.point := by
    change alg.space.restrict alg.point Fin.elim0 = _
    rw [identity0, alg.space.identity]
  cases atom with
  | base => exact base
  | loop dimension =>
    have eq := (CircleAtom.loop dimension).observe_sound []
    rw [NatCubical.DependentVectors.RecursiveCircle.closed_loop_observe] at eq
    exact (FreeCircleInterpretation.atom_points_sound alg.interpreter.methods eq).trans base

/-- For the original checked syntax, its closed depth already has
exactly the same reading in every chosen Kan Circle algebra. -/
theorem old_closed (alg : Algebra) : (term : Expr 0) → SystemTyped term →
    (alg.interpreter.eliminate term).value = depthValue alg term.closedDepth
  | .atom atom, _ => by rw [Expr.closedDepth]; exact atom_zero alg atom
  | .hcomp cap .empty, typed => by
    let original := FreeCircleInterpretation.node (alg.interpreter.hcompCompatibility typed)
    let fuel := max cap.height 0
    have capTyped := ((systemTyped_hcomp_iff _ _).mp typed).1.1
    have capBudget : cap.height ≤ fuel := Nat.le_max_left _ _
    have sameCap : (alg.interpreter.evaluate fuel cap).base = depthValue alg cap.closedDepth := by
      have capValue := (alg.interpreter.budget_independent cap capTyped capBudget (Nat.le_refl _))
      have idBase : (alg.interpreter.eliminate cap).base = (alg.interpreter.eliminate cap).value :=
        (alg.interpreter.eliminate cap).atBase.symm
      exact (congrArg ScheduledCircleMotive.Outcome.base capValue).trans
        (idBase.trans (old_closed alg cap capTyped))
    have sameBox : original.baseBox = emptyBox alg.space (depthValue alg cap.closedDepth) := by
      apply Box.ext_components
      · rfl
      · rfl
      · exact sameCap
      · intro e sub old new
        exact False.elim (bottom_false sub new)
    rw [alg.interpreter.eliminate_hcomp typed, Expr.closedDepth]
    exact ((original.outcome alg.kan alg.interpreter.motiveKan).atBase).trans
      (alg.kan.compose_equal sameBox (systemExtent_allowed _) (emptyAllowed _ _))
  | .hcomp cap (.cons chart line rest), typed => by
    let entries := NatCubical.DependentVectors.RecursiveCircle.Rows.cons chart line rest
    let row : Profile 0 × Expr 1 := (chart, line)
    have listed : row ∈ entries.entries := List.mem_cons_self
    have visible : (Extent.formula (profileDimension chart)).holds (CubeSub.identity : CubeSub 0 0) := by
      rw [any_profile0 chart]
      rfl
    have reads := alg.interpreter.eliminate_on_row typed row listed CubeSub.identity visible
    rw [alg.space.identity, alg.space.identity] at reads
    have endpointTyped := ((systemTyped_hcomp_iff cap entries).mp typed).1.2 row listed |>.1.2.2
    rw [Expr.closedDepth]
    exact reads.trans (old_closed alg (line.endpoint true) endpointTyped)
termination_by term _ => term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact endpoint_lt_box (cap := cap) listed true

theorem old_at (alg : Algebra) (term : Expr d) (checked : SystemTyped term) (probe : CubeSub d 0) :
    alg.space.restrict (alg.interpreter.eliminate term).value probe =
      depthValue alg (term.reindex probe).closedDepth :=
  (alg.interpreter.eliminate_natural term checked probe).trans
    (old_closed alg (term.reindex probe) (systemTyped_reindex term checked probe))

def firstSide (probe : CubeSub d 0) : Rows d → Option (Syntax (d+1))
  | .nil => none
  | .cons guard line tail =>
    if (GeneratedGuard.face (profileDimension guard)).check probe then some line else firstSide probe tail

private theorem firstSide_smaller (probe : CubeSub d 0) : (rows : Rows d) → {line : Syntax (d+1)} →
    firstSide probe rows = some line → sizeOf line < sizeOf rows
  | .nil, _, found => by contradiction
  | .cons guard term tail, line, found => by
    unfold firstSide at found
    split at found
    · cases Option.some.inj found
      simp_wf
      omega
    · have lower := firstSide_smaller probe tail found
      simp_wf
      omega
termination_by structural rows _ _ => rows

private theorem firstSide_sound (alg : Algebra) (probe : CubeSub d 0) : (rows : Rows d) →
    (checked : ValidRows rows) → {line : Syntax (d+1)} → firstSide probe rows = some line →
    Valid line ∧ ∃ row ∈ rows.read alg, row.face.holds probe ∧ row.line = line.read alg
  | .nil, _, _, found => by contradiction
  | .cons guard written tail, checked, line, found => by
    cases checked with
    | cons head rest =>
      unfold firstSide at found
      split at found
      · next visible =>
        cases Option.some.inj found
        exact ⟨head, ⟨⟨profileDimension guard, written.read alg⟩, List.mem_cons_self,
          (GeneratedGuard.check_iff (.face (profileDimension guard)) probe).mp visible, rfl⟩⟩
      · obtain ⟨typed, row, listed, active, read⟩ := firstSide_sound alg probe tail rest found
        exact ⟨typed, ⟨row, List.mem_cons_of_mem _ listed, active, read⟩⟩
termination_by structural rows _ _ _ => rows

private theorem firstSide_none (alg : Algebra) (probe : CubeSub d 0) : (rows : Rows d) →
    firstSide probe rows = none → ¬ (systemExtent (rows.read alg)).holds probe
  | .nil, _, active => bottom_false probe active
  | .cons guard line rest, skipped, active => by
    unfold firstSide at skipped
    change ((Extent.formula (profileDimension guard)).holds probe ∨
      (systemExtent (rest.read alg)).holds probe) at active
    split at skipped
    · contradiction
    · next rejected =>
      rcases active with onHead | onTail
      · exact rejected ((GeneratedGuard.check_iff (.face (profileDimension guard)) probe).mpr onHead)
      · exact firstSide_none alg probe rest skipped onTail
termination_by structural rows _ _ => rows

/-- The depth computation runs on written syntax and a closed probe.
It evaluates just the selected upper side, or prepends a dormant box. -/
def depthAt : {d : Nat} → Syntax d → CubeSub d 0 → Nat
  | _, .seed term _, probe => (term.reindex probe).closedDepth
  | _, .pull sub body, probe => depthAt body (sub.thenDo probe)
  | _, .hcomp cap rows, probe =>
    match found : firstSide probe rows with
    | none => depthAt cap probe + 1
    | some line => depthAt line (probe.lift.thenDo (CubeSub.close true))
termination_by _ term _ => sizeOf term
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    have smaller := firstSide_smaller probe rows found
    omega

/-- Every closed probe of the entire semantically generated syntax
has the same depth interpretation in every actual chosen model. -/
theorem depthAt_sound (alg : Algebra) :
    ∀ {d : Nat} (term : Syntax d) (_checked : Valid term) (probe : CubeSub d 0),
      alg.space.restrict (term.read alg) probe = depthValue alg (depthAt term probe)
  | _, .seed term typed, _, probe => by
    rw [depthAt]
    exact old_at alg term typed probe
  | _, .pull sub body, checked, probe => by
    cases checked with
    | pull _ valid =>
      rw [depthAt]
      exact (alg.space.compose (body.read alg) sub probe).trans (depthAt_sound alg body valid _)
  | _, .hcomp cap rows, checked, probe => by
    cases checked with
    | hcomp capTyped sidesTyped laws =>
      let native := node (laws alg)
      have read := Syntax.hcomp_read alg cap rows (laws alg)
      rw [depthAt, read]
      cases found : firstSide probe rows with
      | none =>
        have missing := firstSide_none alg probe rows found
        have empty := pulled_empty native.baseBox probe missing
        have lower := depthAt_sound alg cap capTyped probe
        have capRead : alg.space.restrict native.baseBox.cap probe = depthValue alg (depthAt cap probe) := lower
        exact (alg.kan.natural native.baseBox (systemExtent_allowed _) probe).trans
          ((alg.kan.compose_equal empty _ (emptyAllowed _ _)).trans
            (congrArg (fun value => alg.kan.compose (emptyBox alg.space value) (emptyAllowed _ _)) capRead))
      | some line =>
        obtain ⟨lineTyped, row, listed, active, sameLine⟩ := firstSide_sound alg probe rows sidesTyped found
        let present := (systemExtent_iff _ probe).mpr ⟨row, listed, active⟩
        have selected := alg.kan.onSide native.baseBox (systemExtent_allowed _) probe present
        have wall := gluedWall_onRow (laws alg).overlap listed probe active present
        have endpoint := depthAt_sound alg line lineTyped (probe.lift.thenDo (CubeSub.close true))
        exact selected.trans ((congrArg (fun value => alg.space.restrict value (CubeSub.close true)) wall).trans
          ((congrArg (fun value => alg.space.restrict (alg.space.restrict value probe.lift) (CubeSub.close true))
            sameLine).trans ((alg.space.compose _ _ _).trans endpoint)))
termination_by _ term _ _ => sizeOf term
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    have smaller := firstSide_smaller probe rows found
    omega

namespace Counting

open VertexLabelKernel (Vertex pre vertexSub evaluate evaluate_subst pre_congruent vertex_square)

def space : Presheaf.{0} where
  At d := Vertex d → Nat
  restrict value sub v := value (pre sub v)
  identity _ := rfl
  compose value first next := by
    funext vertex
    apply congrArg value
    funext name
    exact (evaluate_subst (first name) next vertex).symm
  congruent := by
    intro d e value first next same
    exact funext fun vertex => congrArg value (pre_congruent same vertex)

private noncomputable def pick (box : Box (forget.{0,0} space) d) (vertex : Vertex d) : Nat := by
  classical
  exact if active : box.extent.holds (vertexSub vertex) then
    (box.side.endpoint true).value (vertexSub vertex) active Fin.elim0
  else box.cap vertex + 1

private theorem atVertex (vertex : Vertex d) : pre (vertexSub vertex) Fin.elim0 = vertex := by
  funext name
  change evaluate Fin.elim0 ((vertexSub vertex) name) = vertex name
  cases h : vertex name <;>
    simp [VertexLabelKernel.vertexSub, NatCubical.DependentVectors.RecursiveCircle.booleanVertexSub,
      CubeSub.fromBasic, evaluate, h]

/-- A chosen native Kan algebra that increments the cap at every
dormant closed probe and obeys the given upper side at a visible probe. -/
noncomputable def kan : Kan Cofibrations.original (forget.{0,0} space) where
  compose box _ := pick box
  atUpper _ _ := rfl
  natural box _ sub := by
    funext vertex
    classical
    let old := vertexSub (pre sub vertex)
    let next := sub.thenDo (vertexSub vertex)
    have same : CubeEquivalent next old := vertex_square sub vertex
    change (if h : box.extent.holds old then
        (box.side.endpoint true).value old h Fin.elim0 else box.cap (pre sub vertex) + 1) =
      (if h : box.extent.holds next then
        (box.side.endpoint true).value next h Fin.elim0 else box.cap (pre sub vertex) + 1)
    by_cases present : box.extent.holds old
    · have reads := (box.extent.congruent same).mpr present
      rw [dite_eq_left present, dite_eq_left reads]
      exact congrFun ((box.side.endpoint true).congruent same reads present).symm Fin.elim0
    · have missing := fun onNext => present ((box.extent.congruent same).mp onNext)
      rw [dite_eq_right present, dite_eq_right missing]
  full box _ whole := by
    funext vertex
    let name := vertexSub vertex
    have visible : box.extent.holds name := cube_left_identity name ▸ (box.extent.stable whole name)
    unfold pick
    rw [dite_eq_left visible]
    have restriction := (box.side.endpoint true).natural CubeSub.identity name whole (box.extent.stable whole name)
    have equal := congrFun restriction Fin.elim0
    change (box.side.endpoint true).value CubeSub.identity whole (pre name Fin.elim0) =
      (box.side.endpoint true).value (CubeSub.identity.thenDo name) _ Fin.elim0 at equal
    rw [atVertex vertex] at equal
    have equivalent : CubeEquivalent (CubeSub.identity.thenDo name) name := by
      rw [cube_left_identity]
      exact fun _ _ => rfl
    exact (equal.trans (congrFun
      ((box.side.endpoint true).congruent equivalent (box.extent.stable whole name) visible)
        Fin.elim0)).symm

noncomputable def algebra : Algebra :=
  ⟨space, kan, fun _ => 0, fun _ => 0, fun _ => rfl⟩

theorem depthValue_exact : ∀ n : Nat, depthValue algebra n Fin.elim0 = n
  | 0 => rfl
  | n+1 => by
    change pick (emptyBox space (depthValue algebra n)) Fin.elim0 = _
    unfold pick
    erw [dite_eq_right (bottom_false (vertexSub (Fin.elim0 : Vertex 0)))]
    exact congrArg (·+1) (depthValue_exact n)

end Counting

/-- Computable normal code on the entire semantic quotient in
dimension zero. The well-definedness proof uses the separating algebra. -/
def code (point : Cube 0) : Nat :=
  Quotient.lift (fun term : FreeChosenCircle.Checked 0 => depthAt term.val CubeSub.identity) (by
    intro first next equal
    have coincide : ∀ alg : Algebra, first.val.read alg = next.val.read alg := equal
    have left := depthAt_sound Counting.algebra first.val first.property CubeSub.identity
    have right := depthAt_sound Counting.algebra next.val next.property CubeSub.identity
    rw [Counting.algebra.space.identity] at left right
    have measured := congrFun (left.symm.trans ((coincide Counting.algebra).trans right)) Fin.elim0
    rw [Counting.depthValue_exact, Counting.depthValue_exact] at measured
    exact measured) point

/-- Every closed semantic class is determined in every actual model by
the same computed code. -/
theorem observe_code (alg : Algebra) (point : Cube 0) :
    observe alg point = depthValue alg (code point) := by
  refine Quotient.inductionOn point ?_
  intro term
  have read := depthAt_sound alg term.val term.property CubeSub.identity
  rw [alg.space.identity] at read
  exact read

private def normalTree : Nat → FreeChosenCircle.Checked 0
  | 0 =>
    let checked := NatCubical.DependentVectors.RecursiveCircle.systemTyped_atom (.base : CircleAtom 0)
    ⟨.seed (.atom .base) checked, .seed _ checked⟩
  | n+1 =>
    let subtree := normalTree n
    ⟨.hcomp subtree.val .nil, .hcomp subtree.property .nil (fun alg => by
      constructor
      · intro old impossible
        cases impossible
      · intro old impossible
        cases impossible)⟩

/-- Write the normal representative using the literal empty constructor. -/
def normal (n : Nat) : Cube 0 := Quotient.mk _ (normalTree n)

theorem code_normal : ∀ n : Nat, code (normal n) = n
  | 0 => by
    change depthAt (.seed (.atom .base) _) CubeSub.identity = _
    rw [depthAt, Expr.reindex, Expr.closedDepth]
  | n+1 => by
    change depthAt (.hcomp (normalTree n).val .nil) CubeSub.identity = _
    rw [depthAt]
    change depthAt (normalTree n).val CubeSub.identity + 1 = _
    exact congrArg (·+1) (code_normal n)

theorem normal_code (point : Cube 0) : normal (code point) = point := by
  apply ext
  intro alg
  rw [observe_code alg (normal (code point)), code_normal, observe_code alg point]

theorem code_eq_iff (first next : Cube 0) : code first = code next ↔ first = next :=
  ⟨fun same => (normal_code first).symm.trans ((congrArg normal same).trans (normal_code next)), congrArg code⟩

/-- Effective equality for all closed cubes of the actual initial
Circle, not merely for images of the original syntactic checker. -/
def decideClosed (first next : Cube 0) : Decidable (first = next) :=
  decidable_of_iff (code first = code next) (code_eq_iff first next)

theorem closed_probe_code (term : Syntax d) (checked : Valid term) (probe : CubeSub d 0) :
    code (FreeChosenCircle.substitute (Quotient.mk _ ⟨term, checked⟩ : Cube d) probe) = depthAt term probe := by
  change depthAt (.pull probe term) CubeSub.identity = _
  rw [depthAt, cube_right_identity]

end NatCubical.Glue.Sections.FreeChosenCirclePoints
