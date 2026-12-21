import CubicalOpenNatStrongNormalization
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.ParameterizedNatMotive

open BoundSides (CubeSub)
open RecursiveAnnotatedNat (Environment)
open OpenNatElimination (Source SourceEnv Step Steps)

universe u

/-- The actual Nat context extension retains the ambient parameter at
each cube. The numeral itself is constant under geometric substitution. -/
abbrev contextNat (context : Presheaf.{0}) : Presheaf.{0} where
  At d := context.At d × Nat
  restrict value sub := (context.restrict value.1 sub, value.2)
  identity value := Prod.ext (context.identity value.1) rfl
  compose value first next := Prod.ext (context.compose value.1 first next) rfl
  congruent := by
    intro d e value first next same
    exact Prod.ext (context.congruent value.1 same) rfl

def extendMap {new context : Presheaf.{0}} (change : Map new context) :
    Map (contextNat new) (contextNat context) where
  apply pair := (change.apply pair.1, pair.2)
  natural pair sub := Prod.ext (change.natural pair.1 sub) rfl

structure Methods {context : Presheaf.{0}} (motive : Displayed.{0,u} (contextNat context)) where
  zero : ∀ {d}, (parameter : context.At d) → motive.fibre (parameter, 0)
  step : ∀ {d} (parameter : context.At d) (predecessor : Nat),
    motive.fibre (parameter, predecessor) → motive.fibre (parameter, predecessor+1)
  zero_natural : ∀ {d e} (parameter : context.At d) (sub : CubeSub d e),
    motive.restrict (zero parameter) sub = zero (context.restrict parameter sub)
  step_natural : ∀ {d e} (parameter : context.At d) (predecessor : Nat)
    (result : motive.fibre (parameter, predecessor)) (sub : CubeSub d e),
    motive.restrict (step parameter predecessor result) sub =
      step (context.restrict parameter sub) predecessor (motive.restrict result sub)

namespace Methods

variable {context : Presheaf.{0}} {motive : Displayed.{0,u} (contextNat context)}
  (methods : Methods motive)

def evaluate (parameter : context.At d) : (n : Nat) → motive.fibre (parameter, n)
  | 0 => methods.zero parameter
  | n+1 => methods.step parameter n (evaluate parameter n)

theorem evaluate_natural (parameter : context.At d) (n : Nat) (sub : CubeSub d e) :
    motive.restrict (methods.evaluate parameter n) sub =
      methods.evaluate (context.restrict parameter sub) n := by
  induction n with
  | zero => exact methods.zero_natural parameter sub
  | succ n ih => simp only [evaluate, methods.step_natural, ih]

def sectionMap : Map (contextNat context) motive.total where
  apply pair := ⟨pair, methods.evaluate pair.1 pair.2⟩
  natural pair sub := Sigma.ext rfl (heq_of_eq (methods.evaluate_natural pair.1 pair.2 sub))

private theorem zero_congr {first next : context.At d} (same : first = next) :
    HEq (methods.zero first) (methods.zero next) := by
  subst next
  rfl

private theorem step_congr {first next : context.At d} (same : first = next) {n : Nat}
    {left : motive.fibre (first, n)} {right : motive.fibre (next, n)} (equal : HEq left right) :
    HEq (methods.step first n left) (methods.step next n right) := by
  subst next
  cases equal
  rfl

/-- Method reindexing works over an arbitrary natural parameter map,
with the actual displayed transport in the two method naturality laws. -/
def reindex {new : Presheaf.{0}} (change : Map new context) :
    Methods (motive.reindex (extendMap change)) where
  zero parameter := methods.zero (change.apply parameter)
  step parameter := methods.step (change.apply parameter)
  zero_natural parameter sub := eq_of_heq
    ((motive.reindex_restrict_heq (extendMap change) (parameter := (parameter, 0)) (methods.zero (change.apply parameter)) sub).trans
      ((heq_of_eq (methods.zero_natural (change.apply parameter) sub)).trans (methods.zero_congr (change.natural parameter sub))))
  step_natural parameter n result sub := eq_of_heq
    ((motive.reindex_restrict_heq (extendMap change) (parameter := (parameter, n+1)) (methods.step (change.apply parameter) n result) sub).trans
      ((heq_of_eq (methods.step_natural (change.apply parameter) n result sub)).trans
        (methods.step_congr (change.natural parameter sub)
          (motive.reindex_restrict_heq (extendMap change) (parameter := (parameter, n)) result sub).symm)))

theorem evaluate_reindex {new : Presheaf.{0}} (change : Map new context) (parameter : new.At d) (n : Nat) :
    (methods.reindex change).evaluate parameter n = methods.evaluate (change.apply parameter) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (methods.step (change.apply parameter) n) ih

def compile (parameter : context.At d) : (n : Nat) → ReadyCuts.Rooted (motive.fibre (parameter, n))
  | 0 => .atom (methods.zero parameter)
  | n+1 => (compile parameter n).map (methods.step parameter n)

theorem compile_value (parameter : context.At d) (n : Nat) :
    (methods.compile parameter n).canonical = methods.evaluate parameter n := by
  induction n with
  | zero => exact ReadyCuts.Rooted.canonical_atom _
  | succ n ih => simp only [compile, ReadyCuts.Rooted.canonical_map, evaluate, ih]

/-- First read back the open index, then compute the dependent value in
its actual fibre. Rearranging cuts in the index does not change that fibre. -/
def compileSource (parameter : context.At d) (term : Source d scope) (values : Environment scope) :
    ReadyCuts.Rooted (motive.fibre (parameter, term.normalize.eval values)) :=
  methods.compile parameter (term.normalize.eval values)

theorem compileSource_terminal (parameter : context.At d) (term : Source d scope) (values : Environment scope)
    {state : ReadyCuts.State (methods.compileSource parameter term values).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (methods.compileSource parameter term values).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := methods.compileSource parameter term values
    (state.values graph.root).map (cast graph.resultType) =
      some (methods.evaluate parameter (term.normalize.eval values)) :=
  ((methods.compileSource parameter term values).terminal_value reaches terminal).trans
    (congrArg some (methods.compile_value parameter _))

def read (parameter : context.At d) (term : Source d scope) (values : Environment scope) : motive.total.At d :=
  methods.sectionMap.apply (parameter, term.normalize.eval values)

theorem read_index (parameter : context.At d) (term : Source d scope) (values : Environment scope) :
    (methods.read parameter term values).1 = (parameter, term.eval values) :=
  congrArg (fun n => (parameter, n)) (term.normalize_sound values)

theorem read_steps (parameter : context.At d) {first next : Source d scope} (path : Steps first next)
    (values : Environment scope) : methods.read parameter first values = methods.read parameter next values := by
  unfold read
  rw [(OpenNatElimination.steps_conversion path).normalize]

theorem read_natural (parameter : context.At d) (term : Source d scope) (values : Environment scope)
    (sub : CubeSub d e) :
    motive.total.restrict (methods.read parameter term values) sub =
      methods.read (context.restrict parameter sub) (term.reindex sub) values := by
  unfold read
  rw [methods.sectionMap.natural, term.normalize_reindex]

theorem read_plug (parameter : context.At d) (term : Source d a) (arguments : SourceEnv d a b)
    (values : Environment b) :
    methods.read parameter (term.plug arguments) values =
      methods.read parameter term (fun name => (arguments name).eval values) := by
  unfold read
  apply congrArg (fun n => methods.sectionMap.apply (parameter, n))
  have rewritten := term.normalize_plug arguments (OpenNatElimination.Normal.variable : OpenNatElimination.NormalEnv b b)
  change (term.plug arguments).normalize = term.normalizeWith (fun name => (arguments name).normalize) at rewritten
  rw [rewritten]
  rw [term.normalizeWith_sound, term.normalize_sound]
  apply congrArg term.eval
  funext name
  exact (arguments name).normalize_sound values

theorem read_reindex {new : Presheaf.{0}} (change : Map new context)
    (parameter : new.At d) (term : Source d scope) (values : Environment scope) :
    ((motive.reindexFamilyMap (extendMap change)).value.apply ((methods.reindex change).read parameter term values)) =
      methods.read (change.apply parameter) term values := by
  exact congrArg (fun value : motive.fibre (change.apply parameter, term.normalize.eval values) =>
    (⟨(change.apply parameter, term.normalize.eval values), value⟩ : motive.total.At d))
    (methods.evaluate_reindex change parameter _)

end Methods

namespace Example

private abbrev indexed : Displayed (contextNat PresheafNat.naturals) where
  fibre pair := Fin (pair.1 + (pair.2 + 1))
  restrict value _ := value
  identity _ := HEq.rfl
  compose _ _ _ := HEq.rfl
  congruent := by intros; exact HEq.rfl

private def methods : Methods indexed where
  zero parameter := ⟨parameter, Nat.lt_succ_self _⟩
  step _ _ previous := previous.succ
  zero_natural _ _ := rfl
  step_natural _ _ _ _ := rfl

private def index : Source 1 1 := .eliminate (.var 0) .zero (.succ (.var 0))

#guard (methods.read 4 index (fun _ => 3)).2.val == 7
#guard ((methods.reindex PresheafNat.successor).read 4 index (fun _ => 3)).2.val == 8

end Example
end NatCubical.Glue.Sections.ParameterizedNatMotive
