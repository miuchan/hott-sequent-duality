import CubicalMixedSubstitution
import CubicalSymbolicAnnotatedNat

namespace NatCubical.Glue.Sections.SymbolicMixedNat

open BoundSides (CubeSub)
open ReflectedTelescope (Telescope)
open MixedSubstitution (Code)
open RecursiveAnnotatedNat (Environment Term)
open PresheafNat (naturals)

variable {source target : Presheaf.{0}} {map : Map source target} {telescope : Telescope target count}

/-- A raw numeral index can refer to an actual typed field of a
possibly heterogeneous target telescope. -/
structure Binding {target : Presheaf.{0}} (telescope : Telescope target count) where
  index : Fin count
  numeral : Map (telescope.field index).type.family.total naturals

def Binding.value (binding : Binding telescope) (environment : target.At d) : Nat :=
  binding.numeral.apply ((telescope.field binding.index).member.apply environment)

theorem Binding.value_restrict (binding : Binding telescope) (environment : target.At d) (sub : CubeSub d e) :
    binding.value (target.restrict environment sub) = binding.value environment :=
  (((telescope.field binding.index).member.thenMap binding.numeral).natural environment sub).symm

def Binding.compile (binding : Binding telescope) (substitution : Code source telescope map) (point : source.At d) :
    ReadyCuts.Rooted Nat :=
  let field := telescope.field binding.index
  let lifted := field.pull map
  let project := (lifted.type.family.reindexFamilyMap lifted.parameter).value
  (substitution.compileLookup binding.index point).map (fun member => binding.numeral.apply (project.apply member))

theorem Binding.compile_canonical (binding : Binding telescope) (substitution : Code source telescope map)
    (point : source.At d) :
    (binding.compile substitution point).canonical = binding.value (map.apply point) := by
  let field := (telescope.field binding.index).pull map
  let project := (field.type.family.reindexFamilyMap field.parameter).value
  exact (ReadyCuts.Rooted.canonical_map _ _).trans
    ((congrArg (fun member => binding.numeral.apply (project.apply member))
      (substitution.compileLookup_canonical binding.index point)).trans
      (congrArg binding.numeral.apply
        ((field.type.family.reindexLift field.parameter).lift_value point (field.member.apply point)
          (field.atParameter point))))

private def collect : (count : Nat) → (Fin count → ReadyCuts.Rooted Nat) → ReadyCuts.Rooted (Environment count)
  | 0, _ => .atom Fin.elim0
  | count+1, field =>
    (field 0).map₂ (collect count (fun slot => field slot.succ)) (fun first rest => Fin.cases first rest)

private theorem collect_canonical (fields : Fin count → ReadyCuts.Rooted Nat) :
    (collect count fields).canonical = fun index => (fields index).canonical := by
  induction count with
  | zero =>
    unfold collect
    rw [ReadyCuts.Rooted.canonical_atom]
    funext index
    exact Fin.elim0 index
  | succ count ih =>
    unfold collect
    rw [ReadyCuts.Rooted.canonical_map₂, ih]
    funext index
    exact Fin.cases rfl (fun _ => rfl) index

def valuationGraph (bindings : Fin variables → Binding telescope) (substitution : Code source telescope map)
    (point : source.At d) : ReadyCuts.Rooted (Environment variables) :=
  collect variables (fun index => (bindings index).compile substitution point)

def valuation (bindings : Fin variables → Binding telescope) (environment : target.At d) : Environment variables :=
  fun index => (bindings index).value environment

theorem valuationGraph_canonical (bindings : Fin variables → Binding telescope) (substitution : Code source telescope map)
    (point : source.At d) :
    (valuationGraph bindings substitution point).canonical = valuation bindings (map.apply point) := by
  unfold valuationGraph valuation
  rw [collect_canonical]
  exact funext (fun index => (bindings index).compile_canonical substitution point)

private def readChecked (term : Term variables d) (valid : term.symbolicCheck = true)
    (environment : Environment variables) : Nat :=
  (term.symbolicDerivation valid environment).compile.canonical.val.2

private theorem readChecked_eq (term : Term variables d) (valid : term.symbolicCheck = true)
    (environment : Environment variables) :
    readChecked term valid environment = term.read environment :=
  congrArg (fun value : AnnotatedJudgementCheck.natFamily.At d => (value.2 : Nat))
    (term.symbolicDerivation valid environment).compile.canonical.property

/-- Resolve the actual selected variables, then execute the certified
recursive derivation for that valuation. -/
def run (term : Term variables d) (valid : term.symbolicCheck = true)
    (bindings : Fin variables → Binding telescope) (substitution : Code source telescope map)
    (point : source.At d) : ReadyCuts.Rooted Nat :=
  (valuationGraph bindings substitution point).map (readChecked term valid)

theorem run_canonical (term : Term variables d) (valid : term.symbolicCheck = true)
    (bindings : Fin variables → Binding telescope) (substitution : Code source telescope map)
    (point : source.At d) :
    (run term valid bindings substitution point).canonical = term.read (valuation bindings (map.apply point)) :=
  (ReadyCuts.Rooted.canonical_map _ _).trans
    ((congrArg (readChecked term valid) (valuationGraph_canonical bindings substitution point)).trans
      (readChecked_eq term valid (valuation bindings (map.apply point))))

theorem run_terminal (term : Term variables d) (valid : term.symbolicCheck = true)
    (bindings : Fin variables → Binding telescope) (substitution : Code source telescope map)
    (point : source.At d) {state : ReadyCuts.State (run term valid bindings substitution point).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (run term valid bindings substitution point).program) state)
    (finished : ReadyCuts.Terminal state) :
    let graph := run term valid bindings substitution point
    (state.values graph.root).map (cast graph.resultType) = some (term.read (valuation bindings (map.apply point))) :=
  ((run term valid bindings substitution point).terminal_value reached finished).trans
    (congrArg some (run_canonical term valid bindings substitution point))

theorem run_reindex (term : Term variables d) (valid : term.symbolicCheck = true)
    (bindings : Fin variables → Binding telescope) (substitution : Code source telescope map)
    (point : source.At d) (sub : CubeSub d e) :
    (run (term.reindex sub) (term.symbolicCheck_reindex sub valid) bindings substitution
      (source.restrict point sub)).canonical =
      (run term valid bindings substitution point).canonical := by
  rw [run_canonical, run_canonical, ← map.natural point sub]
  have valuations : valuation bindings (target.restrict (map.apply point) sub) = valuation bindings (map.apply point) :=
    funext (fun index => (bindings index).value_restrict (map.apply point) sub)
  rw [valuations, Term.read_reindex]

namespace Example

open PresheafNat (terminal fibrantNat)

private def context : Telescope fibrantNat.family.total 1 :=
  .term (.empty terminal) fibrantNat

private def bindings : Fin 1 → Binding context :=
  fun _ => ⟨0, ⟨Sigma.snd, fun _ _ => rfl⟩⟩

private def identityCode : Code fibrantNat.family.total context (Map.identityMap fibrantNat.family.total) :=
  Code.factor context (Map.identityMap fibrantNat.family.total)

private def term : Term 1 1 := .next (.comp (.var 0) (.cons (.literal 0 true) (.var 0) .nil))
private theorem valid : term.symbolicCheck = true := by decide

def result (numeral : Nat) : Nat := (run term valid bindings identityCode ⟨(), numeral⟩).canonical

#guard result 3 == 4
#guard result 4 == 5

end Example

end NatCubical.Glue.Sections.SymbolicMixedNat
