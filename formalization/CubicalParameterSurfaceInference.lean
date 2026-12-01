import CubicalParameterSurfaceOperators
import CubicalParameterSurfaceOrdinarySynthesis
import CubicalSurfaceCubicalHeads

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ParameterRaw (RawScope)

/-- Read the written rule at its actual operands. The omitted-head
cases recover a formed principal type from the operand itself. -/
def SurfaceHead.check (registry : Conversions) :
    {scope : RawScope} → (head : SurfaceHead scope) → head.Readings → Option (SurfaceReading scope.telescope)
  | _, .annotated head, children =>
    SurfaceHead.checkAnnotated registry SurfaceReading.pathApply SurfaceReading.unglue head children
  | _, .apply _, children => SurfaceReading.apply registry (children 0) (children 1)
  | _, .first _, children => SurfaceReading.first (children 0)
  | _, .second _, children => SurfaceReading.second (children 0)
  | _, .pathApply (scope := scope) position, children =>
    SurfaceReading.pathApply (children 0) (WrittenPosition.ofScoped scope position)
  | _, .unglue _, children => SurfaceReading.unglue (children 0)

/-- A surface derivation gives each operand judgement in its own
scope and one actual checking equation for the written head. -/
inductive SurfaceElaborates (registry : Conversions) :
    {scope : RawScope} → SurfaceTerm scope → SurfaceReading scope.telescope → Prop
  | node {scope : RawScope} (head : SurfaceHead scope)
      {operands : (i : Fin head.arity) → SurfaceTerm (head.operandScope i)}
      {claimed : head.Readings} {output : SurfaceReading scope.telescope}
      (premises : ∀ i, SurfaceElaborates registry (operands i) (claimed i))
      (checked : head.check registry claimed = some output) :
      SurfaceElaborates registry (.node head operands) output

namespace SurfaceTerm

private abbrev Checked {scope : RawScope} (registry : Conversions) (raw : SurfaceTerm scope) :=
  {result : SurfaceReading scope.telescope // SurfaceElaborates registry raw result}

/-- Construct the typed decorated derivation by traversing the written
tree, including the full finite table of dependent operands. -/
def certify (registry : Conversions) :
    {scope : RawScope} → (raw : SurfaceTerm scope) → Option (Checked registry raw)
  | _, .node head operands => do
    let checked ← allTable (fun index => certify registry (operands index))
    let actual := fun i => (checked i).val
    match selected : head.check registry actual with
    | none => none
    | some result => some ⟨result, .node head (fun i => (checked i).property) selected⟩

theorem certify_complete {scope : RawScope} {registry : Conversions} {raw : SurfaceTerm scope}
    {result : SurfaceReading scope.telescope} (proof : SurfaceElaborates registry raw result) :
    raw.certify registry = some ⟨result, proof⟩ := by
  induction proof with
  | node head premises chosen child =>
    have table := allTable_complete _ _ child
    simp only [certify, table, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i missing
      rw [chosen] at missing
      contradiction
    · rename_i inferred found
      cases Option.some.inj (found.symm.trans chosen)
      rfl

def synthesize {scope : RawScope} (registry : Conversions) (raw : SurfaceTerm scope) :
    Option (SurfaceReading scope.telescope) :=
  (raw.certify registry).map Subtype.val

theorem synthesize_iff {scope : RawScope} (registry : Conversions) (raw : SurfaceTerm scope)
    (result : SurfaceReading scope.telescope) :
    raw.synthesize registry = some result ↔ SurfaceElaborates registry raw result := by
  constructor
  · intro found
    obtain ⟨proof, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact proof.property
  · intro proof
    unfold synthesize
    rw [certify_complete proof]
    rfl

theorem synthesize_none_iff {scope : RawScope} (registry : Conversions) (raw : SurfaceTerm scope) :
    raw.synthesize registry = none ↔ ∀ result, ¬SurfaceElaborates registry raw result := by
  constructor
  · intro absent result proof
    have found := (raw.synthesize_iff registry result).mpr proof
    rw [absent] at found
    contradiction
  · intro absent
    cases found : raw.synthesize registry with
    | none => rfl
    | some result => exact (absent result ((raw.synthesize_iff registry result).mp found)).elim

/-- The checked surface output can be read by the existing
certificate-decorated syntax, with no further registry queries. -/
def elaborate {scope : RawScope} (registry : Conversions) (raw : SurfaceTerm scope) :
    Option (ParameterSurface scope.telescope) :=
  (raw.synthesize registry).map (fun reading => .decorated reading.term)

theorem elaborate_reading {scope : RawScope} (registry receiver : Conversions) (raw : SurfaceTerm scope) :
    (raw.elaborate registry).bind (ParameterSurface.infer receiver) =
      (raw.synthesize registry).map SurfaceReading.inferredMember := by
  unfold elaborate
  cases raw.synthesize registry <;> rfl

end SurfaceTerm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
