import CubicalSignatureNativeReedyStationaryDiagram

namespace NatCubical.Glue.Sections.SignatureNativeReedyStationaryUpperDisplay

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks Roof)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeReedyStationaryDiagram (Lines ends lower_roof lower_arrow)
open SignatureNativeReedyRoofCompletion (map)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {cell : Context.{u}}
  {X Y : Model (attachment arity cell)}

private theorem display_heq {R T R' T' : Roof arity cell (X := X) (Y := Y)}
    {first : Cocycle.Refinement (@Marks K P arity cell) R T} {next : Cocycle.Refinement (@Marks K P arity cell) R' T'}
    (source : R = R') (target : T = T') (same : HEq first next) : HEq first.value.display next.value.display := by
  cases source
  cases target
  cases eq_of_heq same
  rfl

variable {input : BrownDiagramMatching.Shape (SignatureNativeExteriorStationaryDiagram.Roofs arity cell (X := X) (Y := Y))}
  {rank : Nat} {bounded : ∀ i, input.rank i < rank} {smallArity : ∀ old, Small.{u} (arity.space old)}
  {smallSlots : ∀ i, SmallAt.{u} (Σ j, input.Edge i j)} (motion : Lines arity cell input rank bounded smallArity smallSlots)

/-- Changing the selected name keeps the literal displayed arrow of
    each completed refinement, including its earlier prefix map. -/
theorem upper_display {i j : input.Node} (edge : input.Edge i j) :
    HEq ((ends motion true).arrow edge).value.display
      (map arity cell input rank bounded smallArity smallSlots edge).value.display :=
  (show HEq ((ends motion true).arrow edge).value.display ((ends motion false).arrow edge).value.display from HEq.rfl).trans
    (display_heq (lower_roof motion i) (lower_roof motion j) (lower_arrow motion edge))

/-- Once both upper roofs are read, a matching displayed arrow reads
    the entire strict refinement, including its two outer triangles. -/
theorem upper_refinement {i j : input.Node} (edge : input.Edge i j)
    {R T : Roof arity cell (X := X) (Y := Y)} (targetMap : Cocycle.Refinement (@Marks K P arity cell) R T)
    (source : (ends motion true).sort i = R) (target : (ends motion true).sort j = T)
    (same : HEq (map arity cell input rank bounded smallArity smallSlots edge).value.display targetMap.value.display) :
    HEq ((ends motion true).arrow edge) targetMap := by
  have reads := (upper_display motion edge).trans same
  cases source
  cases target
  have displayEq := eq_of_heq reads
  exact heq_of_eq (Cocycle.Refinement.ext (@Marks K P arity cell)
    (Arrow.ext (congrArg (fun part => part.old) displayEq) (congrArg (fun part => part.value.value) displayEq)))

end
end NatCubical.Glue.Sections.SignatureNativeReedyStationaryUpperDisplay
