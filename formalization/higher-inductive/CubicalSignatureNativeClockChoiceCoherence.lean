import CubicalSignatureNativeClockGraphPrescription
import CubicalSignatureNativePrescribedChoiceCubes

namespace NatCubical.Glue.Sections.SignatureNativeClockChoiceCoherence

open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureNativePiClockComparison (clockLower clocked lowerDrop lowerDropLift SignedChoiceAgreement GraphArguments)
open SignatureNativeSignedClockFilling (Requests SignedData clock)
open SignatureNativeRelativeClockSections (signedFace)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativePiAdjoinedGraph (image observedFace observedFace_holds original_allowed)
open SignatureNativeClockGraphPrescription (drawRequest cofibrations OldRequest)
open SignatureNativePrescribedChoiceCubes (Choice choices forgetChoice uniformChoices)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)
open BrownMappingPaths (paths constant applyPaths)
open DependentProduct (ArgumentSection matchingArgument)

universe u

noncomputable section
set_option maxHeartbeats 1200000

variable {R A D : Context.{u}} {W : Fibrant.{u+1,u} R} {U : Fibrant.{u+1,u} A} {V : Fibrant.{u+1,u} D}
  (base : Map A (paths D)) (lower : Map U.family.total (paths V.family.total))
  (lowerBase : lower.thenMap (applyPaths V.family.projection) = U.family.projection.thenMap base)
  {drawBase : Map R A} {endBase : Map R D} (drawLower : FamilyMap W.family.projection U.family.projection drawBase)
  (endLower : FamilyMap W.family.projection V.family.projection endBase)
  (baseGraph : drawBase.thenMap base = endBase.thenMap (constant D))
  (signs : ∀ side, SignedData (U := U) (V := V) base lower side) (ordinary : ArgumentSection endLower)

private abbrev move := clockLower base lower lowerBase
private abbrev projection := matchingArgument (move base lower lowerBase)
private abbrev boundaryClass := cofibrations (V := V) base baseGraph

private def endFace (side : Bool) : CofibrantParameterFace (boundaryClass (V := V) base baseGraph) (Requests (V := V) base) where
  extent := (signedFace (clock (V := V) base) side).extent
  pull := (signedFace (clock (V := V) base) side).pull
  allows point := original_allowed _ ((signedFace (clock (V := V) base) side).allows point)
  test := (signedFace (clock (V := V) base) side).test

private abbrev graphFace := observedFace (image (drawRequest (V := V) base baseGraph))

/-- The whole prescribed boundary of a clock choice consists of the
    two signed faces and the image of the original graph requests. -/
def boundaryFace := ((endFace (V := V) base baseGraph false).union (endFace (V := V) base baseGraph true)).union
  (graphFace (V := V) base baseGraph)

variable (first next : ArgumentSection (move base lower lowerBase))

/-- The boundary equations on an actual clock section, with the same
    chosen ordinary and signed sections in the original families. -/
structure Preserves (selected : ArgumentSection (move base lower lowerBase)) : Prop where
  onGraph : GraphArguments base lower lowerBase drawLower endLower selected ordinary
  onSigned : ∀ side, SignedChoiceAgreement base lower lowerBase side (signs side).comparison (signs side).baseRead
    selected (signs side).choice

variable {first next}
  (firstAgrees : Preserves base lower lowerBase drawLower endLower signs ordinary first)
  (nextAgrees : Preserves base lower lowerBase drawLower endLower signs ordinary next)

include firstAgrees nextAgrees in
private theorem agree_signed (side : Bool) {d : Nat} (point : (faceContext (endFace (V := V) base baseGraph side)).At d) :
    first.choose.apply point.val = next.choose.apply point.val := by
  let row := (signs side).read.apply point
  have named : ((signs side).name.apply row).val = point.val :=
    congrArg Subtype.val ((signs side).name_read point)
  have readFirst := firstAgrees.onSigned side row.val.1 row.val.2 row.property
  have readNext := nextAgrees.onSigned side row.val.1 row.val.2 row.property
  apply (lowerDropLift U).ext
  · exact (first.parameter point.val).trans (next.parameter point.val).symm
  · exact (congrArg (fun request => (lowerDrop U).value.apply (first.choose.apply request)) named).symm.trans
      (readFirst.trans (readNext.symm.trans (congrArg (fun request => (lowerDrop U).value.apply (next.choose.apply request)) named)))

include firstAgrees nextAgrees in
private theorem agree_graph {d : Nat} (point : (faceContext (graphFace (V := V) base baseGraph)).At d) :
    first.choose.apply point.val = next.choose.apply point.val := by
  obtain ⟨source, named⟩ := (observedFace_holds (image (drawRequest (V := V) base baseGraph)) point.val).mp point.property
  let parameter := (source.1.val.1, source.2)
  have clockFits := ((drawRequest (V := V) base baseGraph).apply source).property
  have readFirst := firstAgrees.onGraph parameter source.1.val.2 clockFits source.1.property
  have readNext := nextAgrees.onGraph parameter source.1.val.2 clockFits source.1.property
  apply (lowerDropLift U).ext
  · exact (first.parameter point.val).trans (next.parameter point.val).symm
  · exact (congrArg (fun request => (lowerDrop U).value.apply (first.choose.apply request)) named).symm.trans
      (readFirst.trans (readNext.symm.trans (congrArg (fun request => (lowerDrop U).value.apply (next.choose.apply request)) named)))

include firstAgrees nextAgrees in
theorem agree_on_boundary :
    (inclusion (boundaryFace (V := V) base baseGraph)).thenMap first.choose =
      (inclusion (boundaryFace (V := V) base baseGraph)).thenMap next.choose := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point.property with (negative | positive) | graph
  · exact agree_signed base lower lowerBase drawLower endLower baseGraph signs ordinary firstAgrees nextAgrees false ⟨point.val, negative⟩
  · exact agree_signed base lower lowerBase drawLower endLower baseGraph signs ordinary firstAgrees nextAgrees true ⟨point.val, positive⟩
  · exact agree_graph base lower lowerBase drawLower endLower baseGraph signs ordinary firstAgrees nextAgrees ⟨point.val, graph⟩

variable (anchor : ArgumentSection (move base lower lowerBase))

private abbrev boundary := (inclusion (boundaryFace (V := V) base baseGraph)).thenMap anchor.choose

/-- Cubes of full clock choices above the actual requests, fixed to a
    given section on both signed faces and the stationary request graph. -/
abbrev space := choices (projection := projection base lower lowerBase) (boundaryFace (V := V) base baseGraph)
  (Map.identityMap _) (boundary base lower lowerBase baseGraph anchor)

def pointProjection := forgetChoice (projection := projection base lower lowerBase) (boundaryFace (V := V) base baseGraph)
  (Map.identityMap _) (boundary base lower lowerBase baseGraph anchor)

/-- Every actual choice with these same signed and graph equations
    names a vertex of the very same relative space of choices. -/
def section_vertex (chosen : ArgumentSection (move base lower lowerBase))
    (anchorAgrees : Preserves base lower lowerBase drawLower endLower signs ordinary anchor)
    (chosenAgrees : Preserves base lower lowerBase drawLower endLower signs ordinary chosen) :
    (space base lower lowerBase baseGraph anchor).At 0 where
  cube := (forget (Requests (V := V) base) 0).thenMap chosen.choose
  projects point := congrArg (fun map => map.apply point.1) chosen.reads
  fixed point := congrArg (fun map => map.apply point.1)
    (agree_on_boundary base lower lowerBase drawLower endLower baseGraph signs ordinary chosenAgrees anchorAgrees)

variable (uniform : UniformFillers (over := projection base lower lowerBase) (boundaryClass (V := V) base baseGraph))

/-- Fill any admitted exterior cubical boundary of choices. The three
    prescribed faces remain exact throughout the filler. -/
def uniformSpace : UniformFillers (over := pointProjection base lower lowerBase baseGraph anchor)
    (boundaryClass (V := V) base baseGraph) :=
  uniformChoices _ _ _ (congrArg (inclusion (boundaryFace (V := V) base baseGraph)).thenMap anchor.reads) uniform

/-- The entire cubical space of choices over these prescriptions has a
    selected natural contraction. This uses the original extents inside
    the enlarged class, with the already fixed prescribed faces. -/
def contracted : ContractedFibres (pointProjection base lower lowerBase baseGraph anchor) :=
  let lifted := uniformSpace base lower lowerBase baseGraph anchor uniform
  let originalUniform : UniformFillers (over := pointProjection base lower lowerBase baseGraph anchor) Cofibrations.original := {
    lifts := fun extent allowed => lifted.lifts extent (original_allowed _ allowed)
    natural := fun allowed => lifted.natural (original_allowed _ allowed) }
  originalUniform.contractedFibres

end
end NatCubical.Glue.Sections.SignatureNativeClockChoiceCoherence
