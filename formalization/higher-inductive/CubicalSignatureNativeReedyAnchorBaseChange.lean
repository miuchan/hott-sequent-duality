import CubicalSignatureNativeRoofProfileBaseChange
import CubicalSignatureNativeReedyRoofBoundaryKan
import CubicalSignatureNativeReedyAnchorExtraction

namespace NatCubical.Glue.Sections.SignatureNativeReedyAnchorBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category Profile index request move carriers profiles requests)
open SignatureNativeRelativeReedyReplacement (Entry freeRelative predecessorShape)
open SignatureNativeReedyRoofBoundaryKan (start complete)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  {R A : (category arity cell X Y).Obj} (edge : (category arity cell X Y).Hom R A)
  {E : Context.{u}} (profile : Map E (Profile arity cell R))

/-- Keep the chosen Kan at the actual named boundary anchor, over its
    original changing input. Compatibility with the full chosen
    operations of either exterior leg is not needed. -/
structure Choice where
  kan : Kan Cofibrations.original (profile.thenMap (index arity cell R))
  anchor : FamilyMap (profile.thenMap (index arity cell R)) A.apex.project (arity.change edge.value.old)
  preserves : anchor.Preserves kan A.apex.family.kan
  reads : anchor.value.thenMap (request arity cell A) = profile.thenMap (move arity cell edge)

private def fromKan {towards : Map E (SignatureNativeRoofProfileBaseChange.anchored arity cell edge)}
    (kan : Kan Cofibrations.original towards)
    (reads : towards.thenMap ((request arity cell A).pullbackProjection (move arity cell edge)) = profile) :
    Choice arity cell edge profile := by
  subst profile
  let anchor := SignatureNativeRoofProfileBaseChange.toAnchor arity cell edge
  let original := SignatureNativeRoofProfileBaseChange.chosen arity cell edge
  let projected : FamilyMap (towards.thenMap (SignatureNativeRoofProfileBaseChange.arityProjection arity cell edge))
      (SignatureNativeRoofProfileBaseChange.arityProjection arity cell edge) (Map.identityMap _) := ⟨towards, fun _ => rfl⟩
  exact {
    kan := DependentSum.composedKan (first := SignatureNativeRoofProfileBaseChange.arityProjection arity cell edge)
      (second := towards) original kan
    anchor := projected.thenFamily anchor
    preserves := FamilyMap.Preserves.thenFamily (DependentSum.projectsFirst_preserves original kan)
      (SignatureNativeRoofProfileBaseChange.preserves arity cell edge)
    reads := Map.equal_of_apply_eq fun point => (towards.apply point).property }

private theorem fromKan_anchor {towards : Map E (SignatureNativeRoofProfileBaseChange.anchored arity cell edge)}
    (kan : Kan Cofibrations.original towards)
    (reads : towards.thenMap ((request arity cell A).pullbackProjection (move arity cell edge)) = profile) :
    (fromKan arity cell edge profile kan reads).anchor.value =
      towards.thenMap ((request arity cell A).pullbackForget (move arity cell edge)) := by
  subst profile
  rfl

section Actual

variable (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)

private abbrev below := start arity cell shape cut
private abbrev after := complete arity cell shape cut extra

private def retained {i j : shape.Node} (edge : shape.Edge i j) (hit : shape.rank j < cut)
    (profile : Map E (Profile arity cell (shape.sort i)))
    {keep : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) j}
    (same : keep = (below arity cell shape cut).entry j hit)
    (towards : Map E (keep.over.pullback (move arity cell (shape.arrow edge))))
    (reads : towards.thenMap (keep.over.pullbackProjection (move arity cell (shape.arrow edge))) = profile)
    (kan : Kan Cofibrations.original towards) : Choice arity cell (shape.arrow edge) profile := by
  subst keep
  exact fromKan arity cell (shape.arrow edge) profile kan reads

private theorem retained_seed {i j : shape.Node} (edge : shape.Edge i j) (hit : shape.rank j < cut)
    (profile : Map E (Profile arity cell (shape.sort i))) (seed : Map (shape.sort i).apex.total E)
    {keep : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) j}
    (same : keep = (below arity cell shape cut).entry j hit)
    (towards : Map E (keep.over.pullback (move arity cell (shape.arrow edge))))
    (reads : towards.thenMap (keep.over.pullbackProjection (move arity cell (shape.arrow edge))) = profile)
    (kan : Kan Cofibrations.original towards)
    (natural : seed.thenMap (towards.thenMap (keep.over.pullbackForget (move arity cell (shape.arrow edge)))) =
      (shape.arrow edge).value.value.thenMap keep.unit) :
    seed.thenMap (retained arity cell shape cut edge hit profile same towards reads kan).anchor.value =
      (shape.arrow edge).value.value := by
  subst keep
  exact (congrArg seed.thenMap (fromKan_anchor arity cell (shape.arrow edge) profile kan reads)).trans natural

variable {i : shape.Node} (here : shape.rank i < cut+extra) (interior : cut ≤ shape.rank i)
  (cone : Cone (predecessorShape (after arity cell shape cut extra) assoc (Nat.le_of_lt here)) cut)

private abbrev operations := SignatureNativeReedyBoundaryCompletion.interiorKan freeRelative (below arity cell shape cut) extra

/-- Choose the operation at this actual completed vertex by pullback
    of the retained boundary anchor. Its original boundary diagram
    is allowed to use arbitrary strict refinements. -/
def choice : Choice arity cell (shape.arrow cone.anchor.2) ((after arity cell shape cut extra).entry i here).over :=
  retained arity cell shape cut cone.anchor.2 cone.present ((after arity cell shape cut extra).entry i here).over
    (SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (below arity cell shape cut) extra cone.anchor.1 cone.present)
    (SignatureNativeReedyAnchorExtraction.projection (after arity cell shape cut extra) assoc here cut cone) rfl
    (SignatureNativeReedyAnchorExtraction.kan (after arity cell shape cut extra) assoc here cut cone
      (operations arity cell shape cut extra i here interior) extra
      (fun slot => Nat.lt_trans (shape.descends slot.2) here) (operations arity cell shape cut extra))

theorem choice_seed : ((after arity cell shape cut extra).entry i here).unit.thenMap
    (choice arity cell shape assoc cut extra here interior cone).anchor.value = (shape.arrow cone.anchor.2).value.value :=
  retained_seed arity cell shape cut cone.anchor.2 cone.present ((after arity cell shape cut extra).entry i here).over
    ((after arity cell shape cut extra).entry i here).unit
    (SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (below arity cell shape cut) extra cone.anchor.1 cone.present)
    (SignatureNativeReedyAnchorExtraction.projection (after arity cell shape cut extra) assoc here cut cone) rfl
    (SignatureNativeReedyAnchorExtraction.kan (after arity cell shape cut extra) assoc here cut cone
      (operations arity cell shape cut extra i here interior) extra
      (fun slot => Nat.lt_trans (shape.descends slot.2) here) (operations arity cell shape cut extra))
    ((after arity cell shape cut extra).natural cone.anchor.2 here (Nat.lt_trans (shape.descends cone.anchor.2) here))

end Actual

end
end NatCubical.Glue.Sections.SignatureNativeReedyAnchorBaseChange
