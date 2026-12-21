import CubicalSignatureNativeReedyRoofBoundaryKan
import CubicalSignatureNativeReedyAnchorExtraction
import CubicalSignatureNativeRelativeRoofReification

namespace NatCubical.Glue.Sections.SignatureNativeReedyRoofWithAnchor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category Profile profiles carriers requests move leftRequest)
open SignatureNativeReedyRoofBoundaryKan (start complete chosen projects)
open SignatureNativeRelativeReedyReplacement (Entry freeRelative predecessorShape)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)

private abbrev boundary := start arity cell shape cut
private abbrev finished := complete arity cell shape cut extra

section LeftKan

variable {i j : shape.Node} (edge : shape.Edge i j) (hit : shape.rank j < cut)
  {E : Context.{u}} (project : Map E (Profile arity cell (shape.sort i)))
  {entry : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) j}
  (retained : entry = (boundary arity cell shape cut).entry j hit)
  (toward : Map E (entry.over.pullback (move arity cell (shape.arrow edge))))
  (reads : toward.thenMap (entry.over.pullbackProjection (move arity cell (shape.arrow edge))) = project)
  (kan : Kan Cofibrations.original toward)

private def inheritedLeftKan : Kan Cofibrations.original (project.thenMap (leftRequest arity cell (shape.sort i))) := by
  subst entry
  have leftEq : toward.thenMap (SignatureNativeRoofBoundaryAnchor.anchoredProjection arity cell (shape.arrow edge)) =
      project.thenMap (leftRequest arity cell (shape.sort i)) :=
    congrArg (fun map => map.thenMap (leftRequest arity cell (shape.sort i))) reads
  exact leftEq ▸ DependentSum.composedKan
    (SignatureNativeRoofBoundaryAnchor.anchoredBaseUniform arity cell (shape.arrow edge)).kan kan

end LeftKan

variable {i : shape.Node} (here : shape.rank i < cut+extra) (interior : cut ≤ shape.rank i)
  (cone : Cone (predecessorShape (finished arity cell shape cut extra) assoc (Nat.le_of_lt here)) cut)

private abbrev root := (finished arity cell shape cut extra).entry i here

private abbrev operations := SignatureNativeReedyBoundaryCompletion.interiorKan freeRelative (boundary arity cell shape cut) extra

/-- The physical left matching map of an interior vertex inherits Kan
    from its original marked boundary anchor. The paired profile is
    constrained by the anchor and needs no separate Kan hypothesis. -/
def leftKan : Kan Cofibrations.original ((root arity cell shape cut extra here).over.thenMap
    (leftRequest arity cell (shape.sort i))) :=
  let projection := SignatureNativeReedyAnchorExtraction.projection (finished arity cell shape cut extra) assoc here cut cone
  let anchorOver := ((finished arity cell shape cut extra).entry cone.anchor.1
    (Nat.lt_trans (shape.descends cone.anchor.2) here)).over
  let keeps : projection.thenMap (anchorOver.pullbackProjection (move arity cell (shape.arrow cone.anchor.2))) =
      (root arity cell shape cut extra here).over := rfl
  inheritedLeftKan arity cell shape cut cone.anchor.2 cone.present (root arity cell shape cut extra here).over
    (SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (boundary arity cell shape cut) extra cone.anchor.1 cone.present)
    projection keeps
    (SignatureNativeReedyAnchorExtraction.kan (finished arity cell shape cut extra) assoc here cut cone
      (operations arity cell shape cut extra i here interior) extra
      (fun slot => Nat.lt_trans (shape.descends slot.2) here) (operations arity cell shape cut extra))

variable
  (boundaryLeft : ∀ j, shape.rank j < cut →
    (shape.sort j).left.display.value.Preserves (shape.sort j).apex.family.kan X.family.kan)
  (boundaryRight : ∀ j, shape.rank j < cut →
    (shape.sort j).right.display.value.Preserves (shape.sort j).apex.family.kan Y.family.kan)
  (boundaryEdges : ∀ {j k : shape.Node} (edge : shape.Edge j k), shape.rank j < cut →
    (shape.arrow edge).value.display.value.Preserves (shape.sort j).apex.family.kan (shape.sort k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k))

/-- Reify the actual completed interior roof with both original legs,
    its original name and the inherited left mark from the anchor. -/
def data : SignatureNativeRelativeRoofReification.Data arity cell (shape.sort i) where
  total := (root arity cell shape cut extra here).total
  project := (root arity cell shape cut extra here).over
  chosen := chosen arity cell shape cut boundaryLeft boundaryRight (@boundaryEdges) extra i here
  keeps := projects arity cell shape cut boundaryLeft boundaryRight (@boundaryEdges) extra i here
  leftKan := leftKan arity cell shape assoc cut extra here interior cone
  insert := (root arity cell shape cut extra here).unit
  reads := (root arity cell shape cut extra here).index
  lifts := @SignatureNativeReedyBoundaryCompletion.original_unitsLift (category arity cell X Y) shape
    (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) freeRelative cut extra i here
  small := SignatureNativeReedyBoundaryCompletion.small (boundary arity cell shape cut)
    (fun j => displayedSmall (shape.sort j).apex.family.family (smallArity (shape.sort j).apex.old))
    (fun j => SignatureNativeRoofExteriorProfiles.small arity cell (shape.sort j) smallArity)
    smallSlots (fun j _ => displayedSmall (shape.sort j).apex.family.family (smallArity (shape.sort j).apex.old)) extra i here

end
end NatCubical.Glue.Sections.SignatureNativeReedyRoofWithAnchor
