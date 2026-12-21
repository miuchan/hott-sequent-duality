import CubicalSignatureNativeRelativeReedyReplacement
import CubicalSignatureBrownAnchoredBoundaryTarget

namespace NatCubical.Glue.Sections.SignatureNativeReedyAnchorExtraction

open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)
open BrownAnchoredBoundaryTarget (anchored extractKan)
open CubicalMaps (Iso)
open SignatureNativeRelativeReedyReplacement
  (Prefix actualMatching boundaryTarget boundaryProjection boundaryProjectionKan predecessorShape
    predecessorValues predecessorProfiles predecessorMap predecessorCone)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} {shape : Shape J}
  {original arities : Diagram.{u+1,u+1,u+1} J} {base : DiagramMap original arities}
  {rank : Nat} (prior : Prefix shape original arities base rank) (assoc : Assoc shape)
  {i : shape.Node} (arrived : shape.rank i < rank) (cut : Nat)

private abbrev ready := Nat.le_of_lt arrived
private abbrev predecessors := predecessorShape prior assoc (ready arrived)

variable (cone : Cone (predecessors prior assoc arrived) cut)

private abbrev reached : shape.rank cone.anchor.1 < rank := Nat.lt_trans (shape.descends cone.anchor.2) arrived

/-- The original root profile paired with the exact already kept
    carrier of its boundary anchor. -/
abbrev Target :=
  ((prior.entry cone.anchor.1 (reached prior assoc arrived cut cone)).over).pullback
    (arities.arrow (shape.arrow cone.anchor.2))

private abbrev chart : Iso (boundaryTarget prior assoc (ready arrived) cut) (Target prior assoc arrived cut cone) :=
  anchored (predecessors prior assoc arrived) (predecessorValues prior) (predecessorProfiles prior)
    (predecessorMap prior) cut (predecessorCone prior assoc (ready arrived)) cone

/-- The literal root-to-anchor map, reading the original root profile
    and the actual original refinement to the anchor. -/
def projection : Map (prior.entry i arrived).total (Target prior assoc arrived cut cone) where
  apply point := ⟨((prior.entry i arrived).over.apply point,
      (prior.move cone.anchor.2 arrived (reached prior assoc arrived cut cone)).apply point),
    congrArg (fun map => map.apply point) (prior.over cone.anchor.2 _ _)⟩
  natural point sub := Subtype.ext (Prod.ext ((prior.entry i arrived).over.natural point sub)
    ((prior.move cone.anchor.2 arrived (reached prior assoc arrived cut cone)).natural point sub))

/-- The composition through the true compatible boundary restricts
    to exactly the literal root profile and original anchor map. -/
theorem projection_reads :
    ((actualMatching prior i arrived).thenMap (boundaryProjection prior assoc (ready arrived) cut)).thenMap
        (chart prior assoc arrived cut cone).forward = projection prior assoc arrived cut cone :=
  Map.equal_of_apply_eq fun _ => Subtype.ext rfl

/-- The actual relative matching map at the root and the off-boundary
    predecessor Kan operations suffice for the anchored root map. -/
def kan (rootKan : Kan Cofibrations.original (actualMatching prior i arrived))
    (extra : Nat) (bounded : ∀ slot : (predecessors prior assoc arrived).Node, shape.rank slot.1 < cut + extra)
    (operations : ∀ j (here : shape.rank j < rank), cut ≤ shape.rank j →
      Kan Cofibrations.original (actualMatching prior j here)) :
    Kan Cofibrations.original (projection prior assoc arrived cut cone) :=
  (projection_reads prior assoc arrived cut cone) ▸ extractKan (predecessors prior assoc arrived)
    (predecessorValues prior) (predecessorProfiles prior) (predecessorMap prior) cut (predecessorCone prior assoc (ready arrived))
    cone ((actualMatching prior i arrived).thenMap (boundaryProjection prior assoc (ready arrived) cut))
    (DependentSum.composedKan (boundaryProjectionKan prior assoc (ready arrived) cut extra bounded operations) rootKan)

end
end NatCubical.Glue.Sections.SignatureNativeReedyAnchorExtraction
