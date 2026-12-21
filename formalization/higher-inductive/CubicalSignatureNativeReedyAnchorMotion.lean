import CubicalSignatureNativeReedyAnchorExtraction
import CubicalSignatureNativeAnchoredNameMotion

namespace NatCubical.Glue.Sections.SignatureNativeReedyAnchorMotion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)
open SignatureNativeRelativeReedyReplacement (Prefix actualMatching predecessorShape)
open SignatureNativeReedyAnchorExtraction (projection)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} {shape : BrownDiagramMatching.Shape J}
  {original arities : Diagram.{u+1,u+1,u+1} J} {base : DiagramMap original arities}
  {rank : Nat} (prior : Prefix shape original arities base rank) (assoc : Assoc shape)
  {i : shape.Node} (here : shape.rank i < rank) (cut : Nat)
  (cone : Cone (predecessorShape prior assoc (Nat.le_of_lt here)) cut)

private abbrev reaches := Nat.lt_trans (shape.descends cone.anchor.2) here
private abbrev along := prior.move cone.anchor.2 here (reaches prior assoc here cut cone)

variable {S T : Context.{u}} (name : Map S (prior.entry i here).total)
  (line : RelativeMapHomotopy (name.thenMap (prior.entry i here).over) (prior.entry i here).over)
  (change : Map S T) (fixed : Map T (prior.entry cone.anchor.1 (reaches prior assoc here cut cone)).total)
  (reads : name.thenMap (along prior assoc here cut cone) = change.thenMap fixed)

/-- A compatible name motion that is constant on the selected anchor
    is a motion over the actual anchored Reedy matching map. -/
def constrain (compatible : ∀ {d} (point : S.At d),
    (along prior assoc here cut cone).apply (line.line point) =
      (prior.entry cone.anchor.1 (reaches prior assoc here cut cone)).total.restrict
        (fixed.apply (change.apply point)) CubeSub.weaken) :
    RelativeMapHomotopy (name.thenMap (projection prior assoc here cut cone)) (projection prior assoc here cut cone) :=
  SignatureNativeAnchoredNameMotion.fromBoundary (projection prior assoc here cut cone) line change fixed reads compatible

/-- Evaluations of the actual matching-constrained path have uniform
    fills at both endpoints. Only the interior relative matching maps
    enter the Kan calculation. -/
def endpointUniform (rootKan : Kan Cofibrations.original (actualMatching prior i here))
    (extra : Nat) (bounded : ∀ slot : (predecessorShape prior assoc (Nat.le_of_lt here)).Node, shape.rank slot.1 < cut+extra)
    (operations : ∀ j (present : shape.rank j < rank), cut ≤ shape.rank j →
      Kan Cofibrations.original (actualMatching prior j present)) (side : Bool) :
    UniformFillers (over := (SignatureNativeStationaryJointPath.evaluate (projection prior assoc here cut cone) side).value)
      Cofibrations.original :=
  SignatureNativeStationaryJointPath.uniform (projection prior assoc here cut cone)
    (SignatureNativeReedyAnchorExtraction.kan prior assoc here cut cone rootKan extra bounded operations) side

end
end NatCubical.Glue.Sections.SignatureNativeReedyAnchorMotion
