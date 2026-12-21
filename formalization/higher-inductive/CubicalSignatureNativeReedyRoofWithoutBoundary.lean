import CubicalSignatureNativeRelativeRoofReification
import CubicalSignatureNativeReedyRoofBoundaryKan

namespace NatCubical.Glue.Sections.SignatureNativeReedyRoofWithoutBoundary

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category Profile requests leftRequestKan)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeRelativeReedyReplacement (freeRelative matchingArityKanWithoutBoundary)
open SignatureNativeReedyRoofBoundaryKan (start complete chosen projects)
open SignatureNativeReedyBoundaryCompletion (interiorKan original_unitsLift)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open DependentSum (composedKan)
open BrownOutgoingMatchingKan (Assoc)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (cut : Nat)
  (extra : Nat)

abbrev entry (i : shape.Node) (here : shape.rank i < cut + extra) :=
  (complete arity cell shape cut extra).entry i here

variable (assoc : Assoc shape) (i : shape.Node) (here : shape.rank i < cut + extra)
  (interior : cut ≤ shape.rank i)
  (absent : ∀ {j}, shape.Edge i j → ¬ shape.rank j < cut)

/-- The actual completed apex lifts over the full exterior profile
    when every reachable predecessor lies outside the kept boundary. -/
def overProfileKan : Kan Cofibrations.original (entry arity cell shape cut extra i here).over :=
  composedKan
    (matchingArityKanWithoutBoundary (complete arity cell shape cut extra) (@assoc) (Nat.le_of_lt here) cut
      (fun slot => absent slot.2) extra (fun slot => Nat.lt_trans (shape.descends slot.2) here)
      (interiorKan freeRelative (start arity cell shape cut) extra))
    (interiorKan freeRelative (start arity cell shape cut) extra i here interior)

variable (left : ∀ j, shape.rank j < cut →
  (shape.sort j).left.display.value.Preserves (shape.sort j).apex.family.kan X.family.kan)
  (right : ∀ j, shape.rank j < cut →
    (shape.sort j).right.display.value.Preserves (shape.sort j).apex.family.kan Y.family.kan)
  (edgeKan : ∀ {j k : shape.Node} (edge : shape.Edge j k), shape.rank j < cut →
    (shape.arrow edge).value.display.value.Preserves (shape.sort j).apex.family.kan (shape.sort k).apex.family.kan)
  (aritySmall : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (slotSmall : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k))

private theorem sourceSize (j : shape.Node) (size : ∀ old : P.models.Obj, Small.{u} (arity.space old)) :
    Small.{u} (shape.sort j).apex.total :=
  displayedSmall (shape.sort j).apex.family.family (size (shape.sort j).apex.old)

include aritySmall slotSmall in
theorem small : Small.{u} (entry arity cell shape cut extra i here).total :=
  SignatureNativeReedyBoundaryCompletion.small (start arity cell shape cut)
    (fun j => sourceSize arity cell shape j aritySmall)
    (fun j => SignatureNativeRoofExteriorProfiles.small arity cell (shape.sort j) aritySmall)
    slotSmall (fun j _ => sourceSize arity cell shape j aritySmall) extra i here

/-- Reify the actual interior vertex with its coherent chosen operation
    and the uniformly marked left matching map. -/
def data : SignatureNativeRelativeRoofReification.Data arity cell (shape.sort i) where
  total := (entry arity cell shape cut extra i here).total
  project := (entry arity cell shape cut extra i here).over
  chosen := chosen arity cell shape cut left right (@edgeKan) extra i here
  keeps := projects arity cell shape cut left right (@edgeKan) extra i here
  leftKan := composedKan (leftRequestKan arity cell (shape.sort i))
    (overProfileKan arity cell shape cut extra (@assoc) i here interior (@absent))
  small := small arity cell shape cut extra i here aritySmall slotSmall
  insert := (entry arity cell shape cut extra i here).unit
  reads := (entry arity cell shape cut extra i here).index
  lifts := original_unitsLift (shape := shape) (base := requests arity cell X Y) freeRelative extra i here

abbrev roof : (category arity cell X Y).Obj :=
  SignatureNativeRelativeRoofReification.completed arity cell
    (data arity cell shape cut extra (@assoc) i here interior (@absent) left right (@edgeKan) aritySmall slotSmall)

end
end NatCubical.Glue.Sections.SignatureNativeReedyRoofWithoutBoundary
