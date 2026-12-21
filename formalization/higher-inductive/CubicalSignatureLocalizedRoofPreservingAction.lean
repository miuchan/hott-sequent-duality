import CubicalSignatureLocalizedRoofAnchors
import CubicalSignatureLocalizedRoofFractionAction
import CubicalSignatureLocalizedRoofSplitUnit

namespace NatCubical.Glue.Sections.SignatureLocalizedRoofPreservingAction

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor)
open GuardedCarrierReflection
open SignatureLocalizedRoofWordDescent (Roof Normalization postcompose)
open SignatureLocalizedRoofAnchors (presentRoof sourcePostcompose sourcePostcompose_image sourcePostcompose_reads
  selectedIdentity selectedIdentity_image selectedIdentity_reads)
open SignatureLocalizedRoofSplitUnit (post_of_representative)
open SignatureLocalizedRoofFractionAction (from_fraction)

universe u v x y

noncomputable section

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}} (present : Functor S C)
  (marked : ∀ {X Y}, C.Hom X Y → Prop) (system : HypercoverSystem marked)
  (weak : ∀ {X Y}, S.Hom X Y → Prop)
  (agrees : ∀ {X Y} (a : S.Hom X Y), marked (present.map a) ↔ weak a)

private abbrev source := Localization.category (D := S) weak

variable (read : ∀ {X Y : S.Obj}, Roof present marked X Y → (source weak).Hom X Y)
  (good : ∀ {X Y}, S.Hom X Y → Prop)

/-- Reading an already presented roof with both legs in the designated
    class retains its original source fraction. -/
def Anchors : Prop :=
  ∀ {X Y : S.Obj} (roof : Cocycle weak X Y), good roof.left → good roof.right →
    read (presentRoof present marked weak agrees roof) = Localization.fraction weak roof

/-- A strict arrow can be represented in the original marked
    localization by a fraction with both legs in the designated class. -/
def Fractions : Prop :=
  ∀ {X Y : S.Obj} (arrow : S.Hom X Y),
    ∃ roof : Cocycle weak X Y, good roof.left ∧ good roof.right ∧
      (Localization.includeMaps weak).map arrow = Localization.fraction weak roof

variable
  (compose_good : ∀ {X Y Z : S.Obj} {f : S.Hom X Y} {g : S.Hom Y Z}, good f → good g → good (S.thenDo f g))
  (pick : ∀ {X Y : S.Obj}, Roof present marked X Y → Cocycle weak X Y)
  (pick_good : ∀ {X Y : S.Obj} (r : Roof present marked X Y), good (pick r).left ∧ good (pick r).right)
  (correct : ∀ {X Y : S.Obj} (r : Roof present marked X Y),
    Localization.fraction marked (presentRoof present marked weak agrees (pick r)) = Localization.fraction marked r)
  (refine : ∀ {X Y : S.Obj} {first next : Roof present marked X Y},
    Cocycle.Refinement marked first next → read first = read next)
  (anchors : Anchors present marked weak agrees read good)

include compose_good pick_good correct refine anchors system in
/-- Anchoring roofs from the class checks the action of arrows in that
    class on arbitrary ambient roofs. -/
theorem post_preserving {X Y Z : S.Obj} (r : Roof present marked X Y)
    (arrow : S.Hom Y Z) (preserves : good arrow) :
    read (postcompose present marked r arrow) =
      (source weak).thenDo (read r) ((Localization.includeMaps weak).map arrow) := by
  let chosen := pick r
  let presented := presentRoof present marked weak agrees chosen
  let pushed := sourcePostcompose weak chosen arrow
  let L := source weak
  let q := Localization.includeMaps weak
  obtain ⟨left, right⟩ := pick_good r
  have before := anchors chosen left right
  have after := anchors pushed left (compose_good right preserves)
  have onChosen : read (postcompose present marked presented arrow) =
      L.thenDo (read presented) (q.map arrow) :=
    (congrArg read (sourcePostcompose_image present marked weak agrees chosen arrow).symm).trans
      (after.trans ((sourcePostcompose_reads weak chosen arrow).trans
        (congrArg (fun f => L.thenDo f (q.map arrow)) before.symm)))
  exact post_of_representative present marked system weak read refine r presented (correct r) arrow onChosen

include compose_good pick_good correct refine anchors system in
/-- The two preserving-leg criteria give the entire original strict
    forward action. Cancellation takes place in the actual source
    localization rather than in the ambient image alone. -/
theorem post (factors : Fractions weak good) {X Y Z : S.Obj}
    (r : Roof present marked X Y) (arrow : S.Hom Y Z) :
    read (postcompose present marked r arrow) =
      (source weak).thenDo (read r) ((Localization.includeMaps weak).map arrow) := by
  obtain ⟨factor, left, right, reads⟩ := factors arrow
  exact from_fraction present marked system weak agrees read refine r arrow factor reads
    (fun prior => post_preserving present marked system weak agrees read good compose_good pick pick_good correct refine
      anchors prior factor.left left)
    (fun prior => post_preserving present marked system weak agrees read good compose_good pick pick_good correct refine
      anchors prior factor.right right)

/-- Anchoring the literal identity in the same class supplies the exact
    unit for the forward action on all original strict arrows. -/
def normalization (id_good : ∀ X : S.Obj, good (S.id X)) (factors : Fractions weak good) :
    Normalization present marked system weak where
  read := read
  refine e := refine e
  unit X :=
    let identity := selectedIdentity present marked system weak agrees X
    (congrArg read (selectedIdentity_image present marked system weak agrees X).symm).trans
      ((anchors identity (id_good X) (id_good X)).trans (selectedIdentity_reads present marked system weak agrees X))
  post r f := post present marked system weak agrees read good compose_good pick pick_good correct refine anchors factors r f

end
end NatCubical.Glue.Sections.SignatureLocalizedRoofPreservingAction
