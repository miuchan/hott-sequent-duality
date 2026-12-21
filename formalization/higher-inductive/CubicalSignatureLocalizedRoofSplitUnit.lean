import CubicalSignatureLocalizedRoofWordDescent

namespace NatCubical.Glue.Sections.SignatureLocalizedRoofSplitUnit

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open SignatureHypercoverSpanComposition (graph)
open SignatureLocalizedRoofWordDescent (Roof Normalization postcompose postcompose_reads read_equal)

universe u v x y

noncomputable section

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}} (present : Functor S C)
  (marked : ∀ {X Y}, C.Hom X Y → Prop) (system : HypercoverSystem marked)
  (weak : ∀ {X Y}, S.Hom X Y → Prop)

private abbrev source := Localization.category (D := S) weak

variable
  (read : ∀ {X Y : S.Obj}, Roof present marked X Y → (source weak).Hom X Y)
  (refine : ∀ {X Y : S.Obj} {first next : Roof present marked X Y},
    Cocycle.Refinement marked first next → read first = read next)
  (post : ∀ {X Y Z : S.Obj} (r : Roof present marked X Y) (arrow : S.Hom Y Z),
    read (postcompose present marked r arrow) =
      (source weak).thenDo (read r) ((Localization.includeMaps weak).map arrow))

/-- A left inverse of the read identity roof is sufficient. Composing
    each reading with that inverse at its initial object makes the unit exact
    while retaining the entire right action. -/
def normalize (leftInverse : ∀ X : S.Obj, (source weak).Hom X X)
    (split : ∀ X : S.Obj,
      (source weak).thenDo (leftInverse X) (read (graph system (C.id (present.obj X)))) =
        (source weak).id X) :
    Normalization present marked system weak where
  read {X _} roof := (source weak).thenDo (leftInverse X) (read roof)
  refine {X _ _ _} edge := congrArg ((source weak).thenDo (leftInverse X)) (refine edge)
  unit X := split X
  post {X _ _} roof arrow :=
    (congrArg ((source weak).thenDo (leftInverse X)) (post roof arrow)).trans
      ((source weak).assoc _ _ _).symm

include system refine in
/-- A single exact representative suffices for the forward action of
    a specified strict arrow. -/
theorem post_of_representative {X Y Z : S.Obj} (r selected : Roof present marked X Y)
    (recovered : Localization.fraction marked selected = Localization.fraction marked r)
    (arrow : S.Hom Y Z)
    (onSelected : read (postcompose present marked selected arrow) =
      (source weak).thenDo (read selected) ((Localization.includeMaps weak).map arrow)) :
    read (postcompose present marked r arrow) =
      (source weak).thenDo (read r) ((Localization.includeMaps weak).map arrow) := by
  let ambient := Localization.category (D := C) marked
  have first := read_equal present marked system weak read refine recovered
  have next := read_equal present marked system weak read refine
    ((postcompose_reads present marked r arrow).trans
      ((congrArg (fun f => ambient.thenDo f ((Localization.includeMaps marked).map (present.map arrow)))
        recovered.symm).trans (postcompose_reads present marked selected arrow).symm))
  exact next.trans (onSelected.trans
    (congrArg (fun f => (source weak).thenDo f ((Localization.includeMaps weak).map arrow)) first))

include system refine in
/-- It suffices to check the forward action on the actual representatives
    chosen by the normalization. Their ambient correctness transports
    the test to every original roof before and after postcomposition. -/
theorem post_of_chosen
    (choice : ∀ {X Y : S.Obj}, Roof present marked X Y → Cocycle weak X Y)
    (mapRoof : ∀ {X Y : S.Obj}, Cocycle weak X Y → Roof present marked X Y)
    (recovered : ∀ {X Y : S.Obj} (r : Roof present marked X Y),
      Localization.fraction marked (mapRoof (choice r)) = Localization.fraction marked r)
    (onChosen : ∀ {X Y Z : S.Obj} (r : Roof present marked X Y) (arrow : S.Hom Y Z),
      read (postcompose present marked (mapRoof (choice r)) arrow) =
        (source weak).thenDo (read (mapRoof (choice r))) ((Localization.includeMaps weak).map arrow))
    {X Y Z : S.Obj} (r : Roof present marked X Y) (arrow : S.Hom Y Z) :
    read (postcompose present marked r arrow) =
      (source weak).thenDo (read r) ((Localization.includeMaps weak).map arrow) :=
  post_of_representative present marked system weak read refine r (mapRoof (choice r)) (recovered r) arrow (onChosen r arrow)

include system refine in
/-- Ambient-correct representatives also allow the test to be stated
    on all roofs of original source objects. -/
theorem post_of_selected
    (choice : ∀ {X Y : S.Obj}, Roof present marked X Y → Cocycle weak X Y)
    (mapRoof : ∀ {X Y : S.Obj}, Cocycle weak X Y → Roof present marked X Y)
    (recovered : ∀ {X Y : S.Obj} (r : Roof present marked X Y),
      Localization.fraction marked (mapRoof (choice r)) = Localization.fraction marked r)
    (onSelected : ∀ {X Y Z : S.Obj} (r : Cocycle weak X Y) (arrow : S.Hom Y Z),
      read (postcompose present marked (mapRoof r) arrow) =
        (source weak).thenDo (read (mapRoof r)) ((Localization.includeMaps weak).map arrow))
    {X Y Z : S.Obj} (r : Roof present marked X Y) (arrow : S.Hom Y Z) :
    read (postcompose present marked r arrow) =
      (source weak).thenDo (read r) ((Localization.includeMaps weak).map arrow) :=
  post_of_chosen present marked system weak read refine choice mapRoof recovered
    (fun original f => onSelected (choice original) f) r arrow

/-- A roof with both of its actual legs marked gives an invertible
    original localization arrow. -/
def invertible_fraction {X Y : S.Obj} (roof : Cocycle weak X Y) (right : weak roof.right) :
    Inverse (Localization.fraction weak roof) :=
  let first := Localization.inverts weak roof.left roof.cover
  composeInverse ⟨(Localization.includeMaps weak).map roof.left, first.inv_forward, first.forward_inv⟩
    (Localization.inverts weak roof.right right)

end
end NatCubical.Glue.Sections.SignatureLocalizedRoofSplitUnit
