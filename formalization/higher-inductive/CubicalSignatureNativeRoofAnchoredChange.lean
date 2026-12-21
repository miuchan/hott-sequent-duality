import CubicalSignatureNativeRoofProfileBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeRoofAnchoredChange

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeRoofExteriorProfiles (category Profile index request move)
open SignatureNativeRoofProfileBaseChange (anchored arityProjection toAnchor anchorLift chosen)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

section LocalOperation

variable {E F H I A B C D : Presheaf.{u}}
  {p : Map E A} {q : Map F B} {r : Map H C} {s : Map I D}
  {a : Map A C} {b : Map B D} {c : Map A B} {d : Map C D}
  (before : FamilyMap p r a) (after : FamilyMap q s b)
  (across : FamilyMap p q c) (anchor : FamilyMap r s d)
  (baseSquare : c.thenMap b = a.thenMap d)
  (valueSquare : across.value.thenMap after.value = before.value.thenMap anchor.value)

variable (source : before.Lift) (target : after.Lift)
  (firstKan : Kan Cofibrations.original r) (nextKan : Kan Cofibrations.original s)
  {rank : Nat} (box : Box p rank) (ok : Cofibrations.original.allows box.extent)

include baseSquare valueSquare in
/-- Cartesianness transfers the exact composition of just this request.
    The original anchor arrow needs to respect only the projected box. -/
theorem compose_at
    (respects : anchor.value.apply (firstKan.compose (before.mapBox box) ok) =
      nextKan.compose (anchor.mapBox (before.mapBox box)) ok) :
    across.value.apply ((source.liftKan firstKan).compose box ok) =
      (target.liftKan nextKan).compose (across.mapBox box) ok := by
  apply target.ext
  · exact (across.over _).trans ((congrArg c.apply ((source.liftKan firstKan).atUpper box ok)).trans
      ((across.mapBox_upper box).trans ((target.liftKan nextKan).atUpper _ ok).symm))
  · have requests : after.mapBox (across.mapBox box) = anchor.mapBox (before.mapBox box) :=
      Box.ext_components (congrArg (fun map => map.apply box.parameter) baseSquare) rfl
        (congrArg (fun map => map.apply box.cap) valueSquare)
        (fun sub active _ => congrArg (fun map => map.apply (box.side.value sub active)) valueSquare)
    exact (congrArg (fun map => map.apply ((source.liftKan firstKan).compose box ok)) valueSquare).trans
      ((congrArg anchor.value.apply (source.liftKan_preserves firstKan box ok)).trans
        (respects.trans ((nextKan.compose_equal requests.symm ok ok).trans
          (target.liftKan_preserves nextKan (across.mapBox box) ok).symm)))

include baseSquare valueSquare in
/-- The same transfer applies to the entire original-face derived
    filler, which is the equality supplied by the recorded J clauses. -/
theorem filling_at
    (respects : anchor.value.apply (firstKan.cchmFilling.fill (before.mapBox box) ok) =
      nextKan.cchmFilling.fill (anchor.mapBox (before.mapBox box)) ok) :
    across.value.apply ((source.liftKan firstKan).cchmFilling.fill box ok) =
      (target.liftKan nextKan).cchmFilling.fill (across.mapBox box) ok := by
  let enlarged := box.fillingBox
  have enlarged_ok : Cofibrations.original.allows enlarged.extent := Cofibrations.original.union
    (Extent.newest_allowed rank false) (Cofibrations.original.pull ok BoundSides.CubeSub.weaken)
  have sourceBox := before.mapBox_filling box
  have targetBox := (congrArg anchor.mapBox sourceBox).trans (anchor.mapBox_filling (before.mapBox box))
  have chosen : anchor.value.apply (firstKan.compose (before.mapBox enlarged) enlarged_ok) =
      nextKan.compose (anchor.mapBox (before.mapBox enlarged)) enlarged_ok :=
    (congrArg anchor.value.apply (firstKan.compose_equal sourceBox enlarged_ok _)).trans
      (respects.trans (nextKan.compose_equal targetBox.symm _ enlarged_ok))
  exact (compose_at before after across anchor baseSquare valueSquare source target firstKan nextKan
    enlarged enlarged_ok chosen).trans
    ((target.liftKan nextKan).compose_equal (across.mapBox_filling box) enlarged_ok _)

end LocalOperation

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {I J A B : (category arity cell X Y).Obj}
  (edge : (category arity cell X Y).Hom I J)
  (first : (category arity cell X Y).Hom I A) (next : (category arity cell X Y).Hom J B)
  (anchor : (category arity cell X Y).Hom A B)
  (square : (category arity cell X Y).thenDo edge next = (category arity cell X Y).thenDo first anchor)

private abbrev step (R S : (category arity cell X Y).Obj) (move : (category arity cell X Y).Hom R S) :=
  arity.change move.value.old

include square in
/-- The original anchor routes form the exact arity square. -/
theorem arity_square : (step arity cell I J edge).thenMap (step arity cell J B next) =
    (step arity cell I A first).thenMap (step arity cell A B anchor) :=
  (arity.change_comp edge.value.old next.value.old).symm.trans
    ((congrArg (fun arrow => arity.change arrow.value.old) square).trans (arity.change_comp first.value.old anchor.value.old))

private abbrev readFirst := toAnchor arity cell first
private abbrev readNext := toAnchor arity cell next

include square in
private theorem anchor_fits {rank : Nat} (point : (anchored arity cell first).At rank) :
    B.apex.project.apply (anchor.value.value.apply ((readFirst arity cell first).value.apply point)) =
      (step arity cell J B next).apply ((step arity cell I J edge).apply ((arityProjection arity cell first).apply point)) :=
  (anchor.value.display.value.over _).trans
    ((congrArg (step arity cell A B anchor).apply ((readFirst arity cell first).over point)).trans
      (congrArg (fun map => map.apply ((arityProjection arity cell first).apply point))
        (arity_square arity cell edge first next anchor square).symm))

/-- Literal transport of an augmented anchored parameter. Its source
    reads the actual old anchor and maps it through the actual route. -/
def change : FamilyMap (arityProjection arity cell first) (arityProjection arity cell next) (step arity cell I J edge) where
  value := SignatureKaposiKovacsDisplayedUniverse.liftMap (anchorLift arity cell next)
    ((arityProjection arity cell first).thenMap (step arity cell I J edge))
    ((readFirst arity cell first).value.thenMap anchor.value.value)
    (anchor_fits arity cell edge first next anchor square)
  over point := (anchorLift arity cell next).lift_parameter _ _ (anchor_fits arity cell edge first next anchor square point)

/-- The target anchor coordinate is the original routed arrow, without
    an extra change of the chosen operations on that original display. -/
theorem change_anchor : (change arity cell edge first next anchor square).value.thenMap (readNext arity cell next).value =
    (readFirst arity cell first).value.thenMap anchor.value.value :=
  Map.equal_of_apply_eq fun point => (anchorLift arity cell next).lift_value _ _
    (anchor_fits arity cell edge first next anchor square point)

/-- A local composition equality for the original anchor arrow lifts to
    the corresponding request on the augmented arity. -/
theorem change_compose {rank : Nat} (box : Box (arityProjection arity cell first) rank)
    (ok : Cofibrations.original.allows box.extent)
    (respects : anchor.value.value.apply (A.apex.family.kan.compose ((readFirst arity cell first).mapBox box) ok) =
      B.apex.family.kan.compose (anchor.value.display.value.mapBox ((readFirst arity cell first).mapBox box)) ok) :
    (change arity cell edge first next anchor square).value.apply ((chosen arity cell first).compose box ok) =
      (chosen arity cell next).compose ((change arity cell edge first next anchor square).mapBox box) ok :=
  compose_at (readFirst arity cell first) (readNext arity cell next) (change arity cell edge first next anchor square)
    anchor.value.display.value (arity_square arity cell edge first next anchor square)
    (change_anchor arity cell edge first next anchor square) (anchorLift arity cell first) (anchorLift arity cell next)
    A.apex.family.kan B.apex.family.kan box ok respects

/-- Transfer a single whole J filler through the canonical anchored
    arity change, given the equality for the original anchor arrow. -/
theorem change_filling {rank : Nat} (box : Box (arityProjection arity cell first) rank)
    (ok : Cofibrations.original.allows box.extent)
    (respects : anchor.value.value.apply (A.apex.family.kan.cchmFilling.fill ((readFirst arity cell first).mapBox box) ok) =
      B.apex.family.kan.cchmFilling.fill (anchor.value.display.value.mapBox ((readFirst arity cell first).mapBox box)) ok) :
    (change arity cell edge first next anchor square).value.apply ((chosen arity cell first).cchmFilling.fill box ok) =
      (chosen arity cell next).cchmFilling.fill ((change arity cell edge first next anchor square).mapBox box) ok :=
  filling_at (readFirst arity cell first) (readNext arity cell next) (change arity cell edge first next anchor square)
    anchor.value.display.value (arity_square arity cell edge first next anchor square)
    (change_anchor arity cell edge first next anchor square) (anchorLift arity cell first) (anchorLift arity cell next)
    A.apex.family.kan B.apex.family.kan box ok respects

end
end NatCubical.Glue.Sections.SignatureNativeRoofAnchoredChange
