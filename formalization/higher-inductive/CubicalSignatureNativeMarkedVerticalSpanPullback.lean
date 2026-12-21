import CubicalSignatureNativeVaryingReedySpans

namespace NatCubical.Glue.Sections.SignatureNativeMarkedVerticalSpanPullback

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixUniverseModels (Arrow)
open SignatureNativePrefixUniverseVerticalMaps (read write_read write_marked)
open SignatureNativeVaryingSignedSpanCategory (Span Move Marked)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativeEndpointSpanReedyReplacement (joint joint_coordinate endpointPair_ext)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)

universe u x y

noncomputable section

private def identityCone {C : SortCategory.{x,y}} {A D T : C.Obj} (a : C.Hom A T) (b : C.Hom D T)
    (same : D = T) (overId : HEq b (C.id T)) : Pullback a b where
  apex := A
  left := C.id A
  right := same.symm ▸ a
  square := by
    cases same
    cases eq_of_heq overId
    exact (C.id_then _).trans (C.then_id _).symm
  lift first _ _ := first
  lift_left _ _ _ := C.then_id _
  lift_right first next agrees := by
    cases same
    cases eq_of_heq overId
    exact agrees.trans (C.then_id next)
  unique _ _ _ lift reads _ := (C.then_id lift).symm.trans reads

private def identityArityCone {B : Context.{u}} {C : SortCategory.{x,y}}
    {carrier : RoofLocalization.Functor C (SignatureNativeDependentSorts.category B)}
    {paths : SignatureNativePrefixPaths.Paths carrier} (shape : Shape paths)
    {A D T : C.Obj} (a : C.Hom A T) (b : C.Hom D T)
    (same : D = T) (overId : HEq b (C.id T)) :
    SignatureNativePrefixShapePullbacks.AtPullback shape (identityCone a b same overId) := by
  cases same
  cases eq_of_heq overId
  refine {
    square := ?_
    unpack := (shape.change (C.id D)).pullbackProjection (shape.change a)
    unpack_left := ?_
    unpack_right := ?_
    unpack_pair := ?_ }
  · change (shape.change (C.id A)).thenMap (shape.change a) = (shape.change a).thenMap (shape.change (C.id D))
    rw [shape.change_id, shape.change_id]
    rfl
  · exact congrArg ((shape.change (C.id D)).pullbackProjection (shape.change a)).thenMap (shape.change_id A)
  · apply Map.equal_of_apply_eq
    intro d point
    exact point.property.symm.trans (congrArg (fun map => map.apply point.val.2) (shape.change_id D))
  · intro d point
    exact congrArg (fun map => map.apply point) (shape.change_id A)

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private abbrev spans := SignatureNativeVaryingReedySpans.category ends

private theorem signedValues {U V : Span ends} (map : Move ends U V) (side : Bool) :
    map.middle.value.value.thenMap (V.leg side).value.value =
      (U.leg side).value.value.thenMap ((ends side).change map.middle.old).value :=
  congrArg (fun arrow => arrow.value.value) (map.signed side)

private def signedMap {U V : Span ends} (middle : Arrow U.middle V.middle)
    (reads : ∀ side, middle.value.value.thenMap (V.leg side).value.value =
      (U.leg side).value.value.thenMap ((ends side).change middle.old).value) :
    Move ends U V where
  middle := middle
  signed side := Arrow.ext
    ((congrArg (P.models.thenDo middle.old) (V.overId side)).trans
      ((P.models.then_id _).trans ((P.models.id_then _).symm.trans
        (congrArg (fun arrow => P.models.thenDo arrow middle.old) (U.overId side).symm))))
    (reads side)

private theorem endpointInjective (entry : Endpoint S) {D T : P.models.Obj} {b : P.models.Hom D T}
    (same : D = T) (overId : HEq b (P.models.id T)) {d : Nat} :
    Function.Injective (fun point : (entry.family D).family.total.At d => (entry.change b).value.apply point) := by
  cases same
  cases eq_of_heq overId
  intro x y agrees
  rw [entry.map_id] at agrees
  exact agrees

variable {X Y Z : JointSpan ends} (a : spans.Hom X Z) (b : spans.Hom Y Z)
  (same : Y.span.middle.old = Z.span.middle.old) (overId : HEq b.middle.old (P.models.id Z.span.middle.old))
  (marked : Marked ends b)

abbrev earlier : Pullback (D := P.models) a.middle.old b.middle.old :=
  identityCone a.middle.old b.middle.old same overId

private abbrev filled := Classical.choice marked.2

private abbrev middleCone :=
  SignatureNativePrefixUniversePullbacks.chosenPullback a.middle b.middle
    (earlier a b same overId) (filled b marked).kan

private abbrev oldLeft := (middleCone a b same overId marked).left
private abbrev oldRight := (middleCone a b same overId marked).right

private theorem oldLeft_marked : (P.adjoinUniverse S).Marked (oldLeft a b same overId marked) :=
  ⟨P.identityMarked X.span.middle.old,
    ⟨SignatureNativePrefixUniversePullbacks.leftUniform a.middle b.middle (earlier a b same overId)
      (filled b marked).kan (filled b marked)⟩⟩

private def leftUniform :
    BrownDenominators.UniformFillers (over := (oldLeft a b same overId marked).value.value) Cofibrations.original :=
  let left := oldLeft a b same overId marked
  let vertical := read X.span.middle.old left rfl
  Classical.choice ((write_marked X.span.middle.old vertical).mp
    ((write_read X.span.middle.old left rfl).symm ▸ oldLeft_marked a b same overId marked))

private def apexSpan : Span ends where
  middle := (middleCone a b same overId marked).apex
  leg side := (oldLeft a b same overId marked).thenMap (X.span.leg side)
  overId side := (P.models.id_then _).trans (X.span.overId side)
  legMarked side := (P.adjoinUniverse S).composeMarked (oldLeft_marked a b same overId marked) (X.span.legMarked side)

private theorem jointReads :
    (joint (readSpan ends (apexSpan a b same overId marked))).value =
       (oldLeft a b same overId marked).value.value.thenMap (joint (readSpan ends X.span)).value := by
  apply Map.equal_of_apply_eq
  intro d point
  apply endpointPair_ext
  · exact (congrArg (fun rule => rule.value.apply point) (joint_coordinate (readSpan ends (apexSpan a b same overId marked)) false)).trans
      (congrArg (fun rule => rule.value.apply ((oldLeft a b same overId marked).value.value.apply point))
        (joint_coordinate (readSpan ends X.span) false)).symm
  · exact (congrArg (fun rule => rule.value.apply point) (joint_coordinate (readSpan ends (apexSpan a b same overId marked)) true)).trans
      (congrArg (fun rule => rule.value.apply ((oldLeft a b same overId marked).value.value.apply point))
        (joint_coordinate (readSpan ends X.span) true)).symm

/-- The new apex retains the earlier source and both signed names through its left projection. -/
def apex : JointSpan ends where
  span := apexSpan a b same overId marked
  kan := (jointReads a b same overId marked).symm ▸
    DependentSum.composedKan X.kan (leftUniform a b same overId marked).kan

def left : spans.Hom (apex a b same overId marked) X :=
  signedMap (oldLeft a b same overId marked) fun side =>
    (congrArg (fun map => ((apexSpan a b same overId marked).leg side).value.value.thenMap map) ((ends side).map_id _)).symm

private theorem rightReads (side : Bool) :
    (oldRight a b same overId marked).value.value.thenMap (Y.span.leg side).value.value =
      ((apexSpan a b same overId marked).leg side).value.value.thenMap
        ((ends side).change (oldRight a b same overId marked).old).value := by
  let first := oldLeft a b same overId marked
  let next := oldRight a b same overId marked
  let entry := ends side
  have oldSquare : (entry.change a.middle.old).value =
      (entry.change next.old).value.thenMap (entry.change b.middle.old).value :=
    (congrArg (fun map => map.thenMap (entry.change a.middle.old).value) (entry.map_id X.span.middle.old)).symm.trans
      ((entry.map_comp first.old a.middle.old).symm.trans
        ((congrArg (fun move => (entry.change move).value) (earlier a b same overId).square).trans
          (entry.map_comp next.old b.middle.old)))
  have wholeSquare := congrArg (fun (move : Arrow ((middleCone a b same overId marked).apex) Z.span.middle) =>
    move.value.value) (middleCone a b same overId marked).square
  apply Map.equal_of_apply_eq
  intro d point
  apply endpointInjective entry same overId
  exact (congrArg (fun map => map.apply (next.value.value.apply point)) (signedValues b side)).symm.trans
    ((congrArg (fun map => (Z.span.leg side).value.value.apply (map.apply point)) wholeSquare).symm.trans
      ((congrArg (fun map => map.apply (first.value.value.apply point)) (signedValues a side)).trans
        (congrArg (fun map => map.apply ((X.span.leg side).value.value.apply (first.value.value.apply point))) oldSquare)))

def right : spans.Hom (apex a b same overId marked) Y :=
  signedMap (oldRight a b same overId marked) (rightReads a b same overId marked)

theorem left_marked : Marked ends (left a b same overId marked) :=
  oldLeft_marked a b same overId marked

theorem left_earlier : (left a b same overId marked).middle.old = P.models.id X.span.middle.old := rfl

theorem right_earlier : (right a b same overId marked).middle.old = (same.symm ▸ a.middle.old) := rfl

/-- At every exterior rank the two original middle projections are the literal presheaf pullback. -/
def totalPullback : TotalPullback a.middle.value.value b.middle.value.value
    (left a b same overId marked).middle.value.value (right a b same overId marked).middle.value.value :=
  SignatureNativePrefixUniversePullbacks.presheafTotal a.middle b.middle (earlier a b same overId)
    (filled b marked).kan (identityArityCone S a.middle.old b.middle.old same overId)

private theorem square :
    spans.thenDo (left a b same overId marked) a = spans.thenDo (right a b same overId marked) b :=
  Move.ext ends (middleCone a b same overId marked).square

section Lift

variable {W : JointSpan ends} (l : spans.Hom W X) (r : spans.Hom W Y)
  (agrees : spans.thenDo l a = spans.thenDo r b)

private abbrev middleAgrees := congrArg Move.middle agrees

private abbrev lifted := (middleCone a b same overId marked).lift l.middle r.middle (middleAgrees a b l r agrees)

private theorem readLeft (side : Bool) :
    (lifted a b same overId marked l r agrees).value.value.thenMap
        ((apexSpan a b same overId marked).leg side).value.value =
      (W.span.leg side).value.value.thenMap ((ends side).change (lifted a b same overId marked l r agrees).old).value := by
  let toLeft := (middleCone a b same overId marked).lift_left l.middle r.middle (middleAgrees a b l r agrees)
  have earlierReads := (P.models.then_id (lifted a b same overId marked l r agrees).old).symm.trans
    (congrArg Arrow.old toLeft)
  exact (congrArg (fun (move : Arrow W.span.middle X.span.middle) =>
      move.value.value.thenMap (X.span.leg side).value.value) toLeft).trans
    ((signedValues l side).trans
      (congrArg (fun move => (W.span.leg side).value.value.thenMap ((ends side).change move).value) earlierReads.symm))

private def lift : spans.Hom W (apex a b same overId marked) :=
  signedMap (lifted a b same overId marked l r agrees) (readLeft a b same overId marked l r agrees)

end Lift

/-- The original vertical mark has a chosen pullback along any incoming span arrow. -/
def pullback : Pullback (D := spans) a b where
  apex := apex a b same overId marked
  left := left a b same overId marked
  right := right a b same overId marked
  square := square a b same overId marked
  lift := lift a b same overId marked
  lift_left l r agrees :=
    Move.ext ends ((middleCone a b same overId marked).lift_left l.middle r.middle (middleAgrees a b l r agrees))
  lift_right l r agrees :=
    Move.ext ends ((middleCone a b same overId marked).lift_right l.middle r.middle (middleAgrees a b l r agrees))
  unique l r agrees candidate first next :=
    Move.ext ends ((middleCone a b same overId marked).unique l.middle r.middle (middleAgrees a b l r agrees)
      candidate.middle (congrArg Move.middle first) (congrArg Move.middle next))

end
end NatCubical.Glue.Sections.SignatureNativeMarkedVerticalSpanPullback
