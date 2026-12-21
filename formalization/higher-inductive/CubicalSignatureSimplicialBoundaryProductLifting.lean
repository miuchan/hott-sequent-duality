import CubicalSignatureSimplicialMappingObject
import CubicalSignatureSimplicialBoundaryProduct
import CubicalSignatureSimplicialReedyComparison

namespace NatCubical.Glue.Sections.SignatureSimplicialBoundaryProductLifting

open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (product productMap exponent precompose postcompose pre_post curry uncurry
  curry_source curry_domain curry_target uncurry_source uncurry_domain uncurry_target curry_uncurry uncurry_curry)
open SignatureBisimplicialSkeletalAttachment (boundary boundaryInclusion)
open SignatureSimplicialBoundaryProduct (Subobject box boxPushout intersectionToBoundary intersectionToInner takeBoundary takeInner)
open SignatureSimplicialFiltrationLifting (Square Filler Lifts)
open SignatureSimplicialReedyComparison (TestClass Against)

universe u

noncomputable section

variable {E T : Simplicial.{u}} (n : Nat) (test : Simplicial.Map E T)

local notation "Δ" => SignatureBisimplicialSkeletalAttachment.representable

private abbrev pre (Y : Simplicial.{u}) := precompose (Y := Y) (boundaryInclusion n)
private abbrev post (A : Simplicial.{u}) := postcompose (K := A) test

/-- The ordinary relative mapping object of the test along the
    standard boundary. Its two cells agree on the entire boundary. -/
def relativeTarget : Simplicial.{u} where
  grade k := {pair : (exponent (boundary n) E).grade k × (exponent (Δ n) T).grade k //
    (post test (boundary n)).apply pair.1 = (pre n T).apply pair.2}
  restrict a point := ⟨((exponent (boundary n) E).restrict a point.val.1, (exponent (Δ n) T).restrict a point.val.2),
    ((post test (boundary n)).natural a point.val.1).trans
      ((congrArg ((exponent (boundary n) T).restrict a) point.property).trans ((pre n T).natural a point.val.2).symm)⟩
  ident point := Subtype.ext (Prod.ext ((exponent (boundary n) E).ident point.val.1) ((exponent (Δ n) T).ident point.val.2))
  comp a b point := Subtype.ext (Prod.ext ((exponent (boundary n) E).comp a b point.val.1)
    ((exponent (Δ n) T).comp a b point.val.2))

def relativeTest : Simplicial.Map (exponent (Δ n) E) (relativeTarget n test) where
  apply point := ⟨((pre n E).apply point, (post test (Δ n)).apply point), rfl⟩
  natural a point := Subtype.ext (Prod.ext ((pre n E).natural a point) ((post test (Δ n)).natural a point))

def readBoundary : Simplicial.Map (relativeTarget n test) (exponent (boundary n) E) := ⟨fun point => point.val.1, fun _ _ => rfl⟩

def readFull : Simplicial.Map (relativeTarget n test) (exponent (Δ n) T) := ⟨fun point => point.val.2, fun _ _ => rfl⟩

theorem relativeTarget_agrees : (readBoundary n test).thenMap (post test (boundary n)) =
    (readFull n test).thenMap (pre n T) := Simplicial.Map.ext fun point => point.property

variable {X : Simplicial.{u}} (C : Subobject X)

private abbrev boundaryInBox := takeBoundary (X := X) n C
private abbrev insideInBox := takeInner (X := X) n C
private abbrev boxMap := (box n C).include_

section FromBox

variable (square : Square (boxMap n C) test)

private abbrev boundaryTop := (boundaryInBox n C).thenMap square.top
private abbrev innerTop := (insideInBox n C).thenMap square.top

private theorem boundary_agrees : (curry (boundaryTop n test C square)).thenMap (post test (boundary n)) =
    (curry square.bottom).thenMap (pre n T) :=
  (curry_target (boundaryTop n test C square) test).symm.trans
    ((congrArg curry (congrArg (boundaryInBox n C).thenMap square.commutes)).trans
      (curry_domain (boundaryInclusion n) square.bottom))

private def bottomRelative : Simplicial.Map X (relativeTarget n test) where
  apply point := ⟨((curry (boundaryTop n test C square)).apply point, (curry square.bottom).apply point),
    congrArg (fun map => map.apply point) (boundary_agrees n test C square)⟩
  natural a point := Subtype.ext (Prod.ext ((curry (boundaryTop n test C square)).natural a point) ((curry square.bottom).natural a point))

private theorem inner_agrees : (curry (innerTop n test C square)).thenMap (pre n E) =
    C.include_.thenMap (curry (boundaryTop n test C square)) :=
  (curry_domain (boundaryInclusion n) (innerTop n test C square)).symm.trans
    ((congrArg curry (congrArg (·.thenMap square.top) (boxPushout n C).square).symm).trans
      (curry_source C.include_ (boundaryTop n test C square)))

/-- A lifting square against the literal pushout product corresponds
    to a lifting square against the relative mapping object. -/
def toRelativeSquare : Square C.include_ (relativeTest n test) where
  top := curry (innerTop n test C square)
  bottom := bottomRelative n test C square
  commutes := Simplicial.Map.ext fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (inner_agrees n test C square))
    (congrArg (fun map => map.apply point)
      ((curry_target (innerTop n test C square) test).symm.trans
        ((congrArg curry (congrArg (insideInBox n C).thenMap square.commutes)).trans (curry_source C.include_ square.bottom)))))

variable (fill : Filler (toRelativeSquare n test C square))

private theorem lift_readsBoundary : fill.map.thenMap (pre n E) = curry (boundaryTop n test C square) :=
  congrArg (·.thenMap (readBoundary n test)) fill.readsBottom

private theorem lift_readsFull : fill.map.thenMap (post test (Δ n)) = curry square.bottom :=
  congrArg (·.thenMap (readFull n test)) fill.readsBottom

/-- Uncurry a relative filler. The two exact reads determine the
    entire boundary-box read by its actual pushout universal property. -/
def readRelativeFiller : Filler square where
  map := uncurry fill.map
  readsTop := (boxPushout n C).unique _ _
    ((uncurry_domain (boundaryInclusion n) fill.map).symm.trans
      ((congrArg uncurry (lift_readsBoundary n test C square fill)).trans (uncurry_curry (boundaryTop n test C square))))
    ((uncurry_source C.include_ fill.map).symm.trans
      ((congrArg uncurry fill.readsTop).trans (uncurry_curry (innerTop n test C square))))
  readsBottom := (uncurry_target fill.map test).symm.trans
    ((congrArg uncurry (lift_readsFull n test C square fill)).trans (uncurry_curry square.bottom))

end FromBox

def boxLifts (relative : Lifts C.include_ (relativeTest n test)) : Lifts (boxMap n C) test := fun square =>
  readRelativeFiller n test C square (relative (toRelativeSquare n test C square))

section FromRelative

variable (square : Square C.include_ (relativeTest n test))

private abbrev lowerSide := uncurry (square.bottom.thenMap (readBoundary n test))
private abbrev innerSide := uncurry square.top
private abbrev fullSide := uncurry (square.bottom.thenMap (readFull n test))

private theorem relative_agrees : (intersectionToBoundary n C).thenMap (lowerSide n test C square) =
    (intersectionToInner n C).thenMap (innerSide n test C square) :=
  (uncurry_source C.include_ (square.bottom.thenMap (readBoundary n test))).symm.trans
    ((congrArg uncurry (congrArg (·.thenMap (readBoundary n test)) square.commutes).symm).trans
      (uncurry_domain (boundaryInclusion n) square.top))

private abbrev assembled := (boxPushout n C).glue (lowerSide n test C square) (innerSide n test C square)
  (relative_agrees n test C square)

private theorem assembled_boundary : (boundaryInBox n C).thenMap (assembled n test C square) = lowerSide n test C square :=
  (boxPushout n C).readsLeft _ _ _

private theorem assembled_inner : (insideInBox n C).thenMap (assembled n test C square) = innerSide n test C square :=
  (boxPushout n C).readsRight _ _ _

private theorem lower_side_agrees : (lowerSide n test C square).thenMap test =
    ((boundaryInBox n C).thenMap (boxMap n C)).thenMap (fullSide n test C square) :=
  (uncurry_target (square.bottom.thenMap (readBoundary n test)) test).symm.trans
    ((congrArg uncurry (congrArg square.bottom.thenMap (relativeTarget_agrees n test))).trans
      (uncurry_domain (boundaryInclusion n) (square.bottom.thenMap (readFull n test))))

private theorem inner_side_agrees : (innerSide n test C square).thenMap test =
    ((insideInBox n C).thenMap (boxMap n C)).thenMap (fullSide n test C square) :=
  (uncurry_target square.top test).symm.trans
    ((congrArg uncurry (congrArg (·.thenMap (readFull n test)) square.commutes)).trans
      (uncurry_source C.include_ (square.bottom.thenMap (readFull n test))))

/-- Assemble the two exact families of boundary restrictions into the
    original pushout-product square for the same test. -/
def toBoxSquare : Square (boxMap n C) test where
  top := assembled n test C square
  bottom := fullSide n test C square
  commutes := (boxPushout n C).unique _ _
    ((congrArg (·.thenMap test) (assembled_boundary n test C square)).trans (lower_side_agrees n test C square))
    ((congrArg (·.thenMap test) (assembled_inner n test C square)).trans (inner_side_agrees n test C square))

variable (fill : Filler (toBoxSquare n test C square))

private theorem boxFill_boundary : (curry fill.map).thenMap (pre n E) = square.bottom.thenMap (readBoundary n test) :=
  (curry_domain (boundaryInclusion n) fill.map).symm.trans
    ((congrArg curry ((congrArg (boundaryInBox n C).thenMap fill.readsTop).trans (assembled_boundary n test C square))).trans
      (curry_uncurry (square.bottom.thenMap (readBoundary n test))))

private theorem boxFill_full : (curry fill.map).thenMap (post test (Δ n)) = square.bottom.thenMap (readFull n test) :=
  (curry_target fill.map test).symm.trans
    ((congrArg curry fill.readsBottom).trans (curry_uncurry (square.bottom.thenMap (readFull n test))))

/-- Curry a literal box filler. The two matching coordinates recover
    the requested entire map into the relative mapping object. -/
def readBoxFiller : Filler square where
  map := curry fill.map
  readsTop := (curry_source C.include_ fill.map).symm.trans
    ((congrArg curry ((congrArg (insideInBox n C).thenMap fill.readsTop).trans (assembled_inner n test C square))).trans
      (curry_uncurry square.top))
  readsBottom := Simplicial.Map.ext fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (boxFill_boundary n test C square fill))
    (congrArg (fun map => map.apply point) (boxFill_full n test C square fill)))

end FromRelative

def relativeLifts (boxed : Lifts (boxMap n C) test) : Lifts C.include_ (relativeTest n test) := fun square =>
  readBoxFiller n test C square (boxed (toBoxSquare n test C square))

/-- Specifying that the original tests are detected by a chosen family
    of actual subobject inclusions. In the Kan case these are the horns. -/
structure TestBasis (tests : TestClass.{u}) where
  label : Type u
  simplex : label → Simplicial.{u}
  subobject : ∀ mark, Subobject (simplex mark)
  detects : ∀ {E T : Simplicial.{u}} (test : Simplicial.Map E T),
    (∀ mark, Lifts (subobject mark).include_ test) → tests test

variable {tests : TestClass.{u}} (basis : TestBasis tests)

/-- It suffices to fill the pushout product of each standard boundary
    with the detecting inclusions against the original tests. This
    verifies the boundary-product rule on all left-lifting inclusions. -/
def boundaryProductFromBasis
    (generator : ∀ (n : Nat) (label : basis.label), Against tests (box n (basis.subobject label)).include_)
    {X : Simplicial.{u}} (n : Nat) (C : Subobject X) (against : Against tests C.include_) :
    Against tests (box n C).include_ := fun test passed =>
  let relativePassed := basis.detects (relativeTest n test) fun label =>
    relativeLifts n test (basis.subobject label) (generator n label test passed)
  boxLifts n test C (against (relativeTest n test) relativePassed)

end
end NatCubical.Glue.Sections.SignatureSimplicialBoundaryProductLifting
