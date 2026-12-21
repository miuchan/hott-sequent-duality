import CubicalSignatureSimplicialHornGridAttachment
import CubicalSignatureBisimplicialDiagonalAttachment

namespace NatCubical.Glue.Sections.SignatureSimplicialMonoProduct

open SignatureSimplicialRealization (Simplicial Bisimplicial)
open SignatureSimplicialBoundaryProduct (Subobject box total latchingSubobject attachmentChart attachmentChartBack
  attachmentChart_split attachmentChartBack_split attachmentChart_reads)
open SignatureBisimplicialRelativeAttachment (Subdiagram previously inImage)
open SignatureBisimplicialSkeletalAttachment (external earlier boundary boundaryInclusion)
open SignatureSimplicialFiltrationLifting (Lifts Square Filler)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)

universe u
noncomputable section

variable {B X E T : Simplicial.{u}} (A : Subobject B) (C : Subobject X)

def union : Subdiagram (external B X) where
  holds value := A.holds value.1 ∨ C.holds value.2
  inner {_p _q _next} a {value} old := old.imp id (C.restrict a value.2)
  outer {_p _next _q} a {value} old := old.imp (A.restrict a value.1) id

abbrev boxMap := (union A C).include_.diagonal

def preceding {n : Nat} (value : B.grade n) : Prop :=
  A.holds value ∨ ∃ k, k < n ∧ ∃ shape : OrdinalMap n k, ∃ source : B.grade k, B.restrict shape source = value

theorem latch_iff {n d : Nat} (value : B.grade n) (point : X.grade d) :
    (latchingSubobject n (union A C).include_).holds (value, point) ↔
      preceding A value ∨ C.holds point := by
  change inImage (union A C).include_ (value, point) ∨ earlier (external B X) n (value, point) ↔ _
  refine ⟨?_, ?_⟩
  · rintro (⟨⟨_, inUnion⟩, rfl⟩ | ⟨k, smaller, shape, source, reads⟩)
    · exact inUnion.imp Or.inl id
    · exact Or.inl (Or.inr ⟨k, smaller, shape, source.1, congrArg Prod.fst reads⟩)
  · rintro ((inA | ⟨k, smaller, shape, source, reads⟩) | inC)
    · exact Or.inl ⟨⟨(value, point), Or.inl inA⟩, rfl⟩
    · exact Or.inr ⟨k, smaller, shape, (source, point), Prod.ext reads rfl⟩
    · exact Or.inl ⟨⟨(value, point), Or.inr inC⟩, rfl⟩

def localPart {n : Nat} (value : B.grade n) : Subobject X where
  holds point := preceding A value ∨ C.holds point
  restrict a point old := old.imp id (C.restrict a point)

variable (n : Nat) (test : Simplicial.Map E T)

def localLift (standard : Lifts (box n C).include_ test) (value : B.grade n) :
    Lifts (box n (localPart A C value)).include_ test := by
  classical
  by_cases old : preceding A value
  · let back : Simplicial.Map (total (X := X) n) (box n (localPart A C value)).domain :=
      ⟨fun point => ⟨point, Or.inr (Or.inl old)⟩, fun _ _ => rfl⟩
    exact Lifts.alongInverse _ back rfl rfl
  · let forward : Simplicial.Map (box n (localPart A C value)).domain (box n C).domain :=
      ⟨fun point => ⟨point.val, point.property.imp id (fun p => p.elim (fun p => (old p).elim) id)⟩, fun _ _ => rfl⟩
    let back : Simplicial.Map (box n C).domain (box n (localPart A C value)).domain :=
      ⟨fun point => ⟨point.val, point.property.imp id Or.inr⟩, fun _ _ => rfl⟩
    exact Lifts.compose (Lifts.alongInverse forward back rfl rfl) standard

private abbrev Latch := latchingSubobject n (union A C).include_

private def flattenDomain : Simplicial.Map (box n (Latch A C n)).domain
    (Simplicial.sum fun value : B.grade n => (box n (localPart A C value)).domain) :=
  ⟨fun point => ⟨point.val.2.1, ⟨(point.val.1, point.val.2.2),
    point.property.imp id (fun old => (latch_iff A C point.val.2.1 point.val.2.2).mp old)⟩⟩, fun _ _ => rfl⟩

private def unflattenDomain : Simplicial.Map
    (Simplicial.sum fun value : B.grade n => (box n (localPart A C value)).domain)
    (box n (Latch A C n)).domain :=
  ⟨fun point => ⟨(point.2.val.1, (point.1, point.2.val.2)),
    point.2.property.imp id (fun old => (latch_iff A C point.1 point.2.val.2).mpr old)⟩, fun _ _ => rfl⟩

private def flattenAmbient : Simplicial.Map (total (X := (external B X).row n) n)
    (Simplicial.sum fun _ : B.grade n => total (X := X) n) :=
  ⟨fun point => ⟨point.2.1, (point.1, point.2.2)⟩, fun _ _ => rfl⟩

private def unflattenAmbient : Simplicial.Map
    (Simplicial.sum fun _ : B.grade n => total (X := X) n)
    (total (X := (external B X).row n) n) :=
  ⟨fun point => (point.2.1, (point.1, point.2.2)), fun _ _ => rfl⟩

def latchingLift (standard : Lifts (box n C).include_ test) :
    Lifts (box n (Latch A C n)).include_ test := by
  let flat := Lifts.alongInverse (flattenDomain A C n) (unflattenDomain A C n) rfl rfl (test := test)
  let summands := Lifts.sums (fun value : B.grade n => (box n (localPart A C value)).include_)
    (fun value => localLift A C n test standard value)
  let back := Lifts.alongInverse (unflattenAmbient (B := B) (X := X) n)
    (flattenAmbient (B := B) (X := X) n) rfl rfl (test := test)
  exact Lifts.compose (Lifts.compose flat summands) back

omit n in
/-- Arbitrary monomorphism-by-subobject products follow by the
    relative simplicial skeletal filtration. The latching pieces are
    coproducts of actual boundary products and identity maps. -/
def boxLifts (standard : ∀ k, Lifts (box k C).include_ test) : Lifts (boxMap A C) test :=
  SignatureBisimplicialDiagonalAttachment.liftDiagonal (union A C).include_ test
    (fun _ _ _ _ same => Subtype.ext same) (fun k => by
      have chartLift : Lifts (attachmentChart k (union A C).include_) test :=
        Lifts.alongInverse _ (attachmentChartBack k (union A C).include_)
          (attachmentChart_split k (union A C).include_) (attachmentChartBack_split k (union A C).include_)
      exact attachmentChart_reads k (union A C).include_ ▸ Lifts.compose chartLift
        (latchingLift A C k test (standard k)))

omit C n in
def hornBoxLifts (horn : SignatureSimplicialHorn.Shape) (kan : SignatureSimplicialHorn.Kan test) :
    Lifts (boxMap A (SignatureSimplicialHorn.subobject.{u} horn)) test :=
  boxLifts A (SignatureSimplicialHorn.subobject.{u} horn) test
    (fun k => SignatureSimplicialHornGridAttachment.basicProducts k horn test kan)

section Mono

variable {D : Simplicial.{u}} (f : Simplicial.Map D B)

def image : Subobject B where
  holds value := ∃ point : D.grade _, f.apply point = value
  restrict a _ := fun ⟨point, reads⟩ =>
    ⟨D.restrict a point, (f.natural a point).trans (congrArg (B.restrict a) reads)⟩

def imageName : Simplicial.Map D (image f).domain where
  apply value := ⟨f.apply value, value, rfl⟩
  natural a value := Subtype.ext (f.natural a value)

def imageRead (mono : ∀ n, Function.Injective (f.apply (n := n))) : Simplicial.Map (image f).domain D where
  apply value := Classical.choose value.property
  natural a value := mono _ ((Classical.choose_spec ((image f).domain.restrict a value).property).trans
    ((congrArg (B.restrict a) (Classical.choose_spec value.property)).symm.trans (f.natural a _).symm))

theorem imageName_read (mono : ∀ n, Function.Injective (f.apply (n := n))) :
    (imageName f).thenMap (imageRead f mono) = Simplicial.Map.identity D :=
  Simplicial.Map.ext fun value => mono _ (Classical.choose_spec ((imageName f).apply value).property)

theorem imageRead_name (mono : ∀ n, Function.Injective (f.apply (n := n))) :
    (imageRead f mono).thenMap (imageName f) = Simplicial.Map.identity (image f).domain :=
  Simplicial.Map.ext fun value => Subtype.ext (Classical.choose_spec value.property)

theorem imageName_original : (imageName f).thenMap (image f).include_ = f := rfl

def endpointHorn (side : Bool) : SignatureSimplicialHorn.Shape :=
  ⟨0, if side then 1 else 0⟩

theorem endpoint_exact (side : Bool) {d : Nat} (time : OrdinalMap d 1) :
    SignatureSimplicialHorn.inHorn (endpointHorn side) time ↔ time = constantTime d side := by
  cases side with
  | false =>
    change (∃ face : Fin 2, face ≠ 0 ∧ ∀ i, time.value i ≠ face) ↔ _
    refine ⟨?_, ?_⟩
    · rintro ⟨face, other, avoids⟩
      have faceOne : face.val = 1 := by
        have bound := face.isLt
        have different : face.val ≠ 0 := fun same => other (Fin.ext same)
        omega
      apply SignatureSimplicialOrdinals.ext
      intro i
      have bound := (time.value i).isLt
      have different : (time.value i).val ≠ face.val := fun same => avoids i (Fin.ext same)
      exact Fin.ext (show (time.value i).val = 0 by omega)
    · rintro rfl
      exact ⟨1, by decide, fun _ => show (0 : Fin 2) ≠ 1 by decide⟩
  | true =>
    change (∃ face : Fin 2, face ≠ 1 ∧ ∀ i, time.value i ≠ face) ↔ _
    refine ⟨?_, ?_⟩
    · rintro ⟨face, other, avoids⟩
      have faceZero : face.val = 0 := by
        have bound := face.isLt
        have different : face.val ≠ 1 := fun same => other (Fin.ext same)
        omega
      apply SignatureSimplicialOrdinals.ext
      intro i
      have bound := (time.value i).isLt
      have different : (time.value i).val ≠ face.val := fun same => avoids i (Fin.ext same)
      exact Fin.ext (show (time.value i).val = 1 by omega)
    · rintro rfl
      exact ⟨0, by decide, fun _ => show (1 : Fin 2) ≠ 0 by decide⟩

omit A C n in
def endpointBoxLifts (kan : SignatureSimplicialHorn.Kan test) (side : Bool) :
    Lifts (boxMap (image f) (SignatureSimplicialHorn.subobject.{u} (endpointHorn side))) test :=
  hornBoxLifts (image f) test (endpointHorn side) kan

end Mono

section BoundaryDetection

def emptyPoint : Subobject (Simplicial.Point : Simplicial.{u}) :=
  ⟨fun _ => False, fun _ _ missing => missing⟩

private def boundaryRead (k : Nat) : Simplicial.Map (box k emptyPoint.{u}).domain (boundary.{u} k) :=
  ⟨fun point => ⟨point.val.1, point.property.elim id False.elim⟩, fun _ _ => rfl⟩

private def boundaryName (k : Nat) : Simplicial.Map (boundary.{u} k) (box k emptyPoint.{u}).domain :=
  ⟨fun point => ⟨(point.val, PUnit.unit), Or.inl point.property⟩, fun _ _ => rfl⟩

private def representableRead (k : Nat) :
    Simplicial.Map (total (X := Simplicial.Point) k) (SignatureBisimplicialSkeletalAttachment.representable.{u} k) :=
  ⟨Prod.fst, fun _ _ => rfl⟩

private def representableName (k : Nat) :
    Simplicial.Map (SignatureBisimplicialSkeletalAttachment.representable.{u} k) (total (X := Simplicial.Point) k) :=
  ⟨fun point => (point, PUnit.unit), fun _ _ => rfl⟩

/-- Dropping the unit parameter identifies the empty-wall test with
    an ordinary boundary square, retaining its prescribed maps. -/
def ordinaryBoundarySquare {test : Simplicial.Map E T} (k : Nat)
    (square : Square (box k emptyPoint.{u}).include_ test) :
    Square (boundaryInclusion.{u} k) test :=
  ⟨(boundaryName k).thenMap square.top, (representableName k).thenMap square.bottom,
    congrArg (boundaryName k).thenMap square.commutes⟩

def fillEmptyWall {test : Simplicial.Map E T} (k : Nat)
    {square : Square (box k emptyPoint.{u}).include_ test}
    (filled : Filler (ordinaryBoundarySquare k square)) : Filler square :=
  ⟨(representableRead k).thenMap filled.map,
    congrArg (boundaryRead k).thenMap filled.readsTop,
    congrArg (representableRead k).thenMap filled.readsBottom⟩

def readOrdinaryFiller {test : Simplicial.Map E T} (k : Nat)
    {square : Square (box k emptyPoint.{u}).include_ test}
    (filled : Filler square) : Filler (ordinaryBoundarySquare k square) :=
  ⟨(representableName k).thenMap filled.map,
    congrArg (boundaryName k).thenMap filled.readsTop,
    congrArg (representableName k).thenMap filled.readsBottom⟩

private def addPointToBoundaryLift {test : Simplicial.Map E T} (k : Nat)
    (boundaryLifts : Lifts (boundaryInclusion.{u} k) test) : Lifts (box k emptyPoint.{u}).include_ test := fun square =>
  fillEmptyWall k (boundaryLifts (ordinaryBoundarySquare k square))

def imageLiftsFromBoundaries {test : Simplicial.Map E T}
    (boundaryLifts : ∀ k, Lifts (boundaryInclusion.{u} k) test) (A : Subobject B) : Lifts A.include_ test := by
  let sourceRead : Simplicial.Map A.domain (union A emptyPoint.{u}).domain.diagonal :=
    ⟨fun point => ⟨(point.val, PUnit.unit), Or.inl point.property⟩, fun _ _ => rfl⟩
  let sourceName : Simplicial.Map (union A emptyPoint.{u}).domain.diagonal A.domain :=
    ⟨fun point => ⟨point.val.1, point.property.elim id False.elim⟩, fun _ _ => rfl⟩
  let targetRead : Simplicial.Map (external B Simplicial.Point).diagonal B :=
    ⟨Prod.fst, fun _ _ => rfl⟩
  let targetName : Simplicial.Map B (external B Simplicial.Point).diagonal :=
    ⟨fun point => (point, PUnit.unit), fun _ _ => rfl⟩
  exact Lifts.compose
    (Lifts.compose (Lifts.alongInverse sourceRead sourceName rfl rfl)
      (boxLifts A emptyPoint test (fun k => addPointToBoundaryLift k (boundaryLifts k))))
    (Lifts.alongInverse targetRead targetName rfl rfl)

/-- Ordinary boundary inclusions detect lifting against every mono. -/
def monoLiftsFromBoundaries {test : Simplicial.Map E T}
    (boundaryLifts : ∀ k, Lifts (boundaryInclusion.{u} k) test) {D : Simplicial.{u}} (f : Simplicial.Map D B)
    (mono : ∀ n, Function.Injective (f.apply (n := n))) : Lifts f test := by
  rw [← imageName_original f]
  exact Lifts.compose (Lifts.alongInverse (imageName f) (imageRead f mono) (imageName_read f mono) (imageRead_name f mono))
    (imageLiftsFromBoundaries boundaryLifts (image f))

end BoundaryDetection

end
end NatCubical.Glue.Sections.SignatureSimplicialMonoProduct
