import CubicalSignatureNativeMixedPrefixes
import CubicalSignatureMarkedRoofPathCompletion
import CubicalSignatureCocycleNerveInitiality

namespace NatCubical.Glue.Sections.SignatureNativeJointRoofReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle Pullback)
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open SignatureCocycleNerveInitiality (Contraction)

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B)

private abbrev C := P.models

set_option hygiene false in
local infixl:70 " ≫ₘ " => (C P).thenDo

/-- Use the actual chosen matching pullback over the old terminal
    object, keeping all earlier fibrations. -/
def product (X Y : (C P).Obj) : Pullback (P.terminal.arrow X) (P.terminal.arrow Y) :=
  (P.pullback _ _ (P.terminalFib Y)).1.cone

variable {P}

private theorem terminal_agrees {A X Y : (C P).Obj} (left : (C P).Hom A X) (right : (C P).Hom A Y) :
    left ≫ₘ P.terminal.arrow X = right ≫ₘ P.terminal.arrow Y :=
  (P.terminal.unique _).trans (P.terminal.unique _).symm

def pair {A X Y : (C P).Obj} (left : (C P).Hom A X) (right : (C P).Hom A Y) :
    (C P).Hom A (product P X Y).apex :=
  (product P X Y).lift left right (terminal_agrees left right)

theorem pair_left {A X Y : (C P).Obj} (left : (C P).Hom A X) (right : (C P).Hom A Y) :
    pair left right ≫ₘ (product P X Y).left = left :=
  (product P X Y).lift_left _ _ _

theorem pair_right {A X Y : (C P).Obj} (left : (C P).Hom A X) (right : (C P).Hom A Y) :
    pair left right ≫ₘ (product P X Y).right = right :=
  (product P X Y).lift_right _ _ _

theorem pair_ext {A X Y : (C P).Obj} {first next : (C P).Hom A (product P X Y).apex}
    (left : first ≫ₘ (product P X Y).left = next ≫ₘ (product P X Y).left)
    (right : first ≫ₘ (product P X Y).right = next ≫ₘ (product P X Y).right) : first = next :=
  ((product P X Y).unique _ _ (terminal_agrees (next ≫ₘ (product P X Y).left) (next ≫ₘ (product P X Y).right))
    first left right).trans
  ((product P X Y).unique _ _ (terminal_agrees (next ≫ₘ (product P X Y).left) (next ≫ₘ (product P X Y).right))
    next rfl rfl).symm

theorem pair_pre {A V X Y : (C P).Obj} (f : (C P).Hom A V) (left : (C P).Hom V X) (right : (C P).Hom V Y) :
    f ≫ₘ pair left right = pair (f ≫ₘ left) (f ≫ₘ right) := by
  apply pair_ext
  · exact ((C P).assoc _ _ _).trans
      ((congrArg ((C P).thenDo f) (pair_left left right)).trans (pair_left _ _).symm)
  · exact ((C P).assoc _ _ _).trans
      ((congrArg ((C P).thenDo f) (pair_right left right)).trans (pair_right _ _).symm)

section AnyCone

variable {X Y T : (C P).Obj} {a : (C P).Hom X T} {b : (C P).Hom Y T}

private def compare (first next : Pullback a b) : (C P).Hom first.apex next.apex :=
  next.lift first.left first.right first.square

private theorem compare_left (first next : Pullback a b) : compare first next ≫ₘ next.left = first.left :=
  next.lift_left _ _ _

private theorem compare_right (first next : Pullback a b) : compare first next ≫ₘ next.right = first.right :=
  next.lift_right _ _ _

private theorem compare_cancel (first next : Pullback a b) :
    compare first next ≫ₘ compare next first = (C P).id first.apex := by
  let composite := compare first next ≫ₘ compare next first
  have left : composite ≫ₘ first.left = first.left := ((C P).assoc _ _ _).trans
    ((congrArg ((C P).thenDo (compare first next)) (compare_left next first)).trans (compare_left first next))
  have right : composite ≫ₘ first.right = first.right := ((C P).assoc _ _ _).trans
    ((congrArg ((C P).thenDo (compare first next)) (compare_right next first)).trans (compare_right first next))
  exact (first.unique _ _ first.square composite left right).trans
    (first.unique _ _ first.square ((C P).id first.apex) ((C P).id_then _) ((C P).id_then _)).symm

/-- The original fibration structure transfers to the left leg of any
    exact pullback cone via the categorical inverse and the old test. -/
def pullback_left_fibration (cone : Pullback a b) (fib : P.Fibration b) : P.Fibration cone.left := by
  let chosen := P.pullback a b fib
  let map := compare cone chosen.1.cone
  let inverse : Inverse (E := C P) map :=
    ⟨compare chosen.1.cone cone, compare_cancel cone _, compare_cancel _ cone⟩
  exact (compare_left cone chosen.1.cone) ▸
    P.composeFib (P.markedFib (P.isoMarked inverse)) chosen.2

end AnyCone

section ProductMap

variable {R X : (C P).Obj} (leftLeg : (C P).Hom R X) (Y : (C P).Obj)

private abbrev pairOver := pair ((product P R Y).left ≫ₘ leftLeg) (product P R Y).right

private def productLift {T : (C P).Obj} (a : (C P).Hom T (product P X Y).apex) (b : (C P).Hom T R) :
    (C P).Hom T (product P R Y).apex :=
  pair b (a ≫ₘ (product P X Y).right)

private theorem productLift_left {T : (C P).Obj} (a : (C P).Hom T (product P X Y).apex) (b : (C P).Hom T R)
    (agree : a ≫ₘ (product P X Y).left = b ≫ₘ leftLeg) :
    productLift Y a b ≫ₘ pairOver leftLeg Y = a := by
  apply pair_ext
  · exact ((C P).assoc _ _ _).trans
      ((congrArg ((C P).thenDo (productLift Y a b)) (pair_left _ _)).trans
        (((C P).assoc _ _ _).symm.trans
          ((congrArg (fun f => f ≫ₘ leftLeg) (pair_left b (a ≫ₘ (product P X Y).right))).trans agree.symm)))
  · exact ((C P).assoc _ _ _).trans
      ((congrArg ((C P).thenDo (productLift Y a b)) (pair_right _ _)).trans
        (pair_right b (a ≫ₘ (product P X Y).right)))

private def productCone : Pullback (product P X Y).left leftLeg where
  apex := (product P R Y).apex
  left := pairOver leftLeg Y
  right := (product P R Y).left
  square := pair_left _ _
  lift a b _ := productLift Y a b
  lift_left := productLift_left leftLeg Y
  lift_right a b _ := pair_left b (a ≫ₘ (product P X Y).right)
  unique a b _ lift toProduct toLeft := by
    apply pair_ext
    · exact toLeft.trans (pair_left _ _).symm
    · have reads : (lift ≫ₘ pairOver leftLeg Y) ≫ₘ (product P X Y).right = a ≫ₘ (product P X Y).right :=
        congrArg (fun f => f ≫ₘ (product P X Y).right) toProduct
      exact ((congrArg ((C P).thenDo lift) (pair_right ((product P R Y).left ≫ₘ leftLeg) (product P R Y).right)).symm.trans
        (((C P).assoc _ _ _).symm.trans reads)).trans (pair_right _ _).symm

def pairOver_fibration (fib : P.Fibration leftLeg) : P.Fibration (pairOver leftLeg Y) :=
  pullback_left_fibration (productCone leftLeg Y) fib

end ProductMap

variable (P) in
abbrev Roof (X Y : (C P).Obj) := Cocycle (D := C P) P.Marked X Y

variable (P) in
def joint {X Y : (C P).Obj} (roof : Roof P X Y) := pair roof.left roof.right

variable (P) in
abbrev identityPath (Y : (C P).Obj) := P.paths ((C P).id Y)

variable (P) in
abbrev identityJoint (Y : (C P).Obj) := pair (identityPath P Y).left (identityPath P Y).right

section Complete

variable {X Y : (C P).Obj}

private abbrev path := identityPath P Y
private abbrev mark := P.leftMarked ((C P).id Y)
private abbrev roofCat := Cocycle.category (D := C P) P.Marked X Y

abbrev stationary : Functor (roofCat (P := P) (X := X) (Y := Y)) (roofCat (P := P) (X := X) (Y := Y)) :=
  SignatureMarkedRoofPathCompletion.complete P.Marked P.hypercovers (path (P := P) (Y := Y)).left
    (path (P := P) (Y := Y)).right (mark (P := P) (Y := Y)) X

abbrev stationaryUnit : Transformation (Nerve.identity (roofCat (P := P) (X := X) (Y := Y)))
    (stationary (P := P)) :=
  SignatureMarkedRoofPathCompletion.unit P.Marked P.hypercovers (path (P := P) (Y := Y)).left
    (path (P := P) (Y := Y)).right (mark (P := P) (Y := Y)) X
    (path (P := P) (Y := Y)).graph (path (P := P) (Y := Y)).graph_left (path (P := P) (Y := Y)).graph_right

variable (roof : Roof P X Y)

private abbrev pulled := SignatureMarkedRoofTargetChange.pullback P.Marked P.hypercovers
  (path (P := P) (Y := Y)).left (mark (P := P) (Y := Y)) roof

private abbrev mid := product P roof.apex Y
private abbrev targetPair := product P Y Y
private abbrev readMid := pair (pulled roof).left ((pulled roof).right ≫ₘ (path (P := P) (Y := Y)).right)
private abbrev readPath := pair ((mid roof).left ≫ₘ roof.right) (mid roof).right

private theorem completed_square :
    readMid roof ≫ₘ readPath roof = (pulled roof).right ≫ₘ identityJoint P Y := by
  apply pair_ext
  · exact ((C P).assoc _ _ _).trans
      ((congrArg ((C P).thenDo (readMid roof)) (pair_left _ _)).trans
        (((C P).assoc _ _ _).symm.trans
          ((congrArg (fun f => f ≫ₘ roof.right) (pair_left _ _)).trans
            ((pulled roof).square.trans (((C P).assoc _ _ _).trans
              (congrArg ((C P).thenDo (pulled roof).right) (pair_left _ _))).symm))))
  · exact ((C P).assoc _ _ _).trans
      ((congrArg ((C P).thenDo (readMid roof)) (pair_right _ _)).trans
        ((pair_right _ _).trans (((C P).assoc _ _ _).trans
          (congrArg ((C P).thenDo (pulled roof).right) (pair_right _ _))).symm))

private theorem lowerAgree {A : (C P).Obj}
    (a : (C P).Hom A (mid roof).apex) (b : (C P).Hom A (path (P := P) (Y := Y)).apex)
    (agree : a ≫ₘ readPath roof = b ≫ₘ identityJoint P Y) :
    (a ≫ₘ (mid roof).left) ≫ₘ roof.right = b ≫ₘ (path (P := P) (Y := Y)).left :=
  ((C P).assoc _ _ _).trans
    ((congrArg ((C P).thenDo a) (pair_left ((mid roof).left ≫ₘ roof.right) (mid roof).right)).symm.trans
      (((C P).assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ₘ (targetPair (P := P) (Y := Y)).left) agree).trans
          (((C P).assoc _ _ _).trans (congrArg ((C P).thenDo b) (pair_left _ _))))))

private theorem upperAgree {A : (C P).Obj}
    (a : (C P).Hom A (mid roof).apex) (b : (C P).Hom A (path (P := P) (Y := Y)).apex)
    (agree : a ≫ₘ readPath roof = b ≫ₘ identityJoint P Y) :
    a ≫ₘ (mid roof).right = b ≫ₘ (path (P := P) (Y := Y)).right :=
  (congrArg ((C P).thenDo a) (pair_right ((mid roof).left ≫ₘ roof.right) (mid roof).right)).symm.trans
    (((C P).assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ₘ (targetPair (P := P) (Y := Y)).right) agree).trans
        (((C P).assoc _ _ _).trans (congrArg ((C P).thenDo b) (pair_right _ _)))))

private def pullLift {A : (C P).Obj}
    (a : (C P).Hom A (mid roof).apex) (b : (C P).Hom A (path (P := P) (Y := Y)).apex)
    (agree : a ≫ₘ readPath roof = b ≫ₘ identityJoint P Y) :=
  (pulled roof).lift (a ≫ₘ (mid roof).left) b (lowerAgree roof a b agree)

private def completedCone : Pullback (readPath roof) (identityJoint P Y) where
  apex := (pulled roof).apex
  left := readMid roof
  right := (pulled roof).right
  square := completed_square roof
  lift := pullLift roof
  lift_left a b agree := by
    apply pair_ext
    · exact ((C P).assoc _ _ _).trans
        ((congrArg ((C P).thenDo (pullLift roof a b agree)) (pair_left _ _)).trans ((pulled roof).lift_left _ _ _))
    · exact ((C P).assoc _ _ _).trans
        ((congrArg ((C P).thenDo (pullLift roof a b agree)) (pair_right _ _)).trans
          (((C P).assoc _ _ _).symm.trans
            ((congrArg (fun f => f ≫ₘ (path (P := P) (Y := Y)).right) ((pulled roof).lift_right _ _ _)).trans
              (upperAgree roof a b agree).symm)))
  lift_right _ _ _ := (pulled roof).lift_right _ _ _
  unique a b agree candidate toMid toPath :=
    (pulled roof).unique _ _ (lowerAgree roof a b agree) candidate
      ((congrArg ((C P).thenDo candidate) (pair_left _ _)).symm.trans
        (((C P).assoc _ _ _).symm.trans (congrArg (fun f => f ≫ₘ (mid roof).left) toMid)))
      toPath

/-- Completing the right leg gives a jointly fibrant original roof
    whenever the old identity path has jointly fibrant endpoints.
    The joint map is a composite of two actual earlier pullbacks. -/
def completedJoint (identityFib : P.Fibration (identityJoint P Y)) :
    P.Fibration (joint P ((stationary (P := P)).obj roof)) := by
  have reads : readMid roof ≫ₘ pairOver roof.left Y = joint P ((stationary (P := P)).obj roof) := by
    refine (pair_pre (readMid roof) _ _).trans ?_
    apply pair_ext
    · exact (pair_left _ _).trans
        (((C P).assoc _ _ _).symm.trans
          ((congrArg (fun f => f ≫ₘ roof.left) (pair_left _ _)).trans (pair_left _ _).symm))
    · exact (pair_right _ _).trans ((pair_right _ _).trans (pair_right _ _).symm)
  exact reads ▸ P.composeFib (pullback_left_fibration (completedCone roof) identityFib)
    (pairOver_fibration roof.left Y (P.markedFib roof.cover))

/-- Objects use the literal old marked roof and the chosen joint
    fibration. Every original strict refinement is retained. -/
structure Reedy (P : Prefix B) (X Y : P.models.Obj) where
  roof : Roof P X Y
  fib : P.Fibration (joint P roof)

def reedyCategory (P : Prefix B) (X Y : P.models.Obj) : PrincipalMatching.SortCategory where
  Obj := Reedy P X Y
  Hom first next := (roofCat (P := P) (X := X) (Y := Y)).Hom first.roof next.roof
  id X := roofCat.id X.roof
  thenDo f g := roofCat.thenDo f g
  id_then f := roofCat.id_then f
  then_id f := roofCat.then_id f
  assoc f g h := roofCat.assoc f g h

def forgetReedy : Functor (reedyCategory P X Y) (roofCat (P := P) (X := X) (Y := Y)) where
  obj X := X.roof
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable (identityFib : P.Fibration (identityJoint P Y))

/-- The actual stationary completion is a strict functor into the
    full jointly fibrant subcategory. -/
def replace : Functor (roofCat (P := P) (X := X) (Y := Y)) (reedyCategory P X Y) where
  obj roof := ⟨(stationary (P := P)).obj roof, completedJoint roof identityFib⟩
  map f := (stationary (P := P)).map f
  map_id roof := (stationary (P := P)).map_id roof
  map_comp f g := (stationary (P := P)).map_comp f g

def originalUnit :
    Transformation (Nerve.identity (roofCat (P := P) (X := X) (Y := Y)))
      ((replace (P := P) identityFib).comp forgetReedy) :=
  stationaryUnit

def reedyUnit :
    Transformation (Nerve.identity (reedyCategory P X Y))
      (forgetReedy.comp (replace (P := P) identityFib)) where
  component X := (stationaryUnit (P := P)).component X.roof
  natural f := (stationaryUnit (P := P)).natural f

/-- A contraction in the original roof category transfers in every
    simplex degree to the actual jointly fibrant roof category. -/
def reedyContraction (prior : Contraction (roofCat (P := P) (X := X) (Y := Y))) :
    Contraction (reedyCategory P X Y) :=
  prior.retractAlong forgetReedy (replace (P := P) identityFib)
    (.reverse (.step (Nerve.transformationHomotopy (reedyUnit (P := P) identityFib))))

/-- The same comparison transfers full nerve contractions back to
    the literal original roof category. -/
def originalContraction (reedy : Contraction (reedyCategory P X Y)) :
    Contraction (roofCat (P := P) (X := X) (Y := Y)) :=
  reedy.retractAlong (replace (P := P) identityFib) forgetReedy
    (.reverse (.step (Nerve.transformationHomotopy (originalUnit (P := P) identityFib))))

end Complete

end
end NatCubical.Glue.Sections.SignatureNativeJointRoofReplacement
