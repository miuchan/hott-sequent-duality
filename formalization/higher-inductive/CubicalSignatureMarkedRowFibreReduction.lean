import CubicalSignatureMarkedRowCartesianLifts
import CubicalSignatureRelativeQuillenRealization
import SyntacticCwFCartesianCommaRealization

namespace NatCubical.Glue.Sections.SignatureMarkedRowFibreReduction

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse Transformation)
open GuardedCarrierReflection RoofNerves
open SignatureMarkedRowCartesianLifts (Lift baseArrow baseArrow_id baseArrow_comp)
open SignatureSimplicialRealization (Simplicial Realization)
open SyntacticCwF.CartesianCommaRealization (CartesianCommaLift)

universe u v w

variable {C B : SortCategory.{u,u}} (p : Functor C B) (b : B.Obj)

abbrev Object := { X : C.Obj // p.obj X = b }

abbrev Hom (X Y : Object p b) :=
  { f : C.Hom X.val Y.val // baseArrow p X.property Y.property f = B.id b }

/-- The strict fibre retains the complete object and original arrows
    with identity base arrow. -/
def fibre : SortCategory.{u,u} where
  Obj := Object p b
  Hom := Hom p b
  id X := ⟨C.id X.val, baseArrow_id p X.property⟩
  thenDo {X Y Z} f g := ⟨C.thenDo f.val g.val,
    (baseArrow_comp p X.property Y.property Z.property f.val g.val).trans
      (by rw [f.property, g.property, B.id_then])⟩
  id_then f := Subtype.ext (C.id_then f.val)
  then_id f := Subtype.ext (C.then_id f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)

private abbrev route {a : B.Obj} (read : a = b) : B.Hom b a :=
  read.symm ▸ B.id b

private theorem route_square {a c : B.Obj} (leftRead : a = b) (rightRead : c = b) (f : B.Hom a c) :
    B.thenDo (route b leftRead) f = route b rightRead ↔
      MarkedComma.castArrow leftRead rightRead f = B.id b := by
  cases leftRead
  cases rightRead
  exact ⟨fun law => (B.id_then f).symm.trans law, fun law => (B.id_then f).trans law⟩

private theorem cast_read {X Y : C.Obj} {a c : B.Obj}
    (leftRead : p.obj X = a) (rightRead : p.obj Y = c) (f : C.Hom X Y) :
    MarkedComma.castArrow leftRead rightRead (p.map f) = baseArrow p leftRead rightRead f := by
  cases leftRead
  cases rightRead
  rfl

private abbrev comma := MarkedComma.category p b

/-- Include the literal vertical arrows as arrows between identity
    routes in the original under-comma. -/
def intoComma : Functor (fibre p b) (comma p b) where
  obj X := ⟨X.val, route b X.property⟩
  map {X Y} f := ⟨f.val, (route_square b X.property Y.property (p.map f.val)).mpr ((cast_read p X.property Y.property f.val).trans f.property)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def readMove {X Y : (fibre p b).Obj}
    (f : (comma p b).Hom ((intoComma p b).obj X) ((intoComma p b).obj Y)) :
    (fibre p b).Hom X Y :=
  ⟨f.val, (cast_read p X.property Y.property f.val).symm.trans
    ((route_square b X.property Y.property (p.map f.val)).mp f.property)⟩

theorem fromTo {X Y : (fibre p b).Obj} (f : (fibre p b).Hom X Y) :
    readMove p b ((intoComma p b).map f) = f := rfl

theorem toFrom {X Y : (fibre p b).Obj}
    (f : (comma p b).Hom ((intoComma p b).obj X) ((intoComma p b).obj Y)) :
    (intoComma p b).map (readMove p b f) = f := rfl

private theorem route_arrives {a c : B.Obj} (read : a = b) (f : B.Hom a c) :
    B.thenDo (route b read) f = (read ▸ f : B.Hom b c) := by
  cases read
  exact B.id_then f

private theorem local_read {a c : B.Obj} (read : a = b) {f : B.Hom a c} {g : B.Hom b c}
    (fits : B.thenDo (route b read) f = g) :
    (read ▸ f : B.Hom b c) = B.thenDo (B.id b) g := by
  cases read
  exact (B.id_then f).symm.trans (fits.trans (B.id_then g).symm)

variable (chosen : ∀ (X : (comma p b).Obj), Lift p X.model rfl X.route)

/-- Cartesian lifts at the actual under-comma routes give a right
    adjoint up to the strict unit and counit readback on the fibre. -/
def commaLift : CartesianCommaLift (intoComma p b) where
  object X := ⟨(chosen X).source, (chosen X).read⟩
  counit X := ⟨(chosen X).project,
    (route_arrives b (chosen X).read (p.map (chosen X).project)).trans (chosen X).projects⟩
  lift {Y X} f :=
    let fit := local_read b Y.property f.property
    ⟨(chosen X).factor Y.property (B.id b) f.val fit, (chosen X).factor_base _ _ _ fit⟩
  lift_factors {Y X} f := Subtype.ext ((chosen X).factor_project Y.property (B.id b) f.val
    (local_read b Y.property f.property))
  lift_unique {Y X} f other agrees := Subtype.ext
    ((chosen X).factor_unique Y.property (B.id b) f.val (local_read b Y.property f.property) other.val
      other.property (congrArg Subtype.val agrees))

private def fibreCompare :
    Transformation (((intoComma p b).comp (commaLift p b chosen).reindex)) (Nerve.identity (fibre p b)) where
  component X := readMove p b ((commaLift p b chosen).counit ((intoComma p b).obj X))
  natural {X Y} f := by
    apply Subtype.ext
    have law := (commaLift p b chosen).compare.natural ((intoComma p b).map f)
    exact congrArg (fun move : (comma p b).Hom
      ((intoComma p b).obj ((commaLift p b chosen).reindex.obj ((intoComma p b).obj X)))
      ((intoComma p b).obj Y) => move.val) law

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

/-- For a projection admitting the chosen Cartesian lifts, the strict
    fibre and the whole under-comma have equivalent realized nerves. -/
def realizedIntoComma : Inverse (eval.nerveFunctor.map (intoComma p b)) := by
  let E := eval.nerveFunctor
  let left := intoComma p b
  let right := (commaLift p b chosen).reindex
  exact ⟨E.map right, (E.map_comp left right).symm.trans
    ((eval.nerveZigzag (.step (Nerve.transformationHomotopy (fibreCompare p b chosen)))).trans (E.map_id _)),
    (E.map_comp right left).symm.trans
      ((eval.nerveZigzag (.step (Nerve.transformationHomotopy ((commaLift p b chosen).compare)))).trans
        (E.map_id _))⟩

section Compare

variable {D : SortCategory.{u,u}} (q : Functor D B) (K : Functor C D)

def onStrictFibre (b : B.Obj) : Functor (fibre (K.comp q) b) (fibre q b) where
  obj X := ⟨K.obj X.val, X.property⟩
  map f := ⟨K.map f.val, f.property⟩
  map_id X := Subtype.ext (K.map_id X.val)
  map_comp f g := Subtype.ext (K.map_comp f.val g.val)

theorem square (b : B.Obj) :
    (intoComma (K.comp q) b).comp (MarkedComma.restrictAlong K q b) =
      (onStrictFibre q K b).comp (intoComma q b) := rfl

private def identityComparison : Transformation (K.comp q) (K.comp q) where
  component X := B.id (q.obj (K.obj X))
  natural _ := (B.then_id _).trans (B.id_then _).symm

private theorem move_heq {X Y X' Y' : (comma q b).Obj} (source : X = X') (target : Y = Y')
    {f : (comma q b).Hom X Y} {g : (comma q b).Hom X' Y'}
    (same : HEq f.val g.val) : HEq f g := by
  cases source
  cases target
  exact heq_of_eq (Subtype.ext (eq_of_heq same))

theorem replace_reads (b : B.Obj) :
    MarkedComma.replace (K.comp q) b K (identityComparison q K) =
      MarkedComma.restrictAlong K q b := by
  have objects (X : (comma (K.comp q) b).Obj) :
      (MarkedComma.replace (K.comp q) b K (identityComparison q K)).obj X =
        (MarkedComma.restrictAlong K q b).obj X :=
    congrArg (MarkedComma.Object.mk (K.obj X.model)) (B.then_id X.route)
  exact Functor.ext_pointwise objects (fun {_ _} _ => move_heq (b := b) q (objects _) (objects _) HEq.rfl)

/-- For functors strictly over the same earlier base with Cartesian
    lifts, comparison of the realized strict fibres suffices for
    comparison of the whole categories. Choices need not be split
    or preserved, because the two original inclusions commute strictly. -/
def realizedComparison
    (source : ∀ b (X : (comma (K.comp q) b).Obj), Lift (K.comp q) X.model rfl X.route)
    (target : ∀ b (X : (comma q b).Obj), Lift q X.model rfl X.route)
    (atFibre : ∀ b, Inverse (eval.nerveFunctor.map (onStrictFibre q K b))) :
    Inverse (eval.nerveFunctor.map K) := by
  apply SignatureRelativeQuillenRealization.realizedInverse (K.comp q) q K (identityComparison q K) eval
  intro b
  rw [replace_reads]
  let E := eval.nerveFunctor
  have commutes := (E.map_comp (intoComma (K.comp q) b) (MarkedComma.restrictAlong K q b)).symm.trans
    ((congrArg E.map (square q K b)).trans (E.map_comp (onStrictFibre q K b) (intoComma q b)))
  exact InvertibleSquare.bottom commutes.symm
    (realizedIntoComma (K.comp q) b (source b) eval) (realizedIntoComma q b (target b) eval) (atFibre b)

end Compare
end NatCubical.Glue.Sections.SignatureMarkedRowFibreReduction
