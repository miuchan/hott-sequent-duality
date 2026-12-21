import CubicalSignatureNativePrefixCodeLinePairPullback

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePairMarkedPullback

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Paths)
open PrincipalMatching (SortCategory)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Model Arrow category pairArity pairEndpoints)
open SignatureNativePrefixCodeLinePullbacks (EndpointCone pairPrefix)
open SignatureNativePrefixCodeLinePairPullback (Operations pullback leftUniform)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativePrefixUniverseModels (matchingMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Pullback)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

section ChangeOfCone

variable {Base : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category Base)} {P : Paths carrier}
  {X Y Z : C.Obj} {a : C.Hom X Z} {b : C.Hom Y Z}
  (shape : Shape P) (old next : Pullback (D := C) a b)

private abbrev forward := next.lift old.left old.right old.square
private abbrev backward := old.lift next.left next.right next.square

private theorem backward_forward :
    C.thenDo (backward old next) (forward old next) = C.id next.apex := by
  have first : C.thenDo (C.thenDo (backward old next) (forward old next)) next.left = next.left :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo (backward old next)) (next.lift_left old.left old.right old.square)).trans
      (old.lift_left next.left next.right next.square))
  have second : C.thenDo (C.thenDo (backward old next) (forward old next)) next.right = next.right :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo (backward old next)) (next.lift_right old.left old.right old.square)).trans
      (old.lift_right next.left next.right next.square))
  exact (next.unique next.left next.right next.square _ first second).trans
    (next.unique next.left next.right next.square (C.id next.apex) (C.id_then _) (C.id_then _)).symm

private theorem forward_left :
    (shape.change (forward old next)).thenMap (shape.change next.left) = shape.change old.left :=
  (shape.change_comp _ _).symm.trans (congrArg (fun move => shape.change move) (next.lift_left old.left old.right old.square))

private theorem forward_right :
    (shape.change (forward old next)).thenMap (shape.change next.right) = shape.change old.right :=
  (shape.change_comp _ _).symm.trans (congrArg (fun move => shape.change move) (next.lift_right old.left old.right old.square))

private theorem changed_inverse :
    (shape.change (backward old next)).thenMap (shape.change (forward old next)) = Map.identityMap (shape.space next.apex) :=
  (shape.change_comp _ _).symm.trans
    ((congrArg (fun move => shape.change move) (backward_forward old next)).trans (shape.change_id next.apex))

/-- Presheaf pullback support is independent of the old prefix's chosen
    apex, using the maps determined by the two strict universal properties. -/
def transferSupport (supported : AtPullback shape old) : AtPullback shape next where
  square := (shape.change_comp _ _).symm.trans
    ((congrArg (fun move => shape.change move) next.square).trans (shape.change_comp _ _))
  unpack := supported.unpack.thenMap (shape.change (forward old next))
  unpack_left := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (supported.unpack.apply point)) (forward_left shape old next)).trans
      (congrArg (fun map => map.apply point) supported.unpack_left)
  unpack_right := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (supported.unpack.apply point)) (forward_right shape old next)).trans
      (congrArg (fun map => map.apply point) supported.unpack_right)
  unpack_pair point := by
    let original := (shape.change (backward old next)).apply point
    have first : (shape.change next.left).apply point = (shape.change old.left).apply original :=
      (congrArg (fun map => map.apply point) (forward_left shape next old)).symm
    have second : (shape.change next.right).apply point = (shape.change old.right).apply original :=
      (congrArg (fun map => map.apply point) (forward_right shape next old)).symm
    exact (congrArg (fun pair => (shape.change (forward old next)).apply (supported.unpack.apply pair))
      (Subtype.ext (Prod.ext first second))).trans
      ((congrArg (shape.change (forward old next)).apply (supported.unpack_pair original)).trans
        (congrArg (fun map => map.apply point) (changed_inverse shape old next)))

end ChangeOfCone

/-- Ordinary matching support already supplies support for the actual
    marked choice, even when the two selected cones differ. -/
def markedSupport {B : Context.{u}} (prior : Prefix B) (S : Shape prior.paths)
    (supported : prior.Supported S) {X Y Z : prior.models.Obj}
    (a : prior.models.Hom X Z) (b : prior.models.Hom Y Z) (mark : prior.Marked b) :
    AtPullback S (prior.markedPullback a b mark).val.cone :=
  transferSupport S _ _ (supported a b (prior.markedFib mark))

variable {B : Context.{u}} (prior : Prefix B) (S : Shape prior.paths)
  {X Y Z : Model (pairEndpoints S)} (a : Arrow X Z) (b : Arrow Y Z)
  (mark : (pairPrefix prior S).Marked b.native.old)

/-- Retain the selected marked pullback, including both chosen
    lifts at the two earlier universe declarations. -/
abbrev pairMarkedCone := ((pairPrefix prior S).markedPullback a.native.old b.native.old mark).val.cone

theorem pairMarkedCone_left :
    (pairPrefix prior S).Marked (pairMarkedCone prior S a b mark).left :=
  ((pairPrefix prior S).markedPullback a.native.old b.native.old mark).property

abbrev previousMarkedCone := (prior.markedPullback a.native.old.old.old b.native.old.old.old mark.1.1).val.cone

variable (arity : AtPullback S (previousMarkedCone prior S a b mark))

/-- The common arity is read on exactly the marked cone, not the privately
    chosen Kan pullback for the same pair of old morphisms. -/
abbrev pairMarkedArityCone : AtPullback (pairArity S) (pairMarkedCone prior S a b mark) :=
  arity

/-- Each signed endpoint is the actual earlier marked universe pullback. -/
def pairMarkedEndpointCone (side : Bool) : EndpointCone a b (pairMarkedCone prior S a b mark) side := by
  cases side
  · exact SignatureNativePrefixUniversePullbacks.presheafTotal a.native.old.old b.native.old.old
      (previousMarkedCone prior S a b mark) (Classical.choice mark.1.2).kan arity
  · let firstPrefix := prior.adjoinUniverse S
    let firstCone := (firstPrefix.markedPullback a.native.old.old b.native.old.old mark.1).val.cone
    exact SignatureNativePrefixUniversePullbacks.presheafTotal a.native.old b.native.old
      firstCone (Classical.choice mark.2).kan arity

variable (uniform : UniformFillers (over := matchingMap b.native) Cofibrations.original)

abbrev pairMarkedOperations :=
  Operations a b (pairMarkedCone prior S a b mark) uniform.kan
    (pairMarkedArityCone prior S a b mark arity) (pairMarkedEndpointCone prior S a b mark arity)

variable (ops : pairMarkedOperations prior S a b mark arity uniform)

/-- The repaired constrained pullback lies over the actual marked pair cone. -/
def pairMarkedPullback : Pullback (D := category (pairEndpoints S)) a b :=
  pullback a b (pairMarkedCone prior S a b mark) uniform.kan
    (pairMarkedArityCone prior S a b mark arity) (pairMarkedEndpointCone prior S a b mark arity) ops

/-- The new left leg retains the old mark and the actual relative lifts. -/
theorem pairMarkedPullback_left :
    (pairPrefix prior S).Marked (pairMarkedPullback prior S a b mark arity uniform ops).left.native.old ∧
    Nonempty (UniformFillers
      (over := matchingMap (pairMarkedPullback prior S a b mark arity uniform ops).left.native) Cofibrations.original) :=
  ⟨pairMarkedCone_left prior S a b mark, ⟨leftUniform a b (pairMarkedCone prior S a b mark) uniform.kan
    (pairMarkedArityCone prior S a b mark arity) (pairMarkedEndpointCone prior S a b mark arity) ops uniform⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePairMarkedPullback
