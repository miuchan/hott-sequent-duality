import CubicalSignatureNativePrefixCodeLineModels
import CubicalSignatureNativePrefixUniversePullbacks
import CubicalSignatureNativeMixedPrefixes

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Pullback)
open CubicalMaps (Iso)

universe u x y v

noncomputable section

local notation "UniverseModel" => SignatureNativePrefixUniverseModels.Model
local notation "UniverseArrow" => SignatureNativePrefixUniverseModels.Arrow

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} {X Y Z : Model ends}
  (a : Arrow X Z) (b : Arrow Y Z) (cone : Pullback (D := C) a.native.old b.native.old)
  (chosen : Kan Cofibrations.original (SignatureNativePrefixUniverseModels.matchingMap b.native)) (side : Bool)

abbrev whole := SignatureNativePrefixUniversePullbacks.model a.native b.native cone chosen

/-- The chosen whole-line pullback restricted at the actual signed map. -/
def restricted : UniverseModel S :=
  ⟨cone.apex, (whole a b cone chosen).family.reindex ((signed S side).map cone.apex)⟩

private abbrev includeRestricted :=
  (whole a b cone chosen).family.family.reindexFamilyMap ((signed S side).map cone.apex)

private def restrictLeg {T : Model ends} (f : UniverseArrow (whole a b cone chosen) T.native) :
    UniverseArrow (restricted a b cone chosen side) ((ends side).asModel T.old) where
  old := f.old
  value :=
    let read := includeRestricted a b cone chosen side
    let base := (restricted a b cone chosen side).projection.thenMap (S.change f.old)
    let member := read.value.thenMap f.value.value
    let fits := fun {d} (point : (restricted a b cone chosen side).total.At d) =>
      (f.value.over (read.value.apply point)).trans
        ((congrArg ((cylinder S).change f.old).apply (read.over point)).trans
          (congrArg (fun map => map.apply point.1) ((signed S side).natural f.old)))
    ⟨liftMap (T.includeEnd_lift side) base member fits,
      fun point => (T.includeEnd_lift side).lift_parameter (base.apply point) (member.apply point) (fits point)⟩

private theorem restrictLeg_reads {T : Model ends} (f : UniverseArrow (whole a b cone chosen) T.native) :
    (restrictLeg a b cone chosen side f).value.value.thenMap (T.includeEnd side).value =
      (includeRestricted a b cone chosen side).value.thenMap f.value.value :=
  Map.equal_of_apply_eq fun _ => (T.includeEnd_lift side).lift_value _ _ _

def left : UniverseArrow (restricted a b cone chosen side) ((ends side).asModel X.old) :=
  restrictLeg a b cone chosen side (SignatureNativePrefixUniversePullbacks.left a.native b.native cone chosen)

def right : UniverseArrow (restricted a b cone chosen side) ((ends side).asModel Y.old) :=
  restrictLeg a b cone chosen side (SignatureNativePrefixUniversePullbacks.right a.native b.native cone chosen)

theorem left_reads :
    (left a b cone chosen side).value.value.thenMap (X.includeEnd side).value =
      (includeRestricted a b cone chosen side).value.thenMap (SignatureNativePrefixUniversePullbacks.left a.native b.native cone chosen).value.value :=
  restrictLeg_reads a b cone chosen side _

theorem right_reads :
    (right a b cone chosen side).value.value.thenMap (Y.includeEnd side).value =
      (includeRestricted a b cone chosen side).value.thenMap (SignatureNativePrefixUniversePullbacks.right a.native b.native cone chosen).value.value :=
  restrictLeg_reads a b cone chosen side _

abbrev endArrow {V W : Model ends} (f : Arrow V W) : UniverseArrow ((ends side).asModel V.old) ((ends side).asModel W.old) :=
  (ends side).asFunctor.map f.native.old

theorem square :
    (left a b cone chosen side).thenMap (endArrow side a) =
      (right a b cone chosen side).thenMap (endArrow side b) := by
  apply SignatureNativePrefixUniverseModels.Arrow.ext cone.square
  apply Map.equal_of_apply_eq
  intro d point
  apply (Z.includeEnd_lift side).ext
  · exact (((left a b cone chosen side).thenMap (endArrow side a)).value.over point).trans
      ((congrArg (fun (move : C.Hom cone.apex Z.old) => (S.change move).apply point.1) cone.square).trans
        (((right a b cone chosen side).thenMap (endArrow side b)).value.over point).symm)
  · have endA := (congrArg (fun map => map.apply ((left a b cone chosen side).value.value.apply point)) (a.atEnd side)).symm
    have endB := congrArg (fun map => map.apply ((right a b cone chosen side).value.value.apply point)) (b.atEnd side)
    have firstRead := congrArg (fun (map : Map (restricted a b cone chosen side).total X.native.total) =>
      map.apply point) (left_reads a b cone chosen side)
    have nextRead := congrArg (fun (map : Map (restricted a b cone chosen side).total Y.native.total) =>
      map.apply point) (right_reads a b cone chosen side)
    have wholeSquare := congrArg (fun move : UniverseArrow (whole a b cone chosen) Z.native =>
      move.value.value.apply ((includeRestricted a b cone chosen side).value.apply point))
        (SignatureNativePrefixUniversePullbacks.square a.native b.native cone chosen)
    exact endA.trans ((congrArg a.native.value.value.apply firstRead).trans
      (wholeSquare.trans ((congrArg b.native.value.value.apply nextRead.symm).trans endB)))

theorem ext_at {d : Nat} {first next : (restricted a b cone chosen side).total.At d}
    (index : first.1 = next.1)
    (atLeft : (left a b cone chosen side).value.value.apply first =
      (left a b cone chosen side).value.value.apply next)
    (atRight : (right a b cone chosen side).value.value.apply first =
      (right a b cone chosen side).value.value.apply next) : first = next := by
  apply ((whole a b cone chosen).family.family.reindexLift ((signed S side).map cone.apex)).ext index
  apply SignatureNativePrefixUniversePullbacks.ext_at a.native b.native cone chosen
  · exact congrArg ((signed S side).map cone.apex).apply index
  · exact (congrArg (fun map => map.apply first) (left_reads a b cone chosen side)).symm.trans
      ((congrArg (X.includeEnd side).value.apply atLeft).trans
        (congrArg (fun map => map.apply next) (left_reads a b cone chosen side)))
  · exact (congrArg (fun map => map.apply first) (right_reads a b cone chosen side)).symm.trans
      ((congrArg (Y.includeEnd side).value.apply atRight).trans
        (congrArg (fun map => map.apply next) (right_reads a b cone chosen side)))

section Probes

variable {Q : Presheaf.{v}}

abbrev Inputs (Q : Presheaf.{v}) :=
  SignatureNativePrefixUniversePullbacks.Components (endArrow side a) (endArrow side b) cone Q

private theorem included_over {V : Model ends} (f : C.Hom cone.apex V.old)
    (index : Map Q (S.space cone.apex)) (value : Map Q ((ends side).family V.old).family.total)
    (over : value.thenMap ((ends side).family V.old).family.projection = index.thenMap (S.change f)) :
    (value.thenMap (V.includeEnd side).value).thenMap V.native.projection =
      (index.thenMap ((signed S side).map cone.apex)).thenMap ((cylinder S).change f) :=
  Map.equal_of_apply_eq fun point => ((V.includeEnd side).over (value.apply point)).trans
    ((congrArg ((signed S side).map V.old).apply (congrArg (fun move => move.apply point) over)).trans
      (congrArg (fun move => move.apply (index.apply point)) ((signed S side).natural f)).symm)

private def toWholeInputs (inputs : Inputs a b cone side Q) :
    SignatureNativePrefixUniversePullbacks.Components a.native b.native cone Q where
  index := inputs.index.thenMap ((signed S side).map cone.apex)
  first := inputs.first.thenMap (X.includeEnd side).value
  next := inputs.next.thenMap (Y.includeEnd side).value
  first_over := included_over a b cone side cone.left inputs.index inputs.first inputs.first_over
  next_over := included_over a b cone side cone.right inputs.index inputs.next inputs.next_over
  agrees := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (inputs.first.apply point)) (a.atEnd side)).trans
      ((congrArg (Z.includeEnd side).value.apply (congrArg (fun map => map.apply point) inputs.agrees)).trans
        (congrArg (fun map => map.apply (inputs.next.apply point)) (b.atEnd side)).symm)

variable (inputs : Inputs a b cone side Q)

private abbrev assembledWhole :=
  SignatureNativePrefixUniversePullbacks.assemble a.native b.native cone chosen (toWholeInputs a b cone side inputs)

private theorem assembledWhole_over {d : Nat} (point : Q.At d) :
    (whole a b cone chosen).projection.apply ((assembledWhole a b cone chosen side inputs).apply point) =
      ((signed S side).map cone.apex).apply (inputs.index.apply point) :=
  congrArg (fun move => move.apply point)
    (SignatureNativePrefixUniversePullbacks.assemble_index a.native b.native cone chosen (toWholeInputs a b cone side inputs))

/-- A probe into the restricted pullback is assembled from its original
    arity and the two agreeing, strictly prescribed endpoint values. -/
def assemble : Map Q (restricted a b cone chosen side).total :=
  liftMap ((whole a b cone chosen).family.family.reindexLift ((signed S side).map cone.apex))
    inputs.index (assembledWhole a b cone chosen side inputs) (assembledWhole_over a b cone chosen side inputs)

theorem assemble_index : (assemble a b cone chosen side inputs).thenMap (restricted a b cone chosen side).projection =
    inputs.index :=
  Map.equal_of_apply_eq fun point => ((whole a b cone chosen).family.family.reindexLift
    ((signed S side).map cone.apex)).lift_parameter _ _ (assembledWhole_over a b cone chosen side inputs point)

theorem assemble_whole : (assemble a b cone chosen side inputs).thenMap (includeRestricted a b cone chosen side).value =
    assembledWhole a b cone chosen side inputs :=
  Map.equal_of_apply_eq fun point => ((whole a b cone chosen).family.family.reindexLift
    ((signed S side).map cone.apex)).lift_value _ _ (assembledWhole_over a b cone chosen side inputs point)

private theorem assemble_leg {T : Model ends} (f : UniverseArrow (whole a b cone chosen) T.native)
    (expected : Map Q ((ends side).family T.old).family.total)
    (expectedOver : expected.thenMap ((ends side).family T.old).family.projection =
      inputs.index.thenMap (S.change f.old))
    (observed : (assembledWhole a b cone chosen side inputs).thenMap f.value.value =
      expected.thenMap (T.includeEnd side).value) :
    (assemble a b cone chosen side inputs).thenMap (restrictLeg a b cone chosen side f).value.value = expected := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (T.includeEnd_lift side).ext
  · have atIndex := congrArg (fun (move : Map Q (S.space cone.apex)) => move.apply point)
      (assemble_index a b cone chosen side inputs)
    have atExpected := congrArg (fun (move : Map Q (S.space T.old)) => move.apply point) expectedOver
    exact ((restrictLeg a b cone chosen side f).value.over ((assemble a b cone chosen side inputs).apply point)).trans
      ((congrArg (S.change f.old).apply atIndex).trans atExpected.symm)
  · have restrictedRead := congrArg (fun move => move.apply ((assemble a b cone chosen side inputs).apply point))
      (restrictLeg_reads a b cone chosen side f)
    have wholeRead := congrArg (fun move => move.apply point) (assemble_whole a b cone chosen side inputs)
    exact restrictedRead.trans ((congrArg f.value.value.apply wholeRead).trans
      (congrArg (fun move => move.apply point) observed))

theorem assemble_left : (assemble a b cone chosen side inputs).thenMap (left a b cone chosen side).value.value =
    inputs.first :=
  assemble_leg a b cone chosen side inputs _ inputs.first inputs.first_over
    (SignatureNativePrefixUniversePullbacks.assemble_left a.native b.native cone chosen (toWholeInputs a b cone side inputs))

theorem assemble_right : (assemble a b cone chosen side inputs).thenMap (right a b cone chosen side).value.value =
    inputs.next :=
  assemble_leg a b cone chosen side inputs _ inputs.next inputs.next_over
    (SignatureNativePrefixUniversePullbacks.assemble_right a.native b.native cone chosen (toWholeInputs a b cone side inputs))

end Probes

section CompareChosenEndpoint

abbrev EndpointCone :=
  TotalPullback ((ends side).change a.native.old).value ((ends side).change b.native.old).value
    ((ends side).change cone.left).value ((ends side).change cone.right).value

variable (arityCone : AtPullback S cone) (endpointCone : EndpointCone a b cone side)

private abbrev selected := (ends side).asModel cone.apex

private def endpointInputs : Inputs a b cone side (selected a b cone side).total where
  index := (selected a b cone side).projection
  first := ((ends side).change cone.left).value
  next := ((ends side).change cone.right).value
  first_over := Map.equal_of_apply_eq fun point => ((ends side).change cone.left).over point
  next_over := Map.equal_of_apply_eq fun point => ((ends side).change cone.right).over point
  agrees := endpointCone.square

private theorem leg_agreement :
    (left a b cone chosen side).value.value.thenMap ((ends side).change a.native.old).value =
      (right a b cone chosen side).value.value.thenMap ((ends side).change b.native.old).value :=
  congrArg (fun (move : UniverseArrow (restricted a b cone chosen side) ((ends side).asModel Z.old)) =>
    move.value.value) (square a b cone chosen side)

private def toSelected : Map (restricted a b cone chosen side).total (selected a b cone side).total :=
  endpointCone.lift (left a b cone chosen side).value.value (right a b cone chosen side).value.value
    (leg_agreement a b cone chosen side)

private theorem toSelected_left :
    (toSelected a b cone chosen side endpointCone).thenMap ((ends side).change cone.left).value =
    (left a b cone chosen side).value.value :=
  endpointCone.lift_left _ _ (leg_agreement a b cone chosen side)

private theorem toSelected_right :
    (toSelected a b cone chosen side endpointCone).thenMap ((ends side).change cone.right).value =
    (right a b cone chosen side).value.value :=
  endpointCone.lift_right _ _ (leg_agreement a b cone chosen side)

include arityCone in
private theorem toSelected_index {d : Nat} (point : (restricted a b cone chosen side).total.At d) :
    ((toSelected a b cone chosen side endpointCone).apply point).1 = point.1 := by
  apply arityCone.ext_at
  · have leftRead := congrArg (fun (move : Map (restricted a b cone chosen side).total
        ((ends side).family X.old).family.total) => move.apply point) (toSelected_left a b cone chosen side endpointCone)
    exact (((ends side).change cone.left).over ((toSelected a b cone chosen side endpointCone).apply point)).symm.trans
      ((congrArg ((ends side).family X.old).family.projection.apply leftRead).trans
        ((left a b cone chosen side).value.over point))
  · have rightRead := congrArg (fun (move : Map (restricted a b cone chosen side).total
        ((ends side).family Y.old).family.total) => move.apply point) (toSelected_right a b cone chosen side endpointCone)
    exact (((ends side).change cone.right).over ((toSelected a b cone chosen side endpointCone).apply point)).symm.trans
      ((congrArg ((ends side).family Y.old).family.projection.apply rightRead).trans
        ((right a b cone chosen side).value.over point))

private abbrev toRestricted :=
  assemble a b cone chosen side (endpointInputs a b cone side endpointCone)

/-- Restricting the actual whole matching pullback gives the selected
    endpoint pullback over the same arity, preserving both endpoint legs. -/
def endpointIso : Iso (restricted a b cone chosen side).total (selected a b cone side).total where
  forward := toSelected a b cone chosen side endpointCone
  backward := toRestricted a b cone chosen side endpointCone
  backward_forward point := by
    let value := (toSelected a b cone chosen side endpointCone).apply point
    apply ext_at a b cone chosen side
    · exact (congrArg (fun (move : Map (selected a b cone side).total (S.space cone.apex)) =>
        move.apply value)
        (assemble_index a b cone chosen side (endpointInputs a b cone side endpointCone))).trans
          (toSelected_index a b cone chosen side arityCone endpointCone point)
    · exact (congrArg (fun (move : Map (selected a b cone side).total ((ends side).family X.old).family.total) =>
        move.apply value)
        (assemble_left a b cone chosen side (endpointInputs a b cone side endpointCone))).trans
          (congrArg (fun move => move.apply point) (toSelected_left a b cone chosen side endpointCone))
    · exact (congrArg (fun (move : Map (selected a b cone side).total ((ends side).family Y.old).family.total) =>
        move.apply value)
        (assemble_right a b cone chosen side (endpointInputs a b cone side endpointCone))).trans
          (congrArg (fun move => move.apply point) (toSelected_right a b cone chosen side endpointCone))
  forward_backward point := by
    let value := (toRestricted a b cone chosen side endpointCone).apply point
    apply endpointCone.ext_at
    · exact (congrArg (fun (move : Map (restricted a b cone chosen side).total ((ends side).family X.old).family.total) =>
        move.apply value) (toSelected_left a b cone chosen side endpointCone)).trans
          (congrArg (fun move => move.apply point)
            (assemble_left a b cone chosen side (endpointInputs a b cone side endpointCone)))
    · exact (congrArg (fun (move : Map (restricted a b cone chosen side).total ((ends side).family Y.old).family.total) =>
        move.apply value) (toSelected_right a b cone chosen side endpointCone)).trans
          (congrArg (fun move => move.apply point)
            (assemble_right a b cone chosen side (endpointInputs a b cone side endpointCone)))

theorem endpointIso_index :
    (endpointIso a b cone chosen side arityCone endpointCone).forward.thenMap (selected a b cone side).projection =
      (restricted a b cone chosen side).projection :=
  Map.equal_of_apply_eq (toSelected_index a b cone chosen side arityCone endpointCone)

theorem endpointIso_left :
    (endpointIso a b cone chosen side arityCone endpointCone).forward.thenMap ((ends side).change cone.left).value =
      (left a b cone chosen side).value.value :=
  toSelected_left a b cone chosen side endpointCone

theorem endpointIso_right :
    (endpointIso a b cone chosen side arityCone endpointCone).forward.thenMap ((ends side).change cone.right).value =
      (right a b cone chosen side).value.value :=
  toSelected_right a b cone chosen side endpointCone

end CompareChosenEndpoint

section EarlierUniverses

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixCodeLineModels (pairArity pairEndpoints secondArity)

variable (prior : Prefix B) (S : Shape prior.paths)

abbrev pairPrefix := (prior.adjoinUniverse S).adjoinUniverse (secondArity S)

variable {V W D : Model (pairEndpoints S)} (first : Arrow V D) (next : Arrow W D)
  (fib : (pairPrefix prior S).Fibration next.native.old)

abbrev pairCone := ((pairPrefix prior S).pullback first.native.old next.native.old fib).1.cone

variable (supports : prior.Supported S)

/-- Both prescribed endpoints come from the two literal universe pullbacks
    in the selected old cone, with their original total projections. -/
def pairEndpointCone (tag : Bool) :
    EndpointCone first next (pairCone prior S first next fib) tag := by
  let oldCone := (prior.pullback first.native.old.old.old next.native.old.old.old fib.1.1).1.cone
  have arityCone := supports first.native.old.old.old next.native.old.old.old fib.1.1
  cases tag
  · exact SignatureNativePrefixUniversePullbacks.presheafTotal first.native.old.old next.native.old.old
      oldCone fib.1.2 arityCone
  · let firstPrefix := prior.adjoinUniverse S
    let nextCone := (firstPrefix.pullback first.native.old.old next.native.old.old fib.1).1.cone
    exact SignatureNativePrefixUniversePullbacks.presheafTotal first.native.old next.native.old
      nextCone fib.2 arityCone

variable (lineKan : Kan Cofibrations.original (SignatureNativePrefixUniverseModels.matchingMap next.native))

/-- The signed comparison for two earlier universe declarations uses only
    the original support of their common arity. -/
def pairEndpointIso (tag : Bool) :
    Iso (restricted first next (pairCone prior S first next fib) lineKan tag).total
      ((pairEndpoints S tag).family (pairCone prior S first next fib).apex).family.total :=
  endpointIso first next (pairCone prior S first next fib) lineKan tag
    (supports first.native.old.old.old next.native.old.old.old fib.1.1)
    (pairEndpointCone prior S first next fib supports tag)

end EarlierUniverses

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePullbacks
