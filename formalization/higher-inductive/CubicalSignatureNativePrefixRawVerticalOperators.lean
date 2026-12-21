import CubicalSignatureNativePrefixVerticalPathFree
import CubicalSignatureNativeVerticalPathTests

namespace NatCubical.Glue.Sections.SignatureNativePrefixRawVerticalOperators

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra)
open SignatureNativePrefixVerticalPathTower (signature withClocks signedInput signed_boundary verticalMove)
open SignatureNativePrefixVerticalPathFree (free)
open SignatureNativePathInputExactness (Vertical verticalIndex verticalEndpoint Operator)
open SignatureNativeClockEndpoints (clockGuard_iff readSign_recovers)
open SignatureNativePointedCubeCurrying (LineMap readLine nameLine readLine_end nameLine_end read_nameLine name_readLine)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixTestArities (Tests)

universe u

noncomputable section

variable {A : Context.{u}}

private def dropClock (X : Object A) :
    Map (SignatureNativePrefixVerticalPathTower.Input X).total (Parameters (Vertical X.project) 1) :=
  ⟨fun point => (point.1, point.2.down), fun _ _ => rfl⟩

private def keepClock (X : Object A) :
    Map (Parameters (Vertical X.project) 1) (SignatureNativePrefixVerticalPathTower.Input X).total :=
  ⟨fun point => (point.1, ⟨point.2⟩), fun _ _ => rfl⟩

variable (model : Algebra (signature A))

private def named : LineMap (verticalIndex model.carrier.project) model.carrier.project :=
  ⟨(keepClock model.carrier).thenMap model.operation.val, fun point =>
    congrArg (fun map => map.apply ((keepClock model.carrier).apply point)) model.operation.property⟩

private abbrev line := readLine (named model)

/-- A guarded path operation on the raw slice is a genuine endomorphism
    of whole vertical paths with both original endpoints held fixed. -/
def operator : Operator model.carrier.project where
  value := ⟨fun point => ⟨(point.val.1, (line model).line point), (line model).lineAt point⟩,
    fun point sub => Subtype.ext (Prod.ext rfl ((line model).natural point sub))⟩
  ends side := by
    have observed := congrArg FamilyMap.value (readLine_end (named model) side)
    exact observed.trans
      ((congrArg (signedInput model.carrier side).thenMap model.agrees).trans (signed_boundary model.carrier side))

variable (X : Object A) (op : Operator X.project)

private def asLine : RelativeMapHomotopy (verticalIndex X.project) X.project where
  line point := (op.value.apply point).val.2
  lineAt point := (op.value.apply point).property.trans
    (congrArg (fun base => A.restrict base CubeSub.weaken) (op.index_at point))
  natural point sub := congrArg (fun path => path.val.2) (op.value.natural point sub)

/-- Every ordinary endomorphism with the original endpoint equations
    represents an algebra of the very same recursive raw signature. -/
def algebra : Algebra (signature A) where
  carrier := X
  operation := ⟨(dropClock X).thenMap (nameLine (asLine X op)).value,
    Map.equal_of_apply_eq fun point => (nameLine (asLine X op)).over ((dropClock X).apply point)⟩
  agrees := by
    apply Map.equal_of_apply_eq
    intro d point
    obtain ⟨side, clock⟩ := (clockGuard_iff.{u} _).mp point.2.property
    have endpoint : (nameLine (asLine X op)).value.apply (point.1, point.2.val.down) =
        (verticalEndpoint X.project side).apply point.1 :=
      (congrArg (fun tick => (nameLine (asLine X op)).value.apply (point.1, tick)) clock).trans
        ((congrArg (fun map => map.value.apply point.1) (nameLine_end (asLine X op) side)).trans
          (congrArg (fun map => map.apply point.1) (op.ends side)))
    have named : point = (signedInput X side).apply point.1 :=
      Prod.ext rfl (Subtype.ext (congrArg ULift.up clock))
    exact endpoint.trans ((congrArg (SignatureNativePrefixVerticalPathTower.boundary X).val.apply named).trans
      (congrArg (fun map => map.apply point.1) (signed_boundary X side))).symm

theorem operator_algebra : operator (algebra X op) = op := by
  have forms : named (algebra X op) = nameLine (asLine X op) := FamilyMap.equal_of_value_eq fun _ => rfl
  have full := (congrArg readLine forms).trans (read_nameLine (asLine X op))
  apply Operator.ext
  exact Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (op.index_at point).symm
    (congrArg (fun path => path.line point) full))

theorem algebra_operator :
    (algebra model.carrier (operator model)).operation.val = model.operation.val :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => map.value.apply ((dropClock model.carrier).apply point))
    (name_readLine (named model))

/-- The actual seed-generated free carrier supports the original
    endpoint-preserving operation on all its whole vertical paths. -/
def freeOperator : Operator (free X).carrier.project :=
  operator (free X)

section Tests

variable {test : Tests.{u}} (laws : SignatureNativeVerticalPathTests.Laws test)
  {S T : Object A} (move : Move S T)

theorem withClocks_mono (Q : Context.{u}) (mono : Mono move.val) :
    Mono ((withClocks Q).map move).val := by
  intro d first next same
  exact Prod.ext (SignatureNativePrefixVerticalPathTower.vertical_mono move mono d (congrArg Prod.fst same))
    (congrArg (fun point : ((withClocks Q).obj T).total.At d => point.2) same)

include laws in
theorem withClocks_test (Q : Context.{u}) (weak : test.weak move.val) :
    test.weak ((withClocks Q).map move).val :=
  laws.fixedProduct _ Q
    (SignatureNativeVerticalPathTests.vertical_weak laws move.val (Map.identityMap A) move.property weak)

end Tests
end
end NatCubical.Glue.Sections.SignatureNativePrefixRawVerticalOperators
