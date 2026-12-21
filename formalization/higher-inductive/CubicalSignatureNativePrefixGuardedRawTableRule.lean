import CubicalSignatureNativePrefixRawTableHomotopies
import CubicalSignatureNativePrefixRecursiveCellAcyclic

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedRawTableRule

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Stage)
open SignatureNativePrefixRecursiveFixedGuards (guard signature)
open SignatureNativePrefixRawArityMonos (variableArity parameterArity parameter table tableParameter table_mono variable_mono
  parameter_mono expectedTable)
open SignatureNativePrefixRawTableHomotopies (coordinate bodyMove acyclic)
open SignatureNativePrefixRelativeMapSpaces (Product fst snd)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Inverse Laws overMap)
open SignatureNativeArityMotionTables (Tables mapTables_evaluate)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativePrefixLoopPairLifting (Mono)
open DependentProduct (evaluate evaluate_eq evaluate_natural)

universe u

noncomputable section

variable {A K Q : Context.{u}} (q : Map Q K)

abbrev body := parameterArity (variableArity A) Q
abbrev slots := parameter (variableArity A) Q
abbrev input := table q (body (A := A) (Q := Q)) slots

variable {X Y : Object A}

private abbrev entries {d : Nat} (point : ((input q).obj X).total.At d) := point.val.2
private abbrev clock {d : Nat} (point : ((input q).obj X).total.At d) := point.val.1.2

private theorem parameter_reads {d : Nat} (point : ((input q).obj X).total.At d) :
    (entries q point).1 = clock q point :=
  congrArg Sigma.fst point.property

private theorem apply_eq {d e : Nat} {first next : (Tables q (snd A Q)).At d} (same : first = next)
    (probe : CubeSub d e) (chosen : Q.At e) (named : q.apply chosen = K.restrict first.1 probe)
    (nextNamed : q.apply chosen = K.restrict next.1 probe) :
    first.2.apply probe chosen named = next.2.apply probe chosen nextNamed := by
  subst next
  rfl

/-- The entire relative table gives exactly the written result index at
    any actual generalized external slot. -/
def operand {d e : Nat} (point : ((input q).obj X).total.At d) (probe : CubeSub d e) (chosen : Q.At e)
    (named : q.apply chosen = K.restrict (clock q point) probe) : X.total.At e :=
  ((entries q point).2.apply probe chosen
    (named.trans (congrArg (fun value => K.restrict value probe) (parameter_reads q point)).symm)).1

theorem operand_index {d e : Nat} (point : ((input q).obj X).total.At d) (probe : CubeSub d e) (chosen : Q.At e)
    (named : q.apply chosen = K.restrict (clock q point) probe) :
    X.project.apply (operand q point probe chosen named) = A.restrict point.val.1.1 probe :=
  congrArg Prod.fst (apply_eq q point.property probe chosen _ named)

variable (face : CofibrantParameterFace Cofibrations.original K)
  (select : Map (faceContext face) Q) (selects : select.thenMap q = inclusion face)

abbrev guarded := guard (input (A := A) q) (tableParameter q body slots) face

private def slotOf (X : Object A) : Map ((guarded q face).obj X).total Q where
  apply point := select.apply ⟨clock q point.val, point.property⟩
  natural point sub := select.natural ⟨clock q point.val, point.property⟩ sub

include selects in
private theorem slotAt {d : Nat} (point : ((guarded q face).obj X).total.At d) :
    q.apply ((slotOf q face select X).apply point) = (entries q point.val).1 :=
  (congrArg (fun map => map.apply ⟨clock q point.val, point.property⟩) selects).trans (parameter_reads q point.val).symm

/-- The written guard prescribes the value at its selected external
    slot. The result map uses the original named index, even in raw stages. -/
def boundary (X : Object A) : Move ((guarded q face).obj X) X where
  val := {
    apply point := (evaluate (entries q point.val) ((slotOf q face select X).apply point) (slotAt q face select selects point)).1
    natural point sub := by
      let source := slotOf q face select X
      have equal := source.natural point sub
      let table := entries q point.val
      let next := (guarded q face).obj X |>.total.restrict point sub
      have localFits : q.apply (Q.restrict (source.apply point) sub) = ((Tables q (slots.map X)).restrict table sub).1 :=
        (congrArg q.apply equal).trans (slotAt q face select selects next)
      exact congrArg Prod.fst ((evaluate_natural table (source.apply point) (slotAt q face select selects point) sub localFits).trans
        (evaluate_eq rfl equal localFits (slotAt q face select selects next))) }
  property := Map.equal_of_apply_eq fun point =>
    let selected := (slotOf q face select X).apply point
    let named := (slotAt q face select selects point).trans (parameter_reads q point.val)
    (operand_index q point.val CubeSub.identity selected (named.trans (K.identity (clock q point.val)).symm)).trans
      (A.identity point.val.val.1.1)

private theorem boundary_natural (f : Move X Y) :
    ((guarded q face).map f).val.thenMap (boundary q face select selects Y).val =
      (boundary q face select selects X).val.thenMap f.val :=
  Map.equal_of_apply_eq fun point => congrArg Prod.fst
    (mapTables_evaluate q ((body (A := A) (Q := Q)).map f).val (slots.natural f)
      (entries q point.val) ((slotOf q face select X).apply point) (slotAt q face select selects point))

/-- An actual raw recursive signature for a potentially varying external
    family of incoming operands, guarded by selecting one written slot. -/
def rawSignature : Signature A :=
  signature (input q) (tableParameter q body slots) face (boundary q face select selects)
    (boundary_natural q face select selects) (table_mono q body slots (parameter_mono _ _ variable_mono))

section Tests

private def pairLine {S T : Object A} (hom : RelativeMapHomotopy S.project T.project) :
    RelativeMapHomotopy (coordinate (body (A := A) (Q := Q)) slots S)
      (coordinate (body (A := A) (Q := Q)) slots T) where
  line point := (hom.line point.1, Q.restrict point.2 CubeSub.weaken)
  lineAt point := Prod.ext (hom.lineAt point.1) rfl
  natural point sub := Prod.ext (hom.natural point.1 sub) (restrict_weaken_lift Q point.2 sub)

private def pairMove (move : overMap X.project Y.project) :
    overMap (coordinate (body (A := A) (Q := Q)) slots X) (coordinate (body (A := A) (Q := Q)) slots Y) :=
  bodyMove body slots move

/-- A bona fide cylinder comparison of the incoming carrier over the
    fixed index is enough for this written table signature. -/
def chosenBodyInverse (f : Move X Y) (inverse : Inverse X.project Y.project f) :
    Inverse (coordinate (body (A := A) (Q := Q)) slots X) (coordinate (body (A := A) (Q := Q)) slots Y)
      (bodyMove body slots f) where
  back := pairMove inverse.back
  source := pairLine inverse.source
  target := pairLine inverse.target
  source_lower := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) inverse.source_lower) (restrict_weaken_close Q point.2 false)
  source_upper := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) inverse.source_upper) (restrict_weaken_close Q point.2 true)
  target_lower := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) inverse.target_lower) (restrict_weaken_close Q point.2 false)
  target_upper := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) inverse.target_upper) (restrict_weaken_close Q point.2 true)

variable {test : Tests.{u}} (laws : Laws test)

include laws in
theorem relative_acyclic (f : Move X Y) (mono : Mono f.val) (inverse : Inverse X.project Y.project f) :
    (Mono (((rawSignature q face select selects).input.map f).val) ∧
      test.weak (((rawSignature q face select selects).input.map f).val)) ∧
    (Mono (((rawSignature q face select selects).guard.map f).val) ∧
      test.weak (((rawSignature q face select selects).guard.map f).val)) :=
  acyclic q body slots face laws f (parameter_mono _ _ variable_mono f mono) (chosenBodyInverse f inverse)

include laws in
/-- On the test-fibrant portion of the original index slice, the
    ambient Whitehead rule supplies the actual relative comparison. -/
theorem relative_acyclic_of_test (f : Move X Y) (mono : Mono f.val) (weak : test.weak f.val)
    (first : test.relative X.project) (next : test.relative Y.project) :
    (Mono (((rawSignature q face select selects).input.map f).val) ∧
      test.weak (((rawSignature q face select selects).input.map f).val)) ∧
    (Mono (((rawSignature q face select selects).guard.map f).val) ∧
      test.weak (((rawSignature q face select selects).guard.map f).val)) := by
  obtain ⟨inverse⟩ := laws.sliceWhitehead X.project Y.project f first next weak
  exact relative_acyclic q face select selects laws f mono inverse

include laws in
/-- This actual successor is test acyclic whenever its incoming map
    carries a relative inverse in the original fixed index. -/
theorem advance_acyclic (ambient : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak)
    (stage : Stage (rawSignature (A := A) q face select selects))
    (inverse : Inverse stage.before.project stage.after.project stage.inclusion) :
    Mono stage.advance.inclusion.val ∧ test.weak stage.advance.inclusion.val :=
  let pair := relative_acyclic q face select selects laws stage.inclusion stage.preserves inverse
  SignatureNativePrefixRecursiveCellAcyclic.advance_acyclic ambient stage pair.1.2 pair.2.2

end Tests
end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedRawTableRule
