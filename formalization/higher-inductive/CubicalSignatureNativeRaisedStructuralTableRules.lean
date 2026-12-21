import CubicalSignatureNativeRaisedStructuralRecursiveKan

namespace NatCubical.Glue.Sections.SignatureNativeRaisedStructuralTableRules

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised raisedMap)
open SignatureNativeRaisedTableSupport (raiseObject WrittenTable)
open SignatureNativeRaisedStructuralCharts (carrier)
open SignatureNativeRaisedStructuralGuards (ParameterMatch ComparisonMatch faceUp guardChart parameter_product_matches)
open SignatureNativeRaisedStructuralComparisons (thenComparison composition_reads)
open SignatureNativeRaisedDependentTableCharts (tableChart)
open SignatureNativeRaisedGeneratedSupport (Promotion)
open SignatureNativeRaisedStructuralRule (Rule)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor)
open SignatureNativePrefixRawArityMonos (Comparison variableArity parameterArity parameter table tableParameter)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixRelativeMapSpaces (snd)
open SignatureNativeArityMotionTables (Tables mapTables_evaluate)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGeneratedRawArities (Generated)
open DependentProduct (evaluate evaluate_natural evaluate_eq)

universe u

noncomputable section

section Evaluation

variable {A Q K : Context.{u}} {F : Endofunctor A} (q : Map Q K) (slots : Parameter F Q)
  (face : CofibrantParameterFace Cofibrations.original K) (select : Map (faceContext face) Q)
  (typed : select.thenMap q = inclusion face)

private abbrev input := table q F slots
private abbrev profile := tableParameter q F slots
private abbrev guarded := guard (input q slots) (profile q slots) face

private def slotAt (X : Object A) : Map ((guarded q slots face).obj X).total Q where
  apply point := select.apply ⟨point.val.val.1.2, point.property⟩
  natural point sub := select.natural ⟨point.val.val.1.2, point.property⟩ sub

include typed in
private theorem fitsSlot {X : Object A} {d : Nat} (point : ((guarded q slots face).obj X).total.At d) :
    q.apply ((slotAt q slots face select X).apply point) = point.val.val.2.1 :=
  (congrArg (fun map => map.apply ⟨point.val.val.1.2, point.property⟩) typed).trans
    (congrArg Sigma.fst point.val.property).symm

private theorem sameEvaluation {d : Nat} {first next : (Tables q (snd A Q)).At d} (same : first = next)
    (point : Q.At d) (named : q.apply point = first.1) (later : q.apply point = next.1) :
    evaluate first point named = evaluate next point later := by
  cases same
  rfl

/-- The guarded table boundary evaluates its actual selected external
slot. The returned value is the entire recursive body at that slot. -/
def selectBody : Comparison (guarded q slots face) F where
  value X := ⟨⟨fun point => evaluate point.val.val.2 ((slotAt q slots face select X).apply point) (fitsSlot q slots face select typed point),
    fun point sub => by
      let selected := slotAt q slots face select X
      let next := ((guarded q slots face).obj X).total.restrict point sub
      have same := selected.natural point sub
      have fits : q.apply (Q.restrict (selected.apply point) sub) =
          ((Tables q (slots.map X)).restrict point.val.val.2 sub).1 :=
        (congrArg q.apply same).trans (fitsSlot q slots face select typed next)
      exact (evaluate_natural point.val.val.2 (selected.apply point) (fitsSlot q slots face select typed point) sub fits).trans
        (evaluate_eq rfl same fits (fitsSlot q slots face select typed next))⟩,
    Map.equal_of_apply_eq fun point =>
      (congrArg Prod.fst (sameEvaluation q point.val.property ((slotAt q slots face select X).apply point)
        (fitsSlot q slots face select typed point) (congrArg (fun map => map.apply ⟨point.val.val.1.2, point.property⟩) typed))).trans
          (A.identity point.val.val.1.1)⟩
  natural f := Subtype.ext (Map.equal_of_apply_eq fun point =>
    mapTables_evaluate q (F.map f).val (slots.natural f) point.val.val.2
      ((slotAt q slots face select _).apply point) (fitsSlot q slots face select typed point))

end Evaluation

section Promotion

variable {A Q K : Context.{u}} {F : Endofunctor A} {original : Generated F} (body : Promotion original)
  (q : Map Q K) (old : Parameter F Q) (new : Parameter body.upper (raised Q))
  (interpreted : ParameterMatch body.chart old new)
  (face : CofibrantParameterFace Cofibrations.original K) (select : Map (faceContext face) Q)
  (typed : select.thenMap q = inclusion face)

private abbrev tableBody := body.tabulate q old new interpreted

def selectUp : Map (faceContext (faceUp face)) (raised Q) where
  apply point := ⟨select.apply ⟨point.val.down, point.property⟩⟩
  natural point sub := congrArg ULift.up (select.natural ⟨point.val.down, point.property⟩ sub)

include typed in
theorem selectUp_typed : (selectUp face select).thenMap (raisedMap q) = inclusion (faceUp face) :=
  Map.equal_of_apply_eq fun point => congrArg ULift.up (congrArg (fun map => map.apply ⟨point.val.down, point.property⟩) typed)

theorem profile_reads :
    ParameterMatch (tableBody body q old new interpreted).chart (tableParameter q F old)
      (tableParameter (raisedMap q) body.upper new) := fun _ => rfl

private abbrev upperGuard := guardChart (tableBody body q old new interpreted).chart (tableParameter q F old)
  (tableParameter (raisedMap q) body.upper new) (profile_reads body q old new interpreted) face

include typed in
/-- Specialization at an original written slot commutes with promotion
of the entire table, including a recursively generated nested body. -/
theorem selected_body_reads :
    ComparisonMatch (upperGuard body q old new interpreted face) body.chart
      (selectBody q old face select typed)
      (selectBody (raisedMap q) new (faceUp face) (selectUp face select) (selectUp_typed q face select typed)) :=
  fun _ => rfl

variable (lower : Comparison F (variableArity A)) (upper : Comparison body.upper (variableArity (raised A)))
  (reads : ComparisonMatch body.chart (carrier A) lower upper)

/-- The original written guard of a recursive table may evaluate a
nested body and then observe it structurally. Only that already
interpreted body observation and the original slot selection enter. -/
def selectedRule : Rule A where
  input := table q F old
  generated := .tabulate q old original
  promote := tableBody body q old new interpreted
  profile := K
  parameter := tableParameter q F old
  nextParameter := tableParameter (raisedMap q) body.upper new
  parameterReads := profile_reads body q old new interpreted
  face := face
  boundary := thenComparison (selectBody q old face select typed) lower
  nextBoundary := thenComparison
    (selectBody (raisedMap q) new (faceUp face) (selectUp face select) (selectUp_typed q face select typed)) upper
  boundaryReads := composition_reads (selected_body_reads body q old new interpreted face select typed) reads

end Promotion

/-- An original external table of any promoted body uses its own
actual slot projection. This includes nested external tables and
products of whole paths. -/
def selectedExternalRule {A Q K : Context.{u}} {F : Endofunctor A} {original : Generated F} (body : Promotion original)
    (q : Map Q K) (face : CofibrantParameterFace Cofibrations.original K) (select : Map (faceContext face) Q)
    (typed : select.thenMap q = inclusion face) (lower : Comparison (parameterArity F Q) (variableArity A))
    (upper : Comparison (parameterArity body.upper (raised Q)) (variableArity (raised A)))
    (reads : ComparisonMatch (body.external Q).chart (carrier A) lower upper) : Rule A :=
  selectedRule (body.external Q) q (parameter F Q) (parameter body.upper (raised Q))
    (parameter_product_matches body.chart Q) face select typed lower upper reads

end
end NatCubical.Glue.Sections.SignatureNativeRaisedStructuralTableRules
