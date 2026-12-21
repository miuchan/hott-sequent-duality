import CubicalSignatureNativeRaisedRawBoundarySubstitution
import CubicalSignatureNativeRaisedStructuralRule

namespace NatCubical.Glue.Sections.SignatureNativeRaisedRawBoundaryDescent

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (raiseObject)
open SignatureNativeRaisedStructuralCharts (Chart carrier)
open SignatureNativeRaisedStructuralGuards (ComparisonMatch ParameterMatch faceUp guardChart)
open SignatureNativeRaisedGeneratedSupport (Promotion)
open SignatureNativeRaisedStructuralRule (Rule)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor)
open SignatureNativePrefixRawArityMonos (Comparison variableArity)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixResolutionDescent (Guard Cover)
open SignatureNativeRawBoundaryDescent (Overlap assemble reads_face enter)
open SignatureNativeRawBoundaryExpressions (thenMap fromGuard)
open SignatureNativeRawSubstitutionExpressions (comparison_ext)
open SignatureNativeGeneratedRawArities (Generated)

universe u v

noncomputable section

variable {A K : Context.{u}} {I : Type v} {full : Guard K} {faces : I → Guard K}

/-- A cover of original written faces pulls back without changing the
labels or their membership tests. -/
theorem raiseCover (cover : Cover full faces) : Cover (faceUp full) (fun i => faceUp (faces i)) :=
  ⟨fun point => cover.visible point.down⟩

def Disjoint (faces : I → Guard K) : Prop :=
  ∀ i j {d : Nat} (name : K.At d), (faces i).Holds name → (faces j).Holds name → i = j

theorem raise_disjoint (h : Disjoint faces) : Disjoint (fun i => faceUp (faces i)) :=
  fun i j {_} point first next => h i j point.down first next

/-- In a disjoint written cover every overlap check identifies the
same face label, and hence the same whole original expression. -/
theorem overlap_disjoint {F : Endofunctor A} (parameter : Parameter F K)
    (pieces : ∀ i, Comparison (guard F parameter (faces i)) (variableArity A))
    (h : Disjoint faces) : Overlap parameter pieces := by
  intro i j X d point left right
  have same := h i j ((parameter.map X).apply point) left right
  subst j
  rfl

section Assemble

variable {F : Endofunctor A} {G : Endofunctor (raised A)}
  (arity : Chart F G) (old : Parameter F K) (upper : Parameter G (raised K))
  (parameters : ParameterMatch arity old upper)
  (cover : Cover full faces)
  (oldPieces : ∀ i, Comparison (guard F old (faces i)) (variableArity A))
  (upperPieces : ∀ i, Comparison (guard G upper (faceUp (faces i))) (variableArity (raised A)))
  (lowerChecks : Overlap old oldPieces) (higherChecks : Overlap upper upperPieces)
  (pieceReads : ∀ i, ComparisonMatch (guardChart arity old upper parameters (faces i))
    (carrier A) (oldPieces i) (upperPieces i))

include pieceReads in
/-- The original boundary assembler commutes with promotion of its
original written face terms. Different chosen labels above and below
give the same result by the checked overlaps at their own level. -/
theorem assemble_reads :
    ComparisonMatch (guardChart arity old upper parameters full) (carrier A)
      (assemble old oldPieces cover lowerChecks)
      (assemble upper upperPieces (raiseCover cover) higherChecks) := by
  intro X
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  let earlier := point.down
  obtain ⟨i, active⟩ := (cover.visible ((old.map X).apply earlier.val)).mp earlier.property
  let clause : ((guard F old (faces i)).obj X).total.At d := ⟨earlier.val, active⟩
  let localName := ((guardChart arity old upper parameters (faces i)).name X).val.apply ⟨clause⟩
  have high : ((assemble upper upperPieces (raiseCover cover) higherChecks).value (raiseObject X)).val.apply
        (((guardChart arity old upper parameters full).name X).val.apply point) =
      ((upperPieces i).value (raiseObject X)).val.apply localName :=
    congrArg (fun expression => (expression.value (raiseObject X)).val.apply localName)
      (reads_face upper upperPieces (raiseCover cover) higherChecks i)
  have low : ((assemble old oldPieces cover lowerChecks).value X).val.apply earlier =
      ((oldPieces i).value X).val.apply clause :=
    congrArg (fun expression => (expression.value X).val.apply clause)
      (reads_face old oldPieces cover lowerChecks i)
  exact high.trans ((congrArg (fun move => move.val.apply ⟨clause⟩) (pieceReads i X)).trans (congrArg ULift.up low.symm))

end Assemble

section CommonExpression

variable {F : Endofunctor A} {G : Endofunctor (raised A)} (old : Parameter F K)
  (term : Comparison F (variableArity A))

/-- A covered boundary can also arise by restricting the same written
term to each original face. Its overlaps compute at the very same cut. -/
def restrictTerm (face : Guard K) : Comparison (guard F old face) (variableArity A) :=
  thenMap (fromGuard old face) term

theorem restrictTerm_overlap : Overlap old (fun i => restrictTerm old term (faces i)) := by
  intro i j X d point first next
  rfl

/-- Assembling such a cover is literally the original term on the
whole guard, even if the original written faces overlap. -/
theorem assemble_restrictTerm (cover : Cover full faces) :
    assemble old (fun i => restrictTerm old term (faces i)) cover (restrictTerm_overlap old term) =
      restrictTerm old term full := by
  apply comparison_ext
  intro X
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨i, active⟩ := (cover.visible ((old.map X).apply point.val)).mp point.property
  exact congrArg (fun expression => (expression.value X).val.apply ⟨point.val, active⟩)
    (reads_face old (fun i => restrictTerm old term (faces i)) cover (restrictTerm_overlap old term) i)

variable {arity : Chart F G} (upper : Parameter G (raised K))
  (parameters : ParameterMatch arity old upper) {next : Comparison G (variableArity (raised A))}

theorem restrictTerm_reads (face : Guard K) (termReads : ComparisonMatch arity (carrier A) term next) :
    ComparisonMatch (guardChart arity old upper parameters face) (carrier A)
      (restrictTerm old term face) (restrictTerm upper next (faceUp face)) := by
  intro X
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun move => move.val.apply ⟨point.down.val⟩) (termReads X)

end CommonExpression

section Rule

variable {F : Endofunctor A} {generated : Generated F} (arity : Promotion generated)
  (old : Parameter F K) (upper : Parameter arity.upper (raised K))
  (parameters : ParameterMatch arity.chart old upper)
  (cover : Cover full faces)
  (oldPieces : ∀ i, Comparison (guard F old (faces i)) (variableArity A))
  (upperPieces : ∀ i, Comparison (guard arity.upper upper (faceUp (faces i))) (variableArity (raised A)))
  (pieceReads : ∀ i, ComparisonMatch (guardChart arity.chart old upper parameters (faces i))
    (carrier A) (oldPieces i) (upperPieces i))

/-- A finite or arbitrary indexed checked cover carries the actual
old assembled boundary and its promoted assembly. -/
def assembleRule (lowerChecks : Overlap old oldPieces) (higherChecks : Overlap upper upperPieces) : Rule A where
  input := F
  generated := generated
  promote := arity
  profile := K
  parameter := old
  nextParameter := upper
  parameterReads := parameters
  face := full
  boundary := assemble old oldPieces cover lowerChecks
  nextBoundary := assemble upper upperPieces (raiseCover cover) higherChecks
  boundaryReads := assemble_reads arity.chart old upper parameters cover oldPieces upperPieces lowerChecks higherChecks pieceReads

/-- Independently promoted clauses on a disjoint written cover assemble
with neither a lower nor an upper semantic overlap premise. -/
def disjointRule (h : Disjoint faces) : Rule A :=
  assembleRule arity old upper parameters cover oldPieces upperPieces pieceReads
    (overlap_disjoint old oldPieces h) (overlap_disjoint upper upperPieces (raise_disjoint h))

end Rule

end
end NatCubical.Glue.Sections.SignatureNativeRaisedRawBoundaryDescent
