import SyntacticCwFHoTTContextTransport
import SyntacticCwFHoTTDependentCurryingBeta

namespace SyntacticCwF.HoTTComprehension.NestedPathInduction

open HoTTJudgments (Formed HasTerm TermEquality TypedSubstitution TypeEquality identityHypothesis identityHypothesis_formed
  identityDiagonal_typed newest substitute_projection weaken)
open HoTTJudgments.DependentCurrying (abstract abstract_typed consumeVariables consumeVariables_beta consumeVariables_congruent
  consumeVariables_substitute consumeVariables_typed family_substitute)
open HoTTRaw (Sub Term Ty)
open RawBinders (Expr Substitution)

variable {X : TelescopeContext} {P : ContextPath contexts X} {A : TypeAt X}

/-- Three residual fields above the older path, with the concrete
    type comparisons on the older reflexivity substitution. -/
structure Suffix (P : ContextPath contexts X) (A : TypeAt X) where
  first : TypeAt P.total
  second : TypeAt (extend first)
  last : TypeAt (extend second)
  firstRead : first.val.substitute P.refl.val = A.val
  secondRead : second.val.substitute P.refl.val.lift = weaken A.val
  lastRead : TypeEquality (endpoints A).written (last.val.substitute (P.refl.val.under 2)) (identityHypothesis A.val)

namespace Suffix

variable (S : Suffix P A)

abbrev total := extend S.last

private theorem restrictPrefix : TypedSubstitution (extend S.second).written (endpoints A).written (P.refl.val.under 2) := by
  have one := P.refl.property.lift X.formed S.first.property
  change TypedSubstitution (extend S.first).written (X.written.snoc (S.first.val.substitute P.refl.val)) P.refl.val.lift at one
  rw [S.firstRead] at one
  have two := one.lift (extend A).formed S.second.property
  change TypedSubstitution (extend S.second).written ((extend A).written.snoc (S.second.val.substitute P.refl.val.lift))
    (P.refl.val.under 2) at two
  rw [S.secondRead] at two
  exact two

def restrictedType : TypeAt (endpoints A) :=
  ⟨S.last.val.substitute (P.refl.val.under 2), S.last.property.substitute S.restrictPrefix⟩

abbrev restricted := extend S.restrictedType

/-- The written reindexing of the three declarations on the older diagonal. -/
def restrict : Hom S.restricted S.total :=
  ⟨P.refl.val.under 3, S.restrictPrefix.lift (endpoints A).formed S.last.property⟩

private def changeLast {Y : TelescopeContext} (left right : TypeAt Y)
    (same : TypeEquality Y.written left.val right.val) : Hom (extend left) (extend right) := by
  refine ⟨Expr.var, ?_⟩
  have variableAt : HasTerm (extend left).written (newest Y.size) (left.val.substitute (Substitution.projection Y.size)) := by
    rw [substitute_projection]
    exact .var _ (extend left).formed
  have changed := (TypedSubstitution.project left.property).pair right.property
    (variableAt.convert (same.substitute (TypedSubstitution.project left.property)))
  have tuple : (Substitution.projection Y.size : Sub Y.size (Y.size+1)).snoc (newest Y.size) = Expr.var :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  exact tuple ▸ changed

def toOrdinary : Hom S.restricted (pathContext A) := changeLast S.restrictedType (pathType A) S.lastRead
def fromOrdinary : Hom (pathContext A) S.restricted := changeLast (pathType A) S.restrictedType S.lastRead.symm

/-- The full diagonal is the ordinary last-field diagonal, followed by
    literal coordinate conversion and the typed older restriction. -/
def diagonal : Hom (extend A) S.total := thenDo (thenDo (relativePath A).refl S.fromOrdinary) S.restrict

private theorem diagonal_reads : S.diagonal.val = S.restrict.val.thenDo (relativePath A).refl.val := by
  let diagonal : Sub (X.size+3) (X.size+1) := (relativePath A).refl.val
  change S.restrict.val.thenDo (fun i : Fin (X.size+3) => (.var i : Term (X.size+3)).substitute diagonal) = _
  rfl

variable (elimination : PathElimination P)

private def innerMotive (D : TypeAt S.total) : TypeAt (pathContext A) := pullType D (thenDo S.fromOrdinary S.restrict)

private theorem innerSubstitution (D : TypeAt S.total) : pullType (S.innerMotive D) (relativePath A).refl = pullType D S.diagonal := by
  unfold innerMotive diagonal
  rw [pullType_comp]
  exact congrArg (pullType D) (contexts.assoc _ _ _).symm

private def innerMethod (D : TypeAt S.total) (method : TermAt (pullType D S.diagonal)) :
    TermAt (pullType (S.innerMotive D) (relativePath A).refl) := (S.innerSubstitution D).symm ▸ method

private def inner (D : TypeAt S.total) (method : TermAt (pullType D S.diagonal)) : TermAt (pullType D S.restrict) := by
  let lifted := (relativeElimination A).fill (S.innerMotive D) (S.innerMethod D method)
  have moved := lifted.property.substitute S.toOrdinary.property
  change HasTerm S.restricted.written (lifted.val.substitute Expr.var)
    ((D.val.substitute (S.restrict.val.thenDo Expr.var)).substitute Expr.var) at moved
  have coords : S.restrict.val.thenDo (Expr.var : Sub S.restricted.size S.restricted.size) = S.restrict.val :=
    funext fun i => Expr.substitute_identity (S.restrict.val i)
  rw [coords, Expr.substitute_identity, Expr.substitute_identity] at moved
  exact ⟨lifted.val, moved⟩

private theorem inner_reads (D : TypeAt S.total) (method : TermAt (pullType D S.diagonal)) :
    TermEquality (extend A).written ((S.inner D method).val.substitute (relativePath A).refl.val)
      method.val (pullType D S.diagonal).val := by
  have reads := (relativeElimination A).computes (S.innerMotive D) (S.innerMethod D method)
  have same : (S.innerMethod D method).val = method.val :=
    cast_value (S.innerSubstitution D).symm method
  change TermEquality (extend A).written ((S.inner D method).val.substitute (relativePath A).refl.val)
    (S.innerMethod D method).val (pullType (S.innerMotive D) (relativePath A).refl).val at reads
  have payload : TermEquality (extend A).written ((S.inner D method).val.substitute (relativePath A).refl.val)
      method.val (pullType (S.innerMotive D) (relativePath A).refl).val := by
    rw [← same]
    exact reads
  exact Eq.mp (congrArg (fun family => TermEquality (extend A).written
    ((S.inner D method).val.substitute (relativePath A).refl.val) method.val family.val) (S.innerSubstitution D)) payload
where
  cast_value {Y : TelescopeContext} {U V : TypeAt Y} (same : U = V) (term : TermAt U) :
      (same ▸ term : TermAt V).val = term.val := by
    cases same
    rfl

private def outerMotive (D : TypeAt S.total) : TypeAt P.total :=
  ⟨HoTTJudgments.DependentCurrying.family S.first.val S.second.val S.last.val D.val,
    HoTTJudgments.DependentCurrying.family_formed S.first.property S.second.property S.last.property D.property⟩

private theorem outerMotive_reads (D : TypeAt S.total) : (pullType (S.outerMotive D) P.refl).val =
    HoTTJudgments.DependentCurrying.family A.val (weaken A.val) S.restrictedType.val (pullType D S.restrict).val := by
  change (HoTTJudgments.DependentCurrying.family S.first.val S.second.val S.last.val D.val).substitute P.refl.val = _
  rw [family_substitute, S.firstRead, S.secondRead]
  rfl

private def outerMethod (D : TypeAt S.total) (method : TermAt (pullType D S.diagonal)) : TermAt (pullType (S.outerMotive D) P.refl) :=
  ⟨abstract A.val (weaken A.val) S.restrictedType.val (pullType D S.restrict).val (S.inner D method).val,
    (S.outerMotive_reads D).symm ▸ abstract_typed A.property (A.property.weaken A.property) S.restrictedType.property
      (pullType D S.restrict).property (S.inner D method).property⟩

/-- Nested elimination for three written fields above any older path.
    Eliminating the older path keeps the remaining fields as dependent arguments. -/
def fill (D : TypeAt S.total) (method : TermAt (pullType D S.diagonal)) : TermAt D :=
  let outer := elimination.fill (S.outerMotive D) (S.outerMethod D method)
  ⟨consumeVariables S.first.val S.second.val S.last.val D.val outer.val,
    consumeVariables_typed P.total.formed S.first.property S.second.property S.last.property D.property outer.property⟩

private theorem fill_at_restrict (D : TypeAt S.total) (method : TermAt (pullType D S.diagonal)) :
    (S.fill elimination D method).val.substitute S.restrict.val =
      consumeVariables A.val (weaken A.val) S.restrictedType.val (pullType D S.restrict).val
        ((elimination.fill (S.outerMotive D) (S.outerMethod D method)).val.substitute P.refl.val) := by
  change (consumeVariables S.first.val S.second.val S.last.val D.val
      (elimination.fill (S.outerMotive D) (S.outerMethod D method)).val).substitute (P.refl.val.under 3) = _
  rw [consumeVariables_substitute, S.firstRead, S.secondRead]
  rfl

private theorem outer_reads (D : TypeAt S.total) (method : TermAt (pullType D S.diagonal)) :
    TermEquality S.restricted.written ((S.fill elimination D method).val.substitute S.restrict.val)
      (S.inner D method).val (pullType D S.restrict).val := by
  have outer := elimination.computes (S.outerMotive D) (S.outerMethod D method)
  have boundary : TermEquality X.written
      ((elimination.fill (S.outerMotive D) (S.outerMethod D method)).val.substitute P.refl.val)
      (abstract A.val (weaken A.val) S.restrictedType.val (pullType D S.restrict).val (S.inner D method).val)
      (HoTTJudgments.DependentCurrying.family A.val (weaken A.val) S.restrictedType.val (pullType D S.restrict).val) :=
    (S.outerMotive_reads D) ▸ outer
  have lifted := consumeVariables_congruent X.formed A.property (A.property.weaken A.property) S.restrictedType.property
    (pullType D S.restrict).property boundary
  have contracted := consumeVariables_beta X.formed A.property (A.property.weaken A.property) S.restrictedType.property
    (pullType D S.restrict).property (S.inner D method).property
  rw [fill_at_restrict]
  exact lifted.trans contracted

/-- The computation of nested path induction uses the older path
    computation, the curried beta laws, and the last path computation. -/
theorem computes (D : TypeAt S.total) (method : TermAt (pullType D S.diagonal)) :
    TermEquality (extend A).written ((S.fill elimination D method).val.substitute S.diagonal.val) method.val
      (pullType D S.diagonal).val := by
  let name := thenDo (relativePath A).refl S.fromOrdinary
  have specialized := (S.outer_reads elimination D method).substitute name.property
  change TermEquality (extend A).written
    (((S.fill elimination D method).val.substitute S.restrict.val).substitute (relativePath A).refl.val)
    ((S.inner D method).val.substitute (relativePath A).refl.val)
    ((D.val.substitute S.restrict.val).substitute (relativePath A).refl.val) at specialized
  rw [Expr.substitute_comp, Expr.substitute_comp, ← S.diagonal_reads] at specialized
  exact specialized.trans (S.inner_reads D method)

end Suffix
end SyntacticCwF.HoTTComprehension.NestedPathInduction
