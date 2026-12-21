import SyntacticCwFHoTTJudgmentalPullbacks
import SyntacticCwFHoTTPrincipalCongruence

namespace SyntacticCwF.HoTTComprehension.Judgmental.SigmaSplit

open HoTTJudgments (HasTerm TermEquality TypeEquality TypedPrincipalBeta newest substitute_projection weaken weaken_snoc
  sumBranchMap sumArguments)
open HoTTSequent (sigmaHead sigmaHeadTerm sigmaHead_exchange sigmaHead_cut_term)
open HoTTRaw (Term Ty Sub)
open RawBinders (Expr Substitution)

variable {Γ X : TelescopeContext}

def sumType (A : TypeAt Γ) (B : TypeAt (extend A)) : TypeAt Γ :=
  ⟨HoTTRaw.sigma A.val B.val, .sigma A.property B.property⟩

private abbrev firstVariable (n : Nat) : Term (n+2) := .var (0 : Fin (n+1)).succ

def oldBase (A : TypeAt Γ) (B : TypeAt (extend A)) : Hom (extend B) Γ := thenDo (project B) (project A)

private theorem oldWeakens (A : TypeAt Γ) (B : TypeAt (extend A)) (body : Ty Γ.size) :
    body.substitute (oldBase A B).val = weaken (weaken body) := by
  change body.substitute ((Substitution.projection Γ.size).thenDo (Substitution.projection (Γ.size+1))) = _
  rw [← Expr.substitute_comp, substitute_projection, substitute_projection]

private theorem firstBranch (A : TypeAt Γ) (B : TypeAt (extend A)) :
    HasTerm (extend B).written (firstVariable Γ.size) ((weaken A.val).substitute (sumBranchMap A.val B.val)) := by
  change HasTerm (extend B).written (firstVariable Γ.size)
    ((weaken A.val).substitute ((oldBase A B).val.snoc
      (HoTTRaw.pair (A.val.substitute (oldBase A B).val) (B.val.substitute (oldBase A B).val.lift)
        (firstVariable Γ.size) (newest (Γ.size+1)))))
  rw [weaken_snoc, oldWeakens]
  exact .var _ (extend B).formed

/-- The first projection is the actual dependent sum head with the first
    component as its branch. -/
def first (A : TypeAt Γ) (B : TypeAt (extend A)) : TermAt (pullType A (project (sumType A B))) := by
  let weakened := A.property.weaken (sumType A B).property
  let head := sigmaHead Γ.formed A.property B.property weakened (firstBranch A B)
  have typed := head.checked
  change HasTerm (extend (sumType A B)).written (sigmaHeadTerm A.val B.val (weaken A.val) (firstVariable Γ.size))
    (weaken A.val) at typed
  refine ⟨sigmaHeadTerm A.val B.val (weaken A.val) (firstVariable Γ.size), ?_⟩
  change HasTerm (extend (sumType A B)).written _ (A.val.substitute (Substitution.projection Γ.size))
  rw [substitute_projection]
  exact typed

private theorem firstReduction (A : TypeAt Γ) (B : TypeAt (extend A)) {a b : Term Γ.size}
    (left : HasTerm Γ.written a A.val) (right : HasTerm Γ.written b (B.val.substitute (Substitution.termSection a))) :
    TermEquality Γ.written ((first A B).val.substitute (Substitution.termSection (HoTTRaw.pair A.val B.val a b))) a A.val := by
  have red := HoTTSequent.sigmaHead_principalCut Γ.formed A.property B.property
    (A.property.weaken (sumType A B).property) (firstBranch A B) left right
  have reads : (firstVariable Γ.size).substitute (sumArguments a b) = a := rfl
  rw [reads, HoTTRaw.weaken_termSection] at red
  exact red.equality

private def argument (A : TypeAt Γ) (B : TypeAt (extend A)) : Hom (extend (sumType A B)) (extend A) :=
  pair A (project (sumType A B)) (first A B)

private def firstMember (A : TypeAt Γ) (B : TypeAt (extend A)) : TermAt (pullType A (oldBase A B)) :=
  member A (project B)

private def secondMember (A : TypeAt Γ) (B : TypeAt (extend A)) : TermAt (pullType B (project B)) := by
  refine ⟨newest (Γ.size+1), ?_⟩
  change HasTerm (extend B).written _ (B.val.substitute (Substitution.projection (Γ.size+1)))
  rw [substitute_projection]
  exact .var 0 (extend B).formed

private theorem pairArgument (A : TypeAt Γ) (B : TypeAt (extend A)) : pair A (oldBase A B) (firstMember A B) = project B :=
  member_pair A (project B)

def pack (A : TypeAt Γ) (B : TypeAt (extend A)) : Hom (extend B) (extend (sumType A B)) := by
  let old := oldBase A B
  let genericPair := pair A old (firstMember A B)
  let current := secondMember A B
  have previous := old.property.lift (extend B).formed A.property
  have bTyped : HasTerm (extend B).written current.val
      ((B.val.substitute old.val.lift).substitute (Substitution.termSection (firstMember A B).val)) := by
    have same := HoTTSequent.lift_termSection old.val (firstMember A B).val
    rw [Expr.substitute_comp, same]
    change HasTerm (extend B).written current.val (pullType B genericPair).val
    exact (congrArg (fun map => (pullType B map).val) (pairArgument A B).symm) ▸ current.property
  have term := HasTerm.pair (A.property.substitute old.property) (B.property.substitute previous) (firstMember A B).property bTyped
  refine pair (sumType A B) old ⟨HoTTRaw.pair (A.val.substitute old.val) (B.val.substitute old.val.lift)
    (firstMember A B).val current.val, ?_⟩
  change HasTerm (extend B).written
    (HoTTRaw.pair (A.val.substitute old.val) (B.val.substitute old.val.lift) (firstMember A B).val current.val)
    ((HoTTRaw.sigma A.val B.val).substitute old.val)
  rw [HoTTRaw.substitute_sigma]
  exact term

theorem pack_raw (A : TypeAt Γ) (B : TypeAt (extend A)) : (pack A B).val = sumBranchMap A.val B.val := rfl

private theorem firstOnPack (A : TypeAt Γ) (B : TypeAt (extend A)) :
    TermEquality (extend B).written ((first A B).val.substitute (pack A B).val)
      (firstMember A B).val (pullType A (oldBase A B)).val := by
  let old := oldBase A B
  let a := firstMember A B
  let b := secondMember A B
  let base := extend B
  have bRead : HasTerm base.written b.val ((B.val.substitute old.val.lift).substitute (Substitution.termSection a.val)) := by
    rw [Expr.substitute_comp, HoTTSequent.lift_termSection]
    change HasTerm base.written b.val (pullType B (pair A old a)).val
    exact (congrArg (fun map => (pullType B map).val) (pairArgument A B).symm) ▸ b.property
  let pairTerm := HoTTRaw.pair (A.val.substitute old.val) (B.val.substitute old.val.lift) a.val b.val
  have read : (first A B).val.substitute (pack A B).val =
      (first (pullType A old) (pullType B (liftDisplay A old))).val.substitute (Substitution.termSection pairTerm) := by
    change (sigmaHeadTerm A.val B.val (weaken A.val) (firstVariable Γ.size)).substitute (old.val.snoc pairTerm) = _
    rw [← HoTTSequent.lift_termSection, ← Expr.substitute_comp, sigmaHead_exchange, HoTTRaw.weaken_lift]
    rfl
  exact read.symm ▸ firstReduction (pullType A old) (pullType B (liftDisplay A old)) a.property bRead

def second (A : TypeAt Γ) (B : TypeAt (extend A)) : TermAt (pullType B (argument A B)) := by
  let motive := pullType B (argument A B)
  let changed := thenDo (pack A B) (argument A B)
  have older : CoordinatesEqual (thenDo changed (project A)) (oldBase A B) :=
    fun i => .refl (coordinate_typed (oldBase A B) i)
  have same : CoordinatesEqual changed (project B) := CoordinatesEqual.extension_ext A older (firstOnPack A B)
  have fibreRead : TypeEquality (extend B).written (motive.val.substitute (sumBranchMap A.val B.val)) (pullType B (project B)).val := by
    rw [← pack_raw A B]
    exact (Expr.substitute_comp (argument A B).val (pack A B).val B.val).symm ▸ same.typeEquality B
  have branch : HasTerm (extend B).written (newest (Γ.size+1)) (motive.val.substitute (sumBranchMap A.val B.val)) :=
    (secondMember A B).property.convert fibreRead.symm
  let head := sigmaHead Γ.formed A.property B.property motive.property branch
  exact ⟨sigmaHeadTerm A.val B.val motive.val (newest (Γ.size+1)), head.checked⟩

def unpack (A : TypeAt Γ) (B : TypeAt (extend A)) : Hom (extend (sumType A B)) (extend B) :=
  pair B (argument A B) (second A B)

theorem pack_over (A : TypeAt Γ) (B : TypeAt (extend A)) :
    thenDo (pack A B) (project (sumType A B)) = oldBase A B := rfl

theorem unpack_over (A : TypeAt Γ) (B : TypeAt (extend A)) :
    thenDo (unpack A B) (oldBase A B) = project (sumType A B) := rfl

theorem split (A : TypeAt Γ) (B : TypeAt (extend A)) :
    comp (classOf (pack A B)) (classOf (unpack A B)) = category.id (extend B) := by
  apply class_eq_iff.mpr
  let combined := thenDo (pack A B) (unpack A B)
  let previous := thenDo (pack A B) (argument A B)
  have prior : CoordinatesEqual previous (project B) :=
    CoordinatesEqual.extension_ext A (fun i => .refl (coordinate_typed (oldBase A B) i)) (firstOnPack A B)
  have base : CoordinatesEqual (thenDo combined (project B)) (thenDo (identity (extend B)) (project B)) := prior
  have comparative : TypeEquality (extend B).written (pullType B previous).val (pullType B (project B)).val := prior.typeEquality B
  have original : HasTerm (extend B).written ((second A B).val.substitute (pack A B).val) (pullType B previous).val :=
    Eq.mp (congrArg (HasTerm (extend B).written ((second A B).val.substitute (pack A B).val))
      (Expr.substitute_comp (argument A B).val (pack A B).val B.val))
      ((second A B).property.substitute (pack A B).property)
  have latest : TermEquality (extend B).written ((second A B).val.substitute (pack A B).val) (secondMember A B).val
      (pullType B previous).val := by
    refine .beta ?_ original ((secondMember A B).property.convert comparative.symm)
    let old := oldBase A B
    let pairTerm := HoTTRaw.pair (A.val.substitute old.val) (B.val.substitute old.val.lift) (firstMember A B).val (secondMember A B).val
    change HoTTJudgments.PrincipalBeta ((sigmaHeadTerm A.val B.val (pullType B (argument A B)).val
      (newest (Γ.size+1))).substitute (old.val.snoc pairTerm)) (secondMember A B).val
    rw [← HoTTSequent.lift_termSection, ← Expr.substitute_comp, sigmaHead_exchange, sigmaHead_cut_term]
    exact .sigma _ _ _ (newest (Γ.size+3)) _ _
  exact CoordinatesEqual.extension_ext B base latest

/-- The actual first projection reindexes with the original family and
    dependent codomain. -/
theorem first_substitute (A : TypeAt Γ) (B : TypeAt (extend A)) (f : Hom X Γ) :
    (first A B).val.substitute f.val.lift = (first (pullType A f) (pullType B (liftDisplay A f))).val := by
  change (sigmaHeadTerm A.val B.val (weaken A.val) (firstVariable Γ.size)).substitute f.val.lift =
    sigmaHeadTerm (A.val.substitute f.val) (B.val.substitute f.val.lift) (weaken (A.val.substitute f.val)) (firstVariable X.size)
  rw [sigmaHead_exchange, HoTTRaw.weaken_lift]
  rfl

private theorem argument_exchange (A : TypeAt Γ) (B : TypeAt (extend A)) (f : Hom X Γ) :
    f.val.lift.thenDo (argument (pullType A f) (pullType B (liftDisplay A f))).val =
      (argument A B).val.thenDo f.val.lift := by
  funext address
  refine Fin.cases ?_ (fun i => ?_) address
  · exact (first_substitute A B f).symm
  · change (weaken (f.val i)).substitute ((Substitution.projection X.size).snoc
      (first (pullType A f) (pullType B (liftDisplay A f))).val) = weaken (f.val i)
    rw [weaken_snoc, substitute_projection]

/-- The motive of the actual second projection moves with the first
    projection. Both beta projections therefore commute with reindexing. -/
theorem second_substitute (A : TypeAt Γ) (B : TypeAt (extend A)) (f : Hom X Γ) :
    (second A B).val.substitute f.val.lift = (second (pullType A f) (pullType B (liftDisplay A f))).val := by
  let source := argument A B
  let target := argument (pullType A f) (pullType B (liftDisplay A f))
  have motive : ((B.val.substitute source.val).substitute f.val.lift) = (B.val.substitute f.val.lift).substitute target.val :=
    (Expr.substitute_comp source.val f.val.lift B.val).trans
      ((congrArg (fun map => B.val.substitute map) (argument_exchange A B f).symm).trans
        (Expr.substitute_comp f.val.lift target.val B.val).symm)
  change (sigmaHeadTerm A.val B.val (B.val.substitute source.val) (newest (Γ.size+1))).substitute f.val.lift =
    sigmaHeadTerm (A.val.substitute f.val) (B.val.substitute f.val.lift) ((B.val.substitute f.val.lift).substitute target.val)
      (newest (X.size+1))
  rw [sigmaHead_exchange, motive]
  rfl

theorem pack_exchange (A : TypeAt Γ) (B : TypeAt (extend A)) (f : Hom X Γ) :
    f.val.lift.thenDo (pack (pullType A f) (pullType B (liftDisplay A f))).val = (pack A B).val.thenDo (f.val.under 2) := by
  rw [pack_raw, pack_raw]
  exact HoTTSequent.sumBranchMap_exchange A.val B.val f.val

theorem unpack_exchange (A : TypeAt Γ) (B : TypeAt (extend A)) (f : Hom X Γ) :
    (f.val.under 2).thenDo (unpack (pullType A f) (pullType B (liftDisplay A f))).val = (unpack A B).val.thenDo f.val.lift := by
  let targetA := pullType A f
  let targetB := pullType B (liftDisplay A f)
  let target := argument targetA targetB
  funext address
  refine Fin.cases (second_substitute A B f).symm (fun prior => ?_) address
  change (weaken (f.val.lift prior)).substitute (target.val.snoc (second targetA targetB).val) =
    ((argument A B).val prior).substitute f.val.lift
  rw [weaken_snoc]
  exact congrFun (argument_exchange A B f) prior

end SyntacticCwF.HoTTComprehension.Judgmental.SigmaSplit
