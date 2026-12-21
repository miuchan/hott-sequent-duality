import SyntacticCwFHoTTJudgmentalProducts
import SyntacticCwFHoTTJudgmentalSigmaSplit

namespace SyntacticCwF.HoTTComprehension.Judgmental.Sums

open HoTTJudgments (HasTerm TermEquality TypeEquality TypedSubstitution sumArguments sumBranchMap newest)
open HoTTSequent (sigmaHead sigmaHeadTerm sigmaHead_exchange sigmaHead_cut_term lift_termSection)
open HoTTRaw (Term Ty)
open RawBinders (Expr Substitution)

variable {Γ Δ : TelescopeContext}

/-- A dependent sum of the actual written representatives. -/
noncomputable def written (A : Family Γ) (B : Family (extension A)) : TypeAt Γ :=
  SigmaSplit.sumType (familyRepresentative A) (familyRepresentative B)

noncomputable def form (A : Family Γ) (B : Family (extension A)) : Family Γ := familyClass (written A B)

noncomputable def intoRepresentative (A : Family Γ) (B : Family (extension A)) :
    Hom (extend (written A B)) (extension (form A B)) :=
  convertExtension (familyClass_eq_iff.mp (familyClass_representative (form A B)).symm)

noncomputable def outOfRepresentative (A : Family Γ) (B : Family (extension A)) :
    Hom (extension (form A B)) (extend (written A B)) :=
  convertExtension (familyClass_eq_iff.mp (familyClass_representative (form A B)))

/-- Name a pair by the original two-declaration extension. -/
noncomputable def pack (A : Family Γ) (B : Family (extension A)) : Arrow (extension B) (extension (form A B)) :=
  classOf (thenDo (SigmaSplit.pack (familyRepresentative A) (familyRepresentative B)) (intoRepresentative A B))

noncomputable def unpack (A : Family Γ) (B : Family (extension A)) : Arrow (extension (form A B)) (extension B) :=
  classOf (thenDo (outOfRepresentative A B) (SigmaSplit.unpack (familyRepresentative A) (familyRepresentative B)))

theorem pack_over (A : Family Γ) (B : Family (extension A)) :
    comp (pack A B) (projection (form A B)) = comp (projection B) (projection A) := by
  let p := SigmaSplit.pack (familyRepresentative A) (familyRepresentative B)
  have compare : thenDo (intoRepresentative A B) (project (familyRepresentative (form A B))) = project (written A B) := rfl
  exact congrArg classOf ((contexts.assoc p (intoRepresentative A B) (project (familyRepresentative (form A B)))).trans
    ((congrArg (thenDo p) compare).trans (SigmaSplit.pack_over (familyRepresentative A) (familyRepresentative B))))

theorem split (A : Family Γ) (B : Family (extension A)) : comp (pack A B) (unpack A B) = category.id (extension B) := by
  let a := familyRepresentative A
  let b := familyRepresentative B
  let first := classOf (SigmaSplit.pack a b)
  let next := classOf (SigmaSplit.unpack a b)
  let into := classOf (intoRepresentative A B)
  let out := classOf (outOfRepresentative A B)
  have changeBack : comp into out = category.id (extend (written A B)) := rfl
  change comp (comp first into) (comp out next) = _
  calc
    _ = comp first (comp into (comp out next)) := category.assoc first into (comp out next)
    _ = comp first (comp (comp into out) next) := congrArg (comp first) (category.assoc into out next).symm
    _ = comp first (comp (category.id _) next) := congrArg (fun arrow => comp first (comp arrow next)) changeBack
    _ = comp first next := congrArg (comp first) (category.id_then next)
    _ = _ := SigmaSplit.split a b

/-- Formation commutes strictly with reindexing. Both codomains are
    compared in the converted newest declaration. -/
theorem pull_form (A : Family Γ) (B : Family (extension A)) (f : Arrow Δ Γ) :
    pullFamily (form A B) f = form (pullFamily A f) (pullFamily B (comprehension.lift A f)) := by
  let F := pullFamily A f
  let G : Family (extension F) := pullFamily B (comprehension.lift A f)
  let old := familyRepresentative A
  let lift := liftDisplay old (representative f)
  have equation : TypeEquality Δ.written (written F G).val (pullType (written A B) (representative f)).val := by
    change TypeEquality Δ.written (HoTTRaw.sigma (familyRepresentative F).val (familyRepresentative G).val)
      ((HoTTRaw.sigma old.val (familyRepresentative B).val).substitute (representative f).val)
    rw [HoTTRaw.substitute_sigma]
    exact .sigmaCongr (Products.pulledDeclaration A f) (Products.pulledCodomain A B f) (pullType (familyRepresentative B) lift).property
  have read : pullFamily (form A B) f = familyClass (pullType (written A B) (representative f)) := by
    change pullFamily (familyClass (written A B)) f = pullFamily (familyClass (written A B)) (classOf (representative f))
    rw [classOf_representative]
  exact read.trans (familyClass_eq_iff.mpr equation.symm)

private theorem head_at_pair_raw (A : TypeAt Γ) (B : TypeAt (extend A)) (C : TypeAt (extend (SigmaSplit.sumType A B)))
    (branch : Term (Γ.size+2)) :
    HoTTJudgments.PrincipalBeta ((sigmaHeadTerm A.val B.val C.val branch).substitute (SigmaSplit.pack A B).val) branch := by
  let old := (SigmaSplit.oldBase A B).val
  let first : Term (Γ.size+2) := .var (0 : Fin (Γ.size+1)).succ
  let next : Term (Γ.size+2) := newest (Γ.size+1)
  let pairTerm := HoTTRaw.pair (A.val.substitute old) (B.val.substitute old.lift) first next
  have packed : (SigmaSplit.pack A B).val = old.snoc pairTerm := SigmaSplit.pack_raw A B
  have returns : (old.under 2).thenDo (sumArguments first next) = Expr.var := by
    funext address
    exact Fin.cases rfl (fun prior => Fin.cases rfl (fun _ => rfl) prior) address
  have restore : (branch.substitute (old.under 2)).substitute (sumArguments first next) = branch := by
    rw [Expr.substitute_comp, returns, Expr.substitute_identity]
  rw [packed, ← lift_termSection, ← Expr.substitute_comp, sigmaHead_exchange, sigmaHead_cut_term]
  have step := HoTTJudgments.PrincipalBeta.sigma (A.val.substitute old) (B.val.substitute old.lift)
    (C.val.substitute old.lift) (branch.substitute (old.under 2)) first next
  rw [restore] at step
  exact step

/-- A genuinely dependent sum branch is typed in the original two-member
    context using the chosen motive and the actual pair substitution. -/
private noncomputable def motive (A : Family Γ) (B : Family (extension A)) (C : Family (extension (form A B))) :
    TypeAt (extend (written A B)) := pullType (familyRepresentative C) (intoRepresentative A B)

private theorem methodFamily (A : Family Γ) (B : Family (extension A)) (C : Family (extension (form A B))) :
    pullFamily C (pack A B) = familyClass (pullType (motive A B C) (SigmaSplit.pack (familyRepresentative A) (familyRepresentative B))) := by
  change pullFamily C (comp (classOf (SigmaSplit.pack (familyRepresentative A) (familyRepresentative B)))
    (classOf (intoRepresentative A B))) = _
  rw [← pullFamily_comp]
  exact congrArg (fun G => pullFamily G (classOf (SigmaSplit.pack (familyRepresentative A) (familyRepresentative B))))
    (congrArg (fun G => pullFamily G (classOf (intoRepresentative A B))) (familyClass_representative C).symm)

private noncomputable def writtenMethod (A : Family Γ) (B : Family (extension A)) (C : Family (extension (form A B)))
    (branch : Member (pullFamily C (pack A B))) : TermAt (pullType (motive A B C) (SigmaSplit.pack (familyRepresentative A) (familyRepresentative B))) :=
  memberAt _ branch.val (branch.property.trans (methodFamily A B C))

private noncomputable def writtenHead (A : Family Γ) (B : Family (extension A)) (C : Family (extension (form A B)))
    (branch : Member (pullFamily C (pack A B))) : TermAt (motive A B C) := by
  let method := writtenMethod A B C branch
  have typed := method.property
  change HasTerm (extension B).written method.val
    ((motive A B C).val.substitute (SigmaSplit.pack (familyRepresentative A) (familyRepresentative B)).val) at typed
  rw [SigmaSplit.pack_raw] at typed
  let head := sigmaHead Γ.formed (familyRepresentative A).property (familyRepresentative B).property
    (motive A B C).property typed
  exact ⟨sigmaHeadTerm (familyRepresentative A).val (familyRepresentative B).val (motive A B C).val method.val, head.checked⟩

private theorem headInChosenContext (A : Family Γ) (B : Family (extension A)) (C : Family (extension (form A B)))
    (branch : Member (pullFamily C (pack A B))) :
    HasTerm (extension (form A B)).written (writtenHead A B C branch).val (familyRepresentative C).val := by
  let origin := familyRepresentative C
  let head := writtenHead A B C branch
  have converted := head.property.substitute (outOfRepresentative A B).property
  change HasTerm (extension (form A B)).written (head.val.substitute Expr.var) ((origin.val.substitute Expr.var).substitute Expr.var) at converted
  rw [Expr.substitute_identity, Expr.substitute_identity, Expr.substitute_identity] at converted
  exact converted

/-- Induction into an arbitrary family of the genuine sum context. -/
noncomputable def eliminate (A : Family Γ) (B : Family (extension A)) (C : Family (extension (form A B)))
    (branch : Member (pullFamily C (pack A B))) : Member C :=
  ⟨judgmentClass ⟨familyRepresentative C, ⟨(writtenHead A B C branch).val, headInChosenContext A B C branch⟩⟩,
    familyClass_representative C⟩

/-- The eliminator computes at the actual generic pair, with the result in
    the reindexed motive. All representatives denote the original branch class. -/
theorem beta (A : Family Γ) (B : Family (extension A)) (C : Family (extension (form A B)))
    (branch : Member (pullFamily C (pack A B))) : pullMember (pack A B) (eliminate A B C branch) = branch := by
  let a := familyRepresentative A
  let b := familyRepresentative B
  let rawPack := SigmaSplit.pack a b
  let wrapped := thenDo rawPack (intoRepresentative A B)
  let origin := familyRepresentative C
  let method := writtenMethod A B C branch
  let head := writtenHead A B C branch
  let elimination := eliminate A B C branch
  have wrappedRaw : wrapped.val = rawPack.val := rfl
  have keepsType : (pullType origin wrapped).val = (pullType (motive A B C) rawPack).val := by
    change origin.val.substitute wrapped.val = (origin.val.substitute Expr.var).substitute rawPack.val
    rw [wrappedRaw, Expr.substitute_identity]
  have original : (pullMember (pack A B) elimination).val =
      judgmentClass ⟨pullType origin wrapped, pullTerm wrapped ⟨head.val, headInChosenContext A B C branch⟩⟩ := rfl
  have computation : TermEquality (extension B).written (head.val.substitute wrapped.val) method.val (pullType origin wrapped).val := by
    have reduced : HoTTJudgments.PrincipalBeta (head.val.substitute wrapped.val) method.val := by
      rw [wrappedRaw]
      exact head_at_pair_raw a b (motive A B C) method.val
    refine .beta reduced ((headInChosenContext A B C branch).substitute wrapped.property) ?_
    exact keepsType.symm ▸ method.property
  apply Subtype.ext
  exact original.trans ((judgmentClass_eq_iff.mpr ⟨keepsType ▸ .refl (pullType origin wrapped).property, computation⟩).trans
    (memberAt_reads _ branch.val (branch.property.trans (methodFamily A B C))))

end SyntacticCwF.HoTTComprehension.Judgmental.Sums
