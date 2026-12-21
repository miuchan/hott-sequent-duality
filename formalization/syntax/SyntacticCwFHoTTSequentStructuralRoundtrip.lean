import SyntacticCwFHoTTSequentStructuralReverse

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub)
open RawBinders (Expr Substitution)

section Compiler

variable {n m : Nat} {Γ : Context n} {Δ : Context m}

/-- Compiling a literal relabelling of a term tree relabels its sequent tree. -/
theorem TermDerivation.compile_relabel {a b : Term n} {A B : Ty n} (term : a = b) (type : A = B)
    (tree : TermDerivation Γ a A) : (tree.relabel term type).compile = tree.compile.relabel term type := by
  cases term
  cases type
  rfl

theorem TermTuple.compile_relabel {f g : Sub n m} (read : f = g) (tuple : TermTuple Γ Δ f) :
    (tuple.relabel read).compile = tuple.compile.relabel read := by
  cases read
  rfl

theorem TermTuple.compile_termSection {A : Ty n} {a : Term n} (base : WellFormed Γ) (type : Formed Γ A)
    (tree : TermDerivation Γ a A) :
    (TermTuple.termSection base type tree).compile = SubstitutionProof.termSection base type tree.compile := by
  unfold TermTuple.termSection SubstitutionProof.termSection
  change SubstitutionProof.pair type (.identity base) ((tree.relabel rfl (Expr.substitute_identity A).symm).compile) = _
  rw [TermDerivation.compile_relabel]


theorem principalVariable_compile {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
    (principalVariable base type).compile = lastProof base type := by
  let q : TermDerivation (Γ.snoc A) (newest n) (weaken A) := .var 0 (.snoc base type)
  exact TermDerivation.compile_relabel rfl (substitute_projection A).symm q

theorem TermTuple.compile_lift {A : Ty n} {map : Sub n m} (tuple : TermTuple Γ Δ map)
    (target : WellFormed Δ) (type : Formed Γ A) :
    (tuple.lift target type).compile = tuple.compile.lift target type := by
  let B := A.substitute map
  let BAt : Formed Δ B := type.substitute tuple.typed
  let earlier : TermTuple Γ (Δ.snoc B) (map.thenDo (projection m)) := .compose tuple (.project BAt)
  let q : TermDerivation (Δ.snoc B) (newest m) (weaken B) := .var 0 (.snoc target BAt)
  have reads : A.substitute (map.thenDo (projection m)) = weaken B :=
    (Expr.substitute_comp map (projection m) A).symm.trans (substitute_projection B)
  let paired := TermTuple.pair type earlier (q.relabel rfl reads.symm)
  have same : (map.thenDo (projection m)).snoc (newest m) = map.lift := by
    funext address
    exact Fin.cases rfl (fun earlier => substitute_projection (map earlier)) address
  change (paired.relabel same).compile = _
  rw [TermTuple.compile_relabel]
  change (SubstitutionProof.pair type earlier.compile (q.relabel rfl reads.symm).compile).relabel same = _
  rw [TermDerivation.compile_relabel]
  rfl

end Compiler

abbrev Proof.recompile {n : Nat} {Γ : Context n} {a : Term n} {A : Ty n} (tree : Proof Γ a A) : Proof Γ a A :=
  tree.toTermDerivation.compile

abbrev SubstitutionProof.recompile {n m : Nat} {Γ : Context n} {Δ : Context m} {map : Sub n m}
    (tuple : SubstitutionProof Γ Δ map) : SubstitutionProof Γ Δ map := tuple.toTermTuple.compile

section CutAndContinuation

variable {n : Nat} {Γ : Context n}

/-- A section cut roundtrips structurally to the section cut of the two
    recompiled premises, even when they contain primitive heads. -/
theorem recompile_cut {A : Ty n} {B : Ty (n+1)} {h : Term (n+1)} {a : Term n}
    (base : WellFormed Γ) (type : Formed Γ A) (head : Proof (Γ.snoc A) h B) (value : Proof Γ a A) :
    StructuralProofEq ((Proof.cut base type head value).recompile) (.cut base type head.recompile value.recompile) := by
  change StructuralProofEq (head.recompile.substitute (TermTuple.termSection base type value.toTermDerivation).compile) _
  rw [TermTuple.compile_termSection]
  exact (StructuralProofEq.expand (.cut base type head.recompile value.recompile)).symm

/-- The reverse compiler of a continuation reconstructs its original
    section substitution using the recompiled head and body. -/
theorem recompile_continuation {R : Ty n} {K : Ty (n+1)} {h : Term n} {body : Term (n+1)}
    (base : WellFormed Γ) (type : Formed Γ R) (head : Proof Γ h R) (branch : Proof (Γ.snoc R) body K) :
    StructuralProofEq ((Proof.continuation base type head branch).recompile)
      (.continuation base type head.recompile branch.recompile) := by
  change StructuralProofEq (branch.recompile.substitute (TermTuple.termSection base type head.toTermDerivation).compile) _
  rw [TermTuple.compile_termSection]
  exact (StructuralProofEq.expand (.continuation base type head.recompile branch.recompile)).symm

end CutAndContinuation
section PrincipalHeads

variable {n : Nat} {Γ : Context n}

/-- Reading a product head and compiling its lexical application back
    recovers the original head by projection exchange and head η. -/
theorem recompile_piHead_ofTerm {A : Ty n} {B : Ty (n+1)} {a : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (argument : TermDerivation Γ a A) :
    StructuralProofEq (TermDerivation.readPiHead base domain codomain argument).compile
      (.piHead base domain codomain argument.compile) := by
  let PAt := Formed.pi domain codomain
  let extended := WellFormed.snoc base PAt
  let p := projection n
  let tuple : TermTuple Γ (Γ.snoc (HoTTRaw.pi A B)) p := .project PAt
  let map := tuple.compile
  let AAt := domain.substitute tuple.typed
  let BAt := codomain.substitute (tuple.lift extended domain).typed
  have principalRead := piPrincipal_substitute p A B
  let function := (principalVariable base PAt).relabel rfl principalRead
  let work := TermDerivation.apply AAt BAt function (argument.substitute tuple)
  have result : (B.substitute p.lift).substitute (Substitution.termSection (a.substitute p)) = piHeadResult B a := by
    rw [Expr.substitute_comp, lift_termSection]
    rfl
  change StructuralProofEq (work.relabel rfl result).compile _
  rw [TermDerivation.compile_relabel]
  change StructuralProofEq ((Proof.productEliminate extended AAt BAt function.compile (argument.compile.substitute map)).relabel rfl result) _
  unfold function
  rw [TermDerivation.compile_relabel, principalVariable_compile]
  unfold Proof.productEliminate
  rw [Proof.relabel_trans]
  exact exchanged_head_cut base PAt (.piHead base domain codomain argument.compile) (.pi AAt BAt)
    principalRead (piHead_exchange p A B a) (piHead_result_exchange p B a)
    (Proof.reindexPiHead extended domain codomain argument.compile map)
    (.piHead_exchange base extended domain codomain argument.compile map) _ _

/-- The lexical sum eliminator compiles back to the original head, with
    exchange of its actual two-variable branch and one-variable motive. -/
theorem recompile_sigmaHead_ofTerm {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B))) :
    StructuralProofEq (TermDerivation.readSigmaHead base domain codomain motive method).compile
      (.sigmaHead base domain codomain motive method.compile) := by
  let P := HoTTRaw.sigma A B
  let PAt : Formed Γ P := .sigma domain codomain
  let extended := WellFormed.snoc base PAt
  let p := projection n
  let tuple : TermTuple Γ (Γ.snoc P) p := .project PAt
  let map := tuple.compile
  let AAt := domain.substitute tuple.typed
  let domainLift := tuple.lift extended domain
  let BAt := codomain.substitute domainLift.typed
  have Preads := sigmaPrincipal_substitute p A B
  have CAt : Formed ((Γ.snoc P).snoc (HoTTRaw.sigma (A.substitute p) (B.substitute p.lift))) (C.substitute p.lift) := by
    rw [← Preads]
    exact motive.substitute (tuple.lift extended PAt).typed
  let branchTuple := domainLift.lift (.snoc extended AAt) codomain
  have branchRead : (C.substitute (sumBranchMap A B)).substitute p.lift.lift =
      (C.substitute p.lift).substitute (sumBranchMap (A.substitute p) (B.substitute p.lift)) := by
    change (C.substitute (sumBranchMap A B)).substitute (p.under 2) = _
    rw [Expr.substitute_comp, Expr.substitute_comp, sumBranchMap_exchange A B p]
  let body := (method.substitute branchTuple).relabel rfl branchRead
  let principal := (principalVariable base PAt).relabel rfl Preads
  let work := TermDerivation.sigmaElim AAt BAt CAt body principal
  have result := projectionSection_read C
  change StructuralProofEq (work.relabel rfl result).compile _
  rw [TermDerivation.compile_relabel]
  change StructuralProofEq ((Proof.sumEliminate extended AAt BAt CAt body.compile principal.compile).relabel rfl result) _
  have bodyRead : body.compile =
      (method.compile.substitute ((map.lift extended domain).lift (.snoc extended AAt) codomain)).relabel rfl branchRead := by
    unfold body
    rw [TermDerivation.compile_relabel]
    change (method.compile.substitute branchTuple.compile).relabel rfl branchRead = _
    unfold branchTuple domainLift
    rw [TermTuple.compile_lift, TermTuple.compile_lift]
  unfold principal
  rw [bodyRead, TermDerivation.compile_relabel, principalVariable_compile]
  unfold Proof.sumEliminate
  rw [Proof.relabel_trans]
  exact exchanged_head_cut base PAt (.sigmaHead base domain codomain motive method.compile) (.sigma AAt BAt)
    Preads (sigmaHead_exchange p A B C branch) rfl (Proof.reindexSigmaHead extended domain codomain motive method.compile map)
    (.sigmaHead_exchange base extended domain codomain motive method.compile map) _ _

/-- Reading and recompiling the identity head recovers the corresponding
    sequent rule by its checked diagonal and endpoint head exchange. -/
theorem recompile_jHead_ofTerm {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b : Term n}
    (base : WellFormed Γ) (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : TermDerivation Γ a A) (next : TermDerivation Γ b A) :
    StructuralProofEq (TermDerivation.readJHead base type motive method first next).compile
      (.jHead base type motive method.compile first.compile next.compile) := by
  let P := HoTTRaw.identity A a b
  let PAt : Formed Γ P := .identity type first.typed next.typed
  let extended := WellFormed.snoc base PAt
  let p := projection n
  let tuple : TermTuple Γ (Γ.snoc P) p := .project PAt
  let map := tuple.compile
  let AAt := type.substitute tuple.typed
  let CAt := motive.substitute (identityContext_lift base extended type tuple.typed)
  have branchRead : (C.substitute (HoTTRaw.identityDiagonal A)).substitute p.lift =
      (C.substitute (p.under 3)).substitute (HoTTRaw.identityDiagonal (A.substitute p)) := by
    rw [Expr.substitute_comp, Expr.substitute_comp, HoTTRaw.identityDiagonal_exchange]
  let body := (method.substitute (tuple.lift extended type)).relabel rfl branchRead
  let Preads := substitute_identityType A a b p
  let path := (principalVariable base PAt).relabel rfl Preads
  let work := TermDerivation.j AAt CAt body (first.substitute tuple) (next.substitute tuple) path
  have result : (C.substitute (p.under 3)).substitute
      (identityArguments (a.substitute p) (b.substitute p) (newest n)) = C.substitute (HoTTRaw.identityEndpoints a b) := by
    rw [Expr.substitute_comp, identityHead_arguments]
  change StructuralProofEq (work.relabel rfl result).compile _
  rw [TermDerivation.compile_relabel]
  change StructuralProofEq ((Proof.identityEliminate extended AAt CAt body.compile (first.compile.substitute map)
    (next.compile.substitute map) path.compile).relabel rfl result) _
  have bodyRead : body.compile = (method.compile.substitute (map.lift extended type)).relabel rfl branchRead := by
    unfold body
    rw [TermDerivation.compile_relabel]
    change (method.compile.substitute (tuple.lift extended type).compile).relabel rfl branchRead = _
    rw [TermTuple.compile_lift]
  unfold path
  rw [bodyRead, TermDerivation.compile_relabel, principalVariable_compile]
  unfold Proof.identityEliminate
  rw [Proof.relabel_trans]
  exact exchanged_head_cut base PAt (.jHead base type motive method.compile first.compile next.compile) (.identity AAt
    ((first.substitute tuple).typed) ((next.substitute tuple).typed)) Preads (jHead_exchange p A C branch a b)
    (jHead_result_exchange p C a b) (Proof.reindexJHead base extended type motive method.compile first.compile next.compile map)
    (.jHead_exchange base extended type motive method.compile first.compile next.compile map) _ _

end PrincipalHeads

mutual

/-- The intrinsic reverse and constructive compiler recover every typed
    sequent tree modulo the local structural congruence. The three head
    cases use their own typed exchange and the derived principal η law. -/
theorem Proof.roundtrip : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n}
    (tree : Proof Γ a A), StructuralProofEq tree.recompile tree
  | _, _, _, _, .var _ _ => .refl _
  | _, _, _, _, .lambda domain codomain branch => .lambda domain codomain (Proof.roundtrip branch)
  | _, _, _, _, .pair domain codomain first next =>
    .pair domain codomain (Proof.roundtrip first) (Proof.roundtrip next)
  | _, _, _, _, .refl type value => .reflTerm type (Proof.roundtrip value)
  | _, _, _, _, .piCode domain codomain => .piCode (Proof.roundtrip domain) (Proof.roundtrip codomain)
  | _, _, _, _, .sigmaCode domain codomain => .sigmaCode (Proof.roundtrip domain) (Proof.roundtrip codomain)
  | _, _, _, _, .identityCode code first next => .identityCode (Proof.roundtrip code) (Proof.roundtrip first) (Proof.roundtrip next)
  | _, _, _, _, .ua _ _ => .refl _
  | _, _, _, _, .piHead base domain codomain argument =>
    (recompile_piHead_ofTerm base domain codomain argument.toTermDerivation).trans
      (.piHead base domain codomain (Proof.roundtrip argument))
  | _, _, _, _, .sigmaHead base domain codomain motive branch =>
    (recompile_sigmaHead_ofTerm base domain codomain motive branch.toTermDerivation).trans
      (.sigmaHead base domain codomain motive (Proof.roundtrip branch))
  | _, _, _, _, .jHead base type motive branch first next =>
    (recompile_jHead_ofTerm base type motive branch.toTermDerivation first.toTermDerivation next.toTermDerivation).trans
      (.jHead base type motive (Proof.roundtrip branch) (Proof.roundtrip first) (Proof.roundtrip next))
  | _, _, _, _, .substitute body map => .substitute (Proof.roundtrip body) (SubstitutionProof.roundtrip map)
  | _, _, _, _, .convert original conversion => .convert conversion (Proof.roundtrip original)
  | _, _, _, _, .cut base type head value =>
    (recompile_cut base type head value).trans (.cut base type (Proof.roundtrip head) (Proof.roundtrip value))
  | _, _, _, _, .continuation base type head body =>
    (recompile_continuation base type head body).trans
      (.continuation base type (Proof.roundtrip head) (Proof.roundtrip body))
termination_by structural _ _ _ _ tree => tree

/-- The structural tuple roundtrip recursively recovers every dependent
    component term and the original composition tree. -/
theorem SubstitutionProof.roundtrip : ∀ {n m} {Γ : Context n} {Δ : Context m} {map : Sub n m}
    (tuple : SubstitutionProof Γ Δ map), StructuralTupleEq tuple.recompile tuple
  | _, _, _, _, _, .identity _ => .refl _
  | _, _, _, _, _, .project _ => .refl _
  | _, _, _, _, _, .empty _ => .refl _
  | _, _, _, _, _, .compose first next => .compose (SubstitutionProof.roundtrip first) (SubstitutionProof.roundtrip next)
  | _, _, _, _, _, .pair type earlier term => .pair type (SubstitutionProof.roundtrip earlier) (Proof.roundtrip term)
termination_by structural _ _ _ _ _ tuple => tuple

end

end SyntacticCwF.HoTTSequent
