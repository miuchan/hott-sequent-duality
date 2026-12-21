import SyntacticCwFHoTTSequentStructuralTermLiftInverse

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)

variable {n : Nat} {Γ : Context n}

private theorem principal_section_ofRelabel {P : Ty n} {Q : Ty (n+1)} {a : Term n}
    (base : WellFormed Γ) (type : Formed Γ P) (value : TermDerivation Γ a P)
    (read : P.substitute (projection n) = Q) (restore : Q.substitute (Substitution.termSection a) = P) :
    TermStructuralEq
      ((((principalVariable base type).relabel rfl read).substitute (TermTuple.termSection base type value)).relabel rfl restore) value := by
  rw [TermDerivation.substitute_relabel, TermDerivation.relabel_trans]
  exact .newest_section base type value

private theorem TermDerivation.sigmaElim_relabel {A D : Ty n} {B C E F : Ty (n+1)} {branch after : Term (n+2)} {p q : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (newDomain : Formed Γ D) (newCodomain : Formed (Γ.snoc D) E) (newMotive : Formed (Γ.snoc (HoTTRaw.sigma D E)) F)
    (body : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (principal : TermDerivation Γ p (HoTTRaw.sigma A B))
    (sameA : A = D) (sameB : B = E) (sameC : C = F) (branchRead : branch = after) (principalRead : p = q)
    (contextRead : (Γ.snoc A).snoc B = (Γ.snoc D).snoc E)
    (branchType : C.substitute (sumBranchMap A B) = F.substitute (sumBranchMap D E))
    (principalType : HoTTRaw.sigma A B = HoTTRaw.sigma D E)
    (termRead : HoTTRaw.sigmaElim A B C branch p = HoTTRaw.sigmaElim D E F after q)
    (typeRead : C.substitute (Substitution.termSection p) = F.substitute (Substitution.termSection q)) :
    (TermDerivation.sigmaElim domain codomain motive body principal).relabel termRead typeRead =
      .sigmaElim newDomain newCodomain newMotive ((body.relabelContext contextRead).relabel branchRead branchType)
        (principal.relabel principalRead principalType) := by
  cases sameA
  cases sameB
  cases sameC
  cases branchRead
  cases principalRead
  rfl

/-- Cutting the reverse of the sum head returns the original lexical
    eliminator. Its branch returns through both actual component binders. -/
theorem readSigmaHead_term_roundtrip {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {v : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (value : TermDerivation Γ v (HoTTRaw.sigma A B)) :
    TermStructuralEq
      (((TermDerivation.readSigmaHead base domain codomain motive method).substitute
        (TermTuple.termSection base (.sigma domain codomain) value)).relabel (sigmaHead_cut_term A B C branch v) rfl)
      (.sigmaElim domain codomain motive method value) := by
  let P := HoTTRaw.sigma A B
  let PAt : Formed Γ P := .sigma domain codomain
  let extended := WellFormed.snoc base PAt
  let p := projection n
  let s := Substitution.termSection v
  let q := newest n
  let project : TermTuple Γ (Γ.snoc P) p := .project PAt
  let sectionProof := TermTuple.termSection base PAt value
  let retract := TupleRetraction.projectionSection base PAt value
  let afterA := retract.lift extended domain
  let A₁ := A.substitute p
  let B₁ := B.substitute p.lift
  let C₁ := C.substitute p.lift
  let AAt := domain.substitute project.typed
  let domainLift := project.lift extended domain
  let BAt := codomain.substitute domainLift.typed
  have CAt : Formed ((Γ.snoc P).snoc (HoTTRaw.sigma A₁ B₁)) C₁ := by
    rw [← sigmaPrincipal_substitute p A B]
    exact motive.substitute (project.lift extended PAt).typed
  let firstTuple := domainLift.lift (.snoc extended AAt) codomain
  have beforeRead : (C.substitute (sumBranchMap A B)).substitute p.lift.lift = C₁.substitute (sumBranchMap A₁ B₁) := by
    change (C.substitute (sumBranchMap A B)).substitute (p.under 2) = _
    rw [Expr.substitute_comp, Expr.substitute_comp, sumBranchMap_exchange A B p]
  let originalBranch := (method.substitute firstTuple).relabel rfl beforeRead
  let originalPrincipal := (principalVariable base PAt).relabel rfl (sigmaPrincipal_substitute p A B)
  let work := TermDerivation.sigmaElim AAt BAt CAt originalBranch originalPrincipal
  let A₂ := A₁.substitute s
  let B₂ := B₁.substitute s.lift
  let C₂ := C₁.substitute s.lift
  let domainReturn := sectionProof.lift base AAt
  let actualReturn := domainReturn.lift (.snoc base (AAt.substitute sectionProof.typed)) BAt
  have afterRead : (C₁.substitute (sumBranchMap A₁ B₁)).substitute s.lift.lift = C₂.substitute (sumBranchMap A₂ B₂) :=
    (Expr.substitute_comp (sumBranchMap A₁ B₁) s.lift.lift C₁).trans
      ((congrArg (fun map => C₁.substitute map) (sumBranchMap_exchange A₁ B₁ s).symm).trans
        (Expr.substitute_comp s.lift (sumBranchMap A₂ B₂) C₁).symm)
  let newBranch := (originalBranch.substitute actualReturn).relabel rfl afterRead
  let newPrincipal := (originalPrincipal.substitute sectionProof).relabel rfl (sigmaPrincipal_substitute s A₁ B₁)
  have aRead : A₂ = A := retract.liftedType A
  have bRead : B₂ = B := afterA.liftedType B
  have cRead : C₂ = C := afterA.liftedType C
  have branchTermRead : (branch.substitute p.lift.lift).substitute s.lift.lift = branch :=
    cancel_projection_under 2 branch v
  have contextRead : (Γ.snoc A₂).snoc B₂ = (Γ.snoc A).snoc B :=
    (congrArg (fun A => (Γ.snoc A).snoc B₂) aRead).trans (congrArg (Context.snoc (Γ.snoc A)) bRead)
  have branchTypeRead : C₂.substitute (sumBranchMap A₂ B₂) = C.substitute (sumBranchMap A B) := by rw [aRead, bRead, cRead]
  have principalTypeRead : HoTTRaw.sigma A₂ B₂ = P := by rw [aRead, bRead]
  have restoreTerm : HoTTRaw.sigmaElim A₂ B₂ C₂ ((branch.substitute p.lift.lift).substitute s.lift.lift) (q.substitute s) =
      HoTTRaw.sigmaElim A B C branch v := by
    rw [aRead, bRead, cRead, branchTermRead]
    rfl
  have current := HoTTRaw.substitute_sigmaElim s A₁ B₁ C₁ (branch.substitute p.lift.lift) q
  have currentType := productResult_substitute C₁ q s
  have restoreType : C₂.substitute (Substitution.termSection (q.substitute s)) = C.substitute (Substitution.termSection v) := by
    rw [cRead]
    rfl
  have afterBoth := afterA.lift (.snoc extended AAt) codomain
  have branchReturns : TermStructuralEq ((newBranch.relabelContext contextRead).relabel branchTermRead branchTypeRead) method := by
    unfold newBranch
    rw [TermDerivation.relabelContext_relabel, TermDerivation.relabel_trans]
    exact afterBoth.term_transported method beforeRead actualReturn contextRead
      (retract.liftedBack_twice extended domain codomain).symm branchTermRead (afterRead.trans branchTypeRead)
  have principalReturns : TermStructuralEq (newPrincipal.relabel rfl principalTypeRead) value := by
    unfold newPrincipal originalPrincipal
    rw [TermDerivation.relabel_trans]
    exact principal_section_ofRelabel base PAt value (sigmaPrincipal_substitute p A B)
      ((sigmaPrincipal_substitute s A₁ B₁).trans principalTypeRead)
  have A₂At := AAt.substitute sectionProof.typed
  have B₂At := BAt.substitute domainReturn.typed
  have C₂At : Formed (Γ.snoc (HoTTRaw.sigma A₂ B₂)) C₂ := by
    rw [← sigmaPrincipal_substitute s A₁ B₁]
    exact CAt.substitute (sectionProof.lift base (.sigma AAt BAt)).typed
  have moved := (TermStructuralEq.sigmaElim_substitute AAt BAt CAt originalBranch originalPrincipal base sectionProof).relabel
    restoreTerm restoreType
  have left := TermDerivation.relabel_trans current restoreTerm currentType restoreType (work.substitute sectionProof)
  have right := TermDerivation.sigmaElim_relabel A₂At B₂At C₂At domain codomain motive newBranch newPrincipal aRead bRead cRead
    branchTermRead rfl contextRead branchTypeRead principalTypeRead restoreTerm restoreType
  have recovered : TermStructuralEq
      ((work.substitute sectionProof).relabel (current.trans restoreTerm) (currentType.trans restoreType))
      (.sigmaElim domain codomain motive
        ((newBranch.relabelContext contextRead).relabel branchTermRead branchTypeRead) (newPrincipal.relabel rfl principalTypeRead)) :=
    left ▸ right ▸ moved
  have headResult := projectionSection_read C
  have headRead : HoTTRaw.sigmaElim A₁ B₁ C₁ (branch.substitute (p.under 2)) q = sigmaHeadTerm A B C branch := rfl
  have cutRead := sigmaHead_cut_term A B C branch v
  have commute := congrArg (fun term => term.relabel cutRead (rfl : C.substitute s = C.substitute s))
    (TermDerivation.substitute_relabel headRead headResult work sectionProof)
  have transports : (((work.relabel headRead headResult).substitute sectionProof).relabel cutRead
      (rfl : C.substitute s = C.substitute s)) =
      (work.substitute sectionProof).relabel ((HoTTRaw.substitute_sigmaElim s A₁ B₁ C₁ (branch.substitute (p.under 2)) q).trans restoreTerm)
        ((productResult_substitute C₁ q s).trans restoreType) :=
    commute.trans (TermDerivation.relabel_trans (congrArg (fun t => t.substitute s) headRead) cutRead
      (congrArg (fun t => t.substitute s) headResult) rfl (work.substitute sectionProof))
  change TermStructuralEq (((work.relabel headRead headResult).substitute sectionProof).relabel cutRead
    (rfl : C.substitute s = C.substitute s)) _
  rw [transports]
  exact recovered.trans (.sigmaElim domain codomain motive branchReturns principalReturns)

private theorem TermDerivation.j_relabel {A D : Ty n} {C E : Ty (n+3)} {branch after : Term (n+1)}
    {a b p aa bb pp : Term n} (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (newType : Formed Γ D) (newMotive : Formed (identityContext Γ D) E)
    (body : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : TermDerivation Γ a A) (next : TermDerivation Γ b A) (path : TermDerivation Γ p (HoTTRaw.identity A a b))
    (sameA : A = D) (sameC : C = E) (branchRead : branch = after) (firstRead : a = aa) (nextRead : b = bb) (pathRead : p = pp)
    (contextRead : Γ.snoc A = Γ.snoc D)
    (branchType : C.substitute (HoTTRaw.identityDiagonal A) = E.substitute (HoTTRaw.identityDiagonal D))
    (pathType : HoTTRaw.identity A a b = HoTTRaw.identity D aa bb)
    (termRead : HoTTRaw.j A C branch a b p = HoTTRaw.j D E after aa bb pp)
    (typeRead : C.substitute (identityArguments a b p) = E.substitute (identityArguments aa bb pp)) :
    (TermDerivation.j type motive body first next path).relabel termRead typeRead =
      .j newType newMotive ((body.relabelContext contextRead).relabel branchRead branchType)
        (first.relabel firstRead sameA) (next.relabel nextRead sameA) (path.relabel pathRead pathType) := by
  cases sameA
  cases sameC
  cases branchRead
  cases firstRead
  cases nextRead
  cases pathRead
  rfl

/-- Cutting the reverse of the identity head recovers the original
    lexical `J`, with its actual motive and its diagonal branch. -/
theorem readJHead_term_roundtrip {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b v : Term n}
    (base : WellFormed Γ) (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : TermDerivation Γ a A) (next : TermDerivation Γ b A) (value : TermDerivation Γ v (HoTTRaw.identity A a b)) :
    TermStructuralEq
      (((TermDerivation.readJHead base type motive method first next).substitute
        (TermTuple.termSection base (.identity type first.typed next.typed) value)).relabel
          (jHead_cut_term A C branch a b v) (jHead_cut_result C a b v))
      (.j type motive method first next value) := by
  let P := HoTTRaw.identity A a b
  let PAt : Formed Γ P := .identity type first.typed next.typed
  let extended := WellFormed.snoc base PAt
  let p := projection n
  let s := Substitution.termSection v
  let q := newest n
  let project : TermTuple Γ (Γ.snoc P) p := .project PAt
  let sectionProof := TermTuple.termSection base PAt value
  let retract := TupleRetraction.projectionSection base PAt value
  let afterA := retract.lift extended type
  let A₁ := A.substitute p
  let C₁ := C.substitute (p.under 3)
  let a₁ := a.substitute p
  let b₁ := b.substitute p
  let AAt := type.substitute project.typed
  let CAt := motive.substitute (identityContext_lift base extended type project.typed)
  let firstTuple := project.lift extended type
  have beforeRead : (C.substitute (HoTTRaw.identityDiagonal A)).substitute p.lift =
      C₁.substitute (HoTTRaw.identityDiagonal A₁) := by
    rw [Expr.substitute_comp, Expr.substitute_comp, HoTTRaw.identityDiagonal_exchange]
  let originalBranch := (method.substitute firstTuple).relabel rfl beforeRead
  let originalFirst := first.substitute project
  let originalNext := next.substitute project
  let originalPath := (principalVariable base PAt).relabel rfl (substitute_identityType A a b p)
  let work := TermDerivation.j AAt CAt originalBranch originalFirst originalNext originalPath
  let A₂ := A₁.substitute s
  let C₂ := C₁.substitute (s.under 3)
  let a₂ := a₁.substitute s
  let b₂ := b₁.substitute s
  let actualReturn := sectionProof.lift base AAt
  have afterRead : (C₁.substitute (HoTTRaw.identityDiagonal A₁)).substitute s.lift =
      C₂.substitute (HoTTRaw.identityDiagonal A₂) :=
    (Expr.substitute_comp (HoTTRaw.identityDiagonal A₁) s.lift C₁).trans
      ((congrArg (fun map => C₁.substitute map) (HoTTRaw.identityDiagonal_exchange A₁ s).symm).trans
        (Expr.substitute_comp (s.under 3) (HoTTRaw.identityDiagonal A₂) C₁).symm)
  let newBranch := (originalBranch.substitute actualReturn).relabel rfl afterRead
  let newPath := (originalPath.substitute sectionProof).relabel rfl (substitute_identityType A₁ a₁ b₁ s)
  have typeRead : A₂ = A := retract.liftedType A
  have motiveRead : C₂ = C := cancel_projection_under 3 C v
  have firstRead : a₂ = a := cancel_projection a v
  have nextRead : b₂ = b := cancel_projection b v
  have branchTermRead : (branch.substitute p.lift).substitute s.lift = branch := cancel_projection_under 1 branch v
  have contextRead : Γ.snoc A₂ = Γ.snoc A := congrArg (Context.snoc Γ) typeRead
  have branchTypeRead : C₂.substitute (HoTTRaw.identityDiagonal A₂) = C.substitute (HoTTRaw.identityDiagonal A) := by
    rw [typeRead, motiveRead]
  have pathTypeRead : HoTTRaw.identity A₂ a₂ b₂ = P := by rw [typeRead, firstRead, nextRead]
  have restoreTerm : HoTTRaw.j A₂ C₂ ((branch.substitute p.lift).substitute (s.under 1)) a₂ b₂ (q.substitute s) =
      HoTTRaw.j A C branch a b v := by
    have branchRead : (branch.substitute p.lift).substitute (s.under 1) = branch := branchTermRead
    rw [typeRead, motiveRead, branchRead, firstRead, nextRead]
    rfl
  have restoreType : C₂.substitute (identityArguments a₂ b₂ (q.substitute s)) = C.substitute (identityArguments a b v) := by
    rw [motiveRead, firstRead, nextRead]
    rfl
  have branchReturns : TermStructuralEq ((newBranch.relabelContext contextRead).relabel branchTermRead branchTypeRead) method := by
    unfold newBranch
    rw [TermDerivation.relabelContext_relabel, TermDerivation.relabel_trans]
    exact afterA.term_transported method beforeRead actualReturn contextRead rfl branchTermRead (afterRead.trans branchTypeRead)
  have pathReturns : TermStructuralEq (newPath.relabel rfl pathTypeRead) value := by
    unfold newPath originalPath
    rw [TermDerivation.relabel_trans]
    exact principal_section_ofRelabel base PAt value (substitute_identityType A a b p)
      ((substitute_identityType A₁ a₁ b₁ s).trans pathTypeRead)
  have A₂At := AAt.substitute sectionProof.typed
  have C₂At := CAt.substitute (identityContext_lift extended base AAt sectionProof.typed)
  have current := HoTTRaw.substitute_j s A₁ C₁ (branch.substitute p.lift) a₁ b₁ q
  have currentType := identityResult_substitute C₁ a₁ b₁ q s
  have moved := (TermStructuralEq.j_substitute AAt CAt originalBranch originalFirst originalNext originalPath base sectionProof).relabel
    restoreTerm restoreType
  have left := TermDerivation.relabel_trans current restoreTerm currentType restoreType (work.substitute sectionProof)
  have right := TermDerivation.j_relabel A₂At C₂At type motive newBranch
    (originalFirst.substitute sectionProof) (originalNext.substitute sectionProof) newPath
    typeRead motiveRead branchTermRead firstRead nextRead rfl contextRead branchTypeRead pathTypeRead restoreTerm restoreType
  have recovered : TermStructuralEq
      ((work.substitute sectionProof).relabel (current.trans restoreTerm) (currentType.trans restoreType))
      (.j type motive ((newBranch.relabelContext contextRead).relabel branchTermRead branchTypeRead)
        ((originalFirst.substitute sectionProof).relabel firstRead typeRead)
        ((originalNext.substitute sectionProof).relabel nextRead typeRead) (newPath.relabel rfl pathTypeRead)) :=
    left ▸ right ▸ moved
  have headResult : C₁.substitute (identityArguments a₁ b₁ q) = C.substitute (HoTTRaw.identityEndpoints a b) := by
    rw [Expr.substitute_comp, identityHead_arguments]
  have headRead : HoTTRaw.j A₁ C₁ (branch.substitute p.lift) a₁ b₁ q = jHeadTerm A C branch a b := rfl
  have cutRead := jHead_cut_term A C branch a b v
  have cutTypeRead := jHead_cut_result C a b v
  have commute := congrArg (fun term => term.relabel cutRead cutTypeRead)
    (TermDerivation.substitute_relabel headRead headResult work sectionProof)
  have transports : (((work.relabel headRead headResult).substitute sectionProof).relabel cutRead cutTypeRead) =
      (work.substitute sectionProof).relabel (current.trans restoreTerm) (currentType.trans restoreType) :=
    commute.trans (TermDerivation.relabel_trans (congrArg (fun t => t.substitute s) headRead) cutRead
      (congrArg (fun t => t.substitute s) headResult) cutTypeRead (work.substitute sectionProof))
  change TermStructuralEq (((work.relabel headRead headResult).substitute sectionProof).relabel cutRead cutTypeRead) _
  rw [transports]
  exact recovered.trans (.j type motive branchReturns (termProjection_section base PAt first value)
    (termProjection_section base PAt next value) pathReturns)

private theorem Proof.toTermDerivation_relabel {a b : Term n} {A B : Ty n}
    (term : a = b) (type : A = B) (proof : Proof Γ a A) :
    (proof.relabel term type).toTermDerivation = proof.toTermDerivation.relabel term type := by
  cases term
  cases type
  rfl

/-- The compiled sum eliminator reads back as the original lexical
    eliminator on both reconstructed premise trees. -/
theorem termRoundtrip_sigmaElim {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {v : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (value : TermDerivation Γ v (HoTTRaw.sigma A B)) :
    TermStructuralEq (TermDerivation.sigmaElim domain codomain motive method value).compile.toTermDerivation
      (.sigmaElim domain codomain motive method.compile.toTermDerivation value.compile.toTermDerivation) := by
  let base := formed_context domain
  let head := Proof.sigmaHead base domain codomain motive method.compile
  change TermStructuralEq
    ((Proof.cut base (.sigma domain codomain) head value.compile).relabel (sigmaHead_cut_term A B C branch v) rfl).toTermDerivation _
  rw [Proof.toTermDerivation_relabel]
  exact readSigmaHead_term_roundtrip base domain codomain motive method.compile.toTermDerivation value.compile.toTermDerivation

/-- The compiled identity eliminator reads back as lexical `J` on its
    reconstructed motive branch, endpoints, and actual proof operand. -/
theorem termRoundtrip_j {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b v : Term n}
    (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : TermDerivation Γ a A) (next : TermDerivation Γ b A) (value : TermDerivation Γ v (HoTTRaw.identity A a b)) :
    TermStructuralEq (TermDerivation.j type motive method first next value).compile.toTermDerivation
      (.j type motive method.compile.toTermDerivation first.compile.toTermDerivation next.compile.toTermDerivation
        value.compile.toTermDerivation) := by
  let base := formed_context type
  let head := Proof.jHead base type motive method.compile first.compile next.compile
  change TermStructuralEq ((Proof.cut base (.identity type first.compile.read next.compile.read) head value.compile).relabel
    (jHead_cut_term A C branch a b v) (jHead_cut_result C a b v)).toTermDerivation _
  rw [Proof.toTermDerivation_relabel]
  exact readJHead_term_roundtrip base type motive method.compile.toTermDerivation first.compile.toTermDerivation
    next.compile.toTermDerivation value.compile.toTermDerivation

mutual

/-- Reading the constructive compilation of any intrinsic term tree
    recovers the original tree up to generated term-side structural rules. -/
theorem TermDerivation.roundtrip : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n} (tree : TermDerivation Γ a A),
    TermStructuralEq tree.compile.toTermDerivation tree
  | _, _, _, _, .var _ _ => .refl _
  | _, _, _, _, .lambda domain codomain body => .lambda domain codomain (TermDerivation.roundtrip body)
  | _, _, _, _, .apply domain codomain function argument =>
    (termRoundtrip_apply domain codomain function argument).trans
      (.apply domain codomain (TermDerivation.roundtrip function) (TermDerivation.roundtrip argument))
  | _, _, _, _, .pair domain codomain first next =>
    .pair domain codomain (TermDerivation.roundtrip first) (TermDerivation.roundtrip next)
  | _, _, _, _, .sigmaElim domain codomain motive branch principal =>
    (termRoundtrip_sigmaElim domain codomain motive branch principal).trans
      (.sigmaElim domain codomain motive (TermDerivation.roundtrip branch) (TermDerivation.roundtrip principal))
  | _, _, _, _, .refl type point => .reflTerm type (TermDerivation.roundtrip point)
  | _, _, _, _, .j type motive branch first next path =>
    (termRoundtrip_j type motive branch first next path).trans
      (.j type motive (TermDerivation.roundtrip branch) (TermDerivation.roundtrip first)
        (TermDerivation.roundtrip next) (TermDerivation.roundtrip path))
  | _, _, _, _, .piCode domain codomain => .piCode (TermDerivation.roundtrip domain) (TermDerivation.roundtrip codomain)
  | _, _, _, _, .sigmaCode domain codomain => .sigmaCode (TermDerivation.roundtrip domain) (TermDerivation.roundtrip codomain)
  | _, _, _, _, .identityCode code left right =>
    .identityCode (TermDerivation.roundtrip code) (TermDerivation.roundtrip left) (TermDerivation.roundtrip right)
  | _, _, _, _, .ua _ _ => .refl _
  | _, _, _, _, .substitute term tuple =>
    .substitute (TermDerivation.roundtrip term) (TermTuple.roundtrip tuple)
  | _, _, _, _, .convert term equation => .convert equation (TermDerivation.roundtrip term)
termination_by structural _ _ _ _ tree => tree

/-- The term tuple roundtrip retains its composed and paired tree, with
    the dependent term roundtrip at every paired entry. -/
theorem TermTuple.roundtrip : ∀ {n m} {Γ : Context n} {Δ : Context m} {map : Sub n m} (tuple : TermTuple Γ Δ map),
    TermTupleEq tuple.compile.toTermTuple tuple
  | _, _, _, _, _, .identity _ => .refl _
  | _, _, _, _, _, .project _ => .refl _
  | _, _, _, _, _, .empty _ => .refl _
  | _, _, _, _, _, .compose first next => .compose (TermTuple.roundtrip first) (TermTuple.roundtrip next)
  | _, _, _, _, _, .pair type earlier value => .pair type (TermTuple.roundtrip earlier) (TermDerivation.roundtrip value)
termination_by structural _ _ _ _ _ tuple => tuple

end

end SyntacticCwF.HoTTSequent
