import SyntacticCwFHoTTSequentStructuralReverseLiftSquare
import SyntacticCwFHoTTSequentStructuralReverseCongruence

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)

variable {n m : Nat} {Γ : Context n} {Δ : Context m}

private theorem changed_context {G K : Context n} {a : Term n} {A : Ty n} {first next : TermDerivation G a A}
    (related : TermStructuralEq first next) (context : G = K) :
    TermStructuralEq (first.relabelContext context) (next.relabelContext context) := by
  cases context
  exact related

section Branch

variable {i j k l : Nat} {S : Context i} {T : Context j} {U : Context k} {V W : Context l}
variable {f : Sub i j} {g : Sub j l} {h : Sub i k} {e : Sub k l}

/-- Compose the typed tuple comparison before comparing the two
    successive substitutions of a branch, including its displayed casts. -/
private theorem compare_branch {first : TermTuple S T f} {next : TermTuple T V g}
    {left : TermTuple S U h} {right : TermTuple U W e}
    (same : TransportedTupleEq (first.compose next) (left.compose right))
    {a : Term i} {A : Ty i} (tree : TermDerivation S a A)
    {P : Ty j} {Q : Ty k} {R : Ty l}
    (firstType : A.substitute f = P) (leftType : A.substitute h = Q)
    (beforeRead : P.substitute g = R) (afterRead : Q.substitute e = R)
    (termRead : (a.substitute f).substitute g = (a.substitute h).substitute e) :
    TermStructuralEq
      (((((tree.substitute first).relabel rfl firstType).substitute next).relabel termRead beforeRead).relabelContext same.context)
      ((((tree.substitute left).relabel rfl leftType).substitute right).relabel rfl afterRead) := by
  rw [TermDerivation.substitute_relabel, TermDerivation.substitute_relabel]
  rw [TermDerivation.relabel_trans, TermDerivation.relabel_trans]
  have ascend := (TermStructuralEq.fusion tree first next).relabel
    ((congrArg (fun map => a.substitute map) same.map).trans (Expr.substitute_comp h e a).symm)
    ((congrArg (fun map => A.substitute map) same.map).trans
      ((Expr.substitute_comp h e A).symm.trans ((congrArg (fun type => type.substitute e) leftType).trans afterRead)))
  rw [TermDerivation.relabel_trans] at ascend
  have across := (same.substitute tree).relabel (Expr.substitute_comp h e a).symm
    ((Expr.substitute_comp h e A).symm.trans ((congrArg (fun type => type.substitute e) leftType).trans afterRead))
  rw [TermDerivation.relabel_trans] at across
  have descend := (TermStructuralEq.fusion tree left right).symm.relabel
    (Expr.substitute_comp h e a).symm
    ((Expr.substitute_comp h e A).symm.trans ((congrArg (fun type => type.substitute e) leftType).trans afterRead))
  rw [TermDerivation.relabel_trans] at descend
  have promoted := changed_context ascend same.context
  rw [TermDerivation.relabelContext_relabel, TermDerivation.relabelContext_relabel] at promoted
  rw [TermDerivation.relabelContext_relabel]
  exact promoted.trans (across.trans descend)

end Branch

private theorem principal_relabel {P Q : Ty n} (base : WellFormed Γ) (old : Formed Γ P) (new : Formed Γ Q)
    (same : P = Q) :
    ((principalVariable base old).relabel rfl (congrArg (fun ty => ty.substitute (projection n)) same)).relabelContext (congrArg (Context.snoc Γ) same) = principalVariable base new := by
  cases same
  rfl

private theorem sigmaElim_relabelContext
    {G K : Context n} {A D : Ty n} {B C E F : Ty (n+1)} {a b : Term (n+2)} {p q : Term n}
    (domain : Formed G A) (codomain : Formed (G.snoc A) B) (motive : Formed (G.snoc (HoTTRaw.sigma A B)) C)
    (afterDomain : Formed K D) (afterCodomain : Formed (K.snoc D) E) (afterMotive : Formed (K.snoc (HoTTRaw.sigma D E)) F)
    (method : TermDerivation ((G.snoc A).snoc B) a (C.substitute (sumBranchMap A B)))
    (principal : TermDerivation G p (HoTTRaw.sigma A B))
    (context : G = K) (sameA : A = D) (sameB : B = E) (sameC : C = F) (sameMethod : a = b) (samePrincipal : p = q)
    (termRead : HoTTRaw.sigmaElim A B C a p = HoTTRaw.sigmaElim D E F b q)
    (typeRead : C.substitute (Substitution.termSection p) = F.substitute (Substitution.termSection q)) :
    ((TermDerivation.sigmaElim domain codomain motive method principal).relabel termRead typeRead).relabelContext context =
      TermDerivation.sigmaElim afterDomain afterCodomain afterMotive
        ((method.relabelContext (((congrArg (fun ctx => ctx.snoc A |>.snoc B) context).trans
          (congrArg (fun ty => (K.snoc ty).snoc B) sameA)).trans (congrArg (Context.snoc (K.snoc D)) sameB))).relabel sameMethod ((congrArg (fun ty => ty.substitute (sumBranchMap A B)) sameC).trans
            (congrArg (fun map => F.substitute map)
              ((congrArg (fun ty => sumBranchMap ty B) sameA).trans (congrArg (sumBranchMap D) sameB)))))
        ((principal.relabelContext context).relabel samePrincipal
          ((congrArg (fun ty => HoTTRaw.sigma ty B) sameA).trans (congrArg (HoTTRaw.sigma D) sameB))) := by
  cases context
  cases sameA
  cases sameB
  cases sameC
  cases sameMethod
  cases samePrincipal
  rfl

private theorem sum_branch_read {A : Ty n} {B C : Ty (n+1)} (map : Sub n m) :
    (C.substitute (sumBranchMap A B)).substitute (map.under 2) =
      (C.substitute map.lift).substitute (sumBranchMap (A.substitute map) (B.substitute map.lift)) := by
  rw [Expr.substitute_comp, Expr.substitute_comp, sumBranchMap_exchange]

private theorem head_result_read (C : Ty (n+1)) :
    (C.substitute (projection n).lift).substitute (Substitution.termSection (newest n)) = C := by
  rw [Expr.substitute_comp, Substitution.lift_projection_section, Expr.substitute_identity]

private theorem sigma_motive_at {A : Ty n} {B C : Ty (n+1)} {f : Sub n m}
    (target : WellFormed Δ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C) (map : TermTuple Γ Δ f) :
    Formed (Δ.snoc (HoTTRaw.sigma (A.substitute f) (B.substitute f.lift))) (C.substitute f.lift) := by
  have moved := motive.substitute (map.lift target (.sigma domain codomain)).typed
  rw [sigmaPrincipal_substitute] at moved
  exact moved

/-- The written dependent sum head exchanges through its principal lift.
    Both routes keep the original branch and apply their two actual binders. -/
theorem readSigmaHead_exchange {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {f : Sub n m}
    (base : WellFormed Γ) (target : WellFormed Δ)
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B))) (map : TermTuple Γ Δ f) :
    TermStructuralEq
      ((((TermDerivation.readSigmaHead base domain codomain motive method).substitute (map.lift target (.sigma domain codomain))).relabel
          (sigmaHead_exchange f A B C branch) rfl).relabelContext
          (congrArg (Context.snoc Δ) (sigmaPrincipal_substitute f A B)))
      (TermDerivation.readSigmaHead target (domain.substitute map.typed) (codomain.substitute (map.lift target domain).typed)
        (sigma_motive_at target domain codomain motive map)
        ((method.substitute ((map.lift target domain).lift (.snoc target (domain.substitute map.typed)) codomain)).relabel rfl
          (sum_branch_read (A := A) (B := B) (C := C) f))) := by
  let P := HoTTRaw.sigma A B
  let type : Formed Γ P := .sigma domain codomain
  let p := projection n
  let q := projection m
  let before := WellFormed.snoc base type
  let lifted := map.lift target type
  let intermediate := WellFormed.snoc target (type.substitute map.typed)
  let projected := TermTuple.project type
  let AAt := domain.substitute projected.typed
  let AAfter := domain.substitute map.typed
  let down := projected.lift before domain
  let across := map.lift target domain
  let BAt := codomain.substitute down.typed
  let BAfter := codomain.substitute across.typed
  let rightType : Formed Δ (HoTTRaw.sigma (A.substitute f) (B.substitute f.lift)) := .sigma AAfter BAfter
  let after := WellFormed.snoc target rightType
  let later := TermTuple.project rightType
  let CAt := sigma_motive_at before domain codomain motive projected
  let CAfter := sigma_motive_at target domain codomain motive map
  let nextA := AAfter.substitute later.typed
  let nextB := BAfter.substitute (later.lift after AAfter).typed
  let nextC := sigma_motive_at after AAfter BAfter CAfter later
  let principalRead := sigmaPrincipal_substitute f A B
  let contextRead := congrArg (Context.snoc Δ) principalRead
  let sameA := reindex_projection A f
  have sameB : (B.substitute p.lift).substitute f.lift.lift = (B.substitute f.lift).substitute q.lift :=
    reindex_projection_under 1 B f
  have sameC : (C.substitute p.lift).substitute f.lift.lift = (C.substitute f.lift).substitute q.lift :=
    reindex_projection_under 1 C f
  have sameMethod : (branch.substitute (p.under 2)).substitute (f.lift.under 2) =
      (branch.substitute (f.under 2)).substitute (q.under 2) := reindex_projection_under 2 branch f
  let firstMap := down.lift (.snoc before AAt) codomain
  let thirdMap := across.lift (.snoc target AAfter) codomain
  let nextMap := (lifted.lift intermediate AAt).lift (.snoc intermediate (AAt.substitute lifted.typed)) BAt
  let fourthMap := (later.lift after AAfter).lift (.snoc after nextA) BAfter
  let firstBody := (method.substitute firstMap).relabel rfl (sum_branch_read (A := A) (B := B) (C := C) p)
  let nextBody := (((method.substitute thirdMap).relabel rfl (sum_branch_read (A := A) (B := B) (C := C) f)).substitute
    fourthMap).relabel rfl (sum_branch_read (A := A.substitute f) (B := B.substitute f.lift) (C := C.substitute f.lift) q)
  let firstPrincipal := (principalVariable base type).relabel rfl (sigmaPrincipal_substitute p A B)
  let nextPrincipal := (principalVariable target rightType).relabel rfl
    (sigmaPrincipal_substitute q (A.substitute f) (B.substitute f.lift))
  let movedA := AAt.substitute lifted.typed
  let movedB := BAt.substitute (lifted.lift intermediate AAt).typed
  let movedC := sigma_motive_at intermediate AAt BAt CAt lifted
  let movedBody := (firstBody.substitute nextMap).relabel rfl
    (sum_branch_read (A := A.substitute p) (B := B.substitute p.lift) (C := C.substitute p.lift) f.lift)
  let movedPrincipal := (firstPrincipal.substitute lifted).relabel rfl
    (sigmaPrincipal_substitute f.lift (A.substitute p) (B.substitute p.lift))
  let principalTypes :=
    (congrArg (fun ty => HoTTRaw.sigma ty ((B.substitute p.lift).substitute f.lift.lift)) sameA).trans
      (congrArg (HoTTRaw.sigma ((A.substitute f).substitute q)) sameB)
  have principalRelated : TermStructuralEq
      ((movedPrincipal.relabelContext contextRead).relabel rfl principalTypes) nextPrincipal := by
    have step := TermStructuralEq.newest_lift base target type map
    let typeProjection := congrArg (fun ty => ty.substitute q) principalRead
    let lexicalProjection := sigmaPrincipal_substitute q (A.substitute f) (B.substitute f.lift)
    have adjusted := step.relabel rfl (typeProjection.trans lexicalProjection)
    rw [TermDerivation.relabel_trans] at adjusted
    have adjusted := changed_context adjusted contextRead
    have right : ((principalVariable target (type.substitute map.typed)).relabel rfl
        (typeProjection.trans lexicalProjection)).relabelContext contextRead = nextPrincipal := by
      unfold nextPrincipal
      rw [← TermDerivation.relabel_trans rfl rfl typeProjection lexicalProjection,
        TermDerivation.relabelContext_relabel,
        principal_relabel target (type.substitute map.typed) rightType principalRead]
    have left := TermDerivation.relabelContext_relabel movedPrincipal contextRead rfl principalTypes
    rw [← left]
    unfold movedPrincipal firstPrincipal
    rw [TermDerivation.substitute_relabel, TermDerivation.relabel_trans, TermDerivation.relabel_trans]
    exact right ▸ adjusted
  let branchContext := ((congrArg (fun ctx => (ctx.snoc ((A.substitute p).substitute f.lift)).snoc
      ((B.substitute p.lift).substitute f.lift.lift)) contextRead).trans
    (congrArg (fun ty => ((Δ.snoc (HoTTRaw.sigma (A.substitute f) (B.substitute f.lift))).snoc ty).snoc
      ((B.substitute p.lift).substitute f.lift.lift)) sameA)).trans
    (congrArg (Context.snoc ((Δ.snoc (HoTTRaw.sigma (A.substitute f) (B.substitute f.lift))).snoc
      ((A.substitute f).substitute q))) sameB)
  let branchType :=
    (congrArg (fun ty => ty.substitute (sumBranchMap ((A.substitute p).substitute f.lift)
      ((B.substitute p.lift).substitute f.lift.lift))) sameC).trans
      (congrArg (fun map => ((C.substitute f.lift).substitute q.lift).substitute map)
        ((congrArg (fun ty => sumBranchMap ty ((B.substitute p.lift).substitute f.lift.lift)) sameA).trans
          (congrArg (sumBranchMap ((A.substitute f).substitute q)) sameB)))
  have branchRelated : TermStructuralEq
      ((movedBody.relabelContext branchContext).relabel sameMethod branchType) nextBody := by
    have sq := projectionLiftSquare map target type rightType principalRead
    have one := sq.liftCompose before intermediate target after domain
    have two : TransportedTupleEq (firstMap.compose nextMap) (thirdMap.compose fourthMap) :=
      one.liftCompose (.snoc before AAt) (.snoc intermediate movedA) (.snoc target AAfter) (.snoc after nextA) codomain
    have comparison := compare_branch two method (sum_branch_read (A := A) (B := B) (C := C) p)
      (sum_branch_read (A := A) (B := B) (C := C) f)
      ((sum_branch_read (A := A.substitute p) (B := B.substitute p.lift) (C := C.substitute p.lift) f.lift).trans branchType)
      (sum_branch_read (A := A.substitute f) (B := B.substitute f.lift) (C := C.substitute f.lift) q) sameMethod
    have contextCast := TermDerivation.relabelContext_relabel movedBody branchContext sameMethod branchType
    have typeCast := sum_branch_read (A := A.substitute p) (B := B.substitute p.lift) (C := C.substitute p.lift) f.lift
    have fuse := TermDerivation.relabel_trans rfl sameMethod typeCast branchType (firstBody.substitute nextMap)
    have staged := (congrArg (fun tree => TermDerivation.relabelContext tree branchContext) fuse).symm ▸ comparison
    exact contextCast ▸ staged
  let original := TermDerivation.sigmaElim AAt BAt CAt firstBody firstPrincipal
  let lexical := TermDerivation.sigmaElim movedA movedB movedC movedBody movedPrincipal
  have writtenTerm := sigmaHead_exchange f A B C branch
  have lexicalTerm := HoTTRaw.substitute_sigmaElim f.lift (A.substitute p) (B.substitute p.lift) (C.substitute p.lift)
    (branch.substitute (p.under 2)) (newest n)
  have lexicalType := productResult_substitute (C.substitute p.lift) (newest n) f.lift
  let termRead := lexicalTerm.symm.trans writtenTerm
  let typeRead := lexicalType.symm.trans (congrArg (fun ty => ty.substitute f.lift) (head_result_read C))
  have step := (TermStructuralEq.sigmaElim_substitute AAt BAt CAt firstBody firstPrincipal intermediate lifted).relabel termRead typeRead
  have combine := TermDerivation.relabel_trans lexicalTerm termRead lexicalType typeRead (original.substitute lifted)
  have step : TermStructuralEq
      ((original.substitute lifted).relabel (lexicalTerm.trans termRead) (lexicalType.trans typeRead))
      (lexical.relabel termRead typeRead) :=
    combine ▸ step
  have step := changed_context step contextRead
  have startRead : ((((TermDerivation.readSigmaHead base domain codomain motive method).substitute lifted).relabel
      writtenTerm rfl).relabelContext contextRead) =
      (((original.substitute lifted).relabel (lexicalTerm.trans termRead) (lexicalType.trans typeRead)).relabelContext contextRead) := by
    change (((original.relabel rfl (head_result_read C)).substitute lifted).relabel writtenTerm rfl).relabelContext contextRead = _
    rw [TermDerivation.substitute_relabel]
    have fuse := TermDerivation.relabel_trans (congrArg (fun a => a.substitute f.lift) (rfl : sigmaHeadTerm A B C branch = _))
      writtenTerm (congrArg (fun ty => ty.substitute f.lift) (head_result_read C)) rfl (original.substitute lifted)
    exact congrArg (fun term => term.relabelContext contextRead) fuse
  rw [startRead]
  refine step.trans ?_
  have finalType : ((C.substitute p.lift).substitute f.lift.lift).substitute (Substitution.termSection (newest m)) =
      ((C.substitute f.lift).substitute q.lift).substitute (Substitution.termSection (newest m)) :=
    congrArg (fun ty => ty.substitute (Substitution.termSection (newest m))) sameC
  have sameElim : HoTTRaw.sigmaElim ((A.substitute p).substitute f.lift) ((B.substitute p.lift).substitute f.lift.lift)
      ((C.substitute p.lift).substitute f.lift.lift) ((branch.substitute (p.under 2)).substitute (f.lift.under 2)) (newest m) =
    HoTTRaw.sigmaElim ((A.substitute f).substitute q) ((B.substitute f.lift).substitute q.lift)
      ((C.substitute f.lift).substitute q.lift) ((branch.substitute (f.under 2)).substitute (q.under 2)) (newest m) := by
    rw [sameA, sameB, sameC, sameMethod]
  have endRead : (lexical.relabel termRead typeRead).relabelContext contextRead =
      (TermDerivation.sigmaElim nextA nextB nextC
        ((movedBody.relabelContext branchContext).relabel sameMethod branchType)
        ((movedPrincipal.relabelContext contextRead).relabel rfl principalTypes)).relabel rfl
        (head_result_read (C.substitute f.lift)) := by
    have move := sigmaElim_relabelContext movedA movedB movedC nextA nextB nextC movedBody movedPrincipal
      contextRead sameA sameB sameC sameMethod rfl sameElim finalType
    let tailRead := head_result_read (C.substitute f.lift)
    have fuse := TermDerivation.relabel_trans sameElim rfl finalType tailRead lexical
    have ctx := TermDerivation.relabelContext_relabel (lexical.relabel sameElim finalType) contextRead rfl tailRead
    have add := congrArg (fun tree => tree.relabel rfl tailRead) move
    exact (congrArg (fun tree => tree.relabelContext contextRead) fuse).symm.trans (ctx.trans add)
  rw [endRead]
  exact (TermStructuralEq.sigmaElim nextA nextB nextC branchRelated principalRelated).relabel rfl
    (head_result_read (C.substitute f.lift))

/-- Reverse reading preserves the local rule that exchanges a sum head
    past its principal lifted substitution. -/
theorem readSigmaHead_exchange_rule {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {f : Sub n m}
    (base : WellFormed Γ) (target : WellFormed Δ)
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : Proof ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B))) (map : SubstitutionProof Γ Δ f) :
    TermStructuralEq
      ((((Proof.sigmaHead base domain codomain motive method).substitute (map.lift target (.sigma domain codomain))).relabel
          (sigmaHead_exchange f A B C branch) rfl).relabelContext
          (congrArg (Context.snoc Δ) (sigmaPrincipal_substitute f A B))).toTermDerivation
      (Proof.reindexSigmaHead target domain codomain motive method map).toTermDerivation := by
  rw [Proof.toTermDerivation_relabelContext, Proof.toTermDerivation_relabels]
  let AAt := domain.substitute map.read
  let domainLift := map.lift target domain
  let BAt := codomain.substitute domainLift.read
  have motiveAt := motive.substitute (map.lift target (.sigma domain codomain)).read
  rw [sigmaPrincipal_substitute] at motiveAt
  let body := (method.substitute (domainLift.lift (.snoc target AAt) codomain)).relabel
    rfl (sum_branch_read (A := A) (B := B) (C := C) f)
  change TermStructuralEq
    ((((TermDerivation.readSigmaHead base domain codomain motive method.toTermDerivation).substitute
        (map.lift target (.sigma domain codomain)).toTermTuple).relabel (sigmaHead_exchange f A B C branch) rfl).relabelContext (congrArg (Context.snoc Δ) (sigmaPrincipal_substitute f A B)))
    (TermDerivation.readSigmaHead target AAt BAt motiveAt body.toTermDerivation)
  have leftMap := SubstitutionProof.toTermTuple_lift map target (.sigma domain codomain)
  rw [leftMap]
  have bodyRead : body.toTermDerivation =
      ((method.toTermDerivation.substitute ((map.toTermTuple.lift target domain).lift
        (.snoc target (domain.substitute map.toTermTuple.typed)) codomain)).relabel
        rfl (sum_branch_read (A := A) (B := B) (C := C) f)) := by
    let typeRead := sum_branch_read (A := A) (B := B) (C := C) f
    let outer := domainLift.lift (.snoc target AAt) codomain
    have move := Proof.toTermDerivation_relabels (method.substitute outer) rfl typeRead
    have read := SubstitutionProof.toTermTuple_lift domainLift (.snoc target AAt) codomain
    have moveInner := SubstitutionProof.toTermTuple_lift map target domain
    have read : outer.toTermTuple = ((map.toTermTuple.lift target domain).lift
        (.snoc target (domain.substitute map.toTermTuple.typed)) codomain) :=
      read.trans (congrArg (fun tuple => TermTuple.lift tuple (.snoc target AAt) codomain) moveInner)
    exact move.trans (congrArg (fun tuple => (method.toTermDerivation.substitute tuple).relabel rfl typeRead) read)
  rw [bodyRead]
  exact readSigmaHead_exchange base target domain codomain motive method.toTermDerivation map.toTermTuple

end SyntacticCwF.HoTTSequent
