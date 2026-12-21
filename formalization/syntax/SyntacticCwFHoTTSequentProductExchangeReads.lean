import SyntacticCwFHoTTSequentStructuralReverseCongruence

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Term Ty Sub)
open RawBinders (Expr Substitution)

variable {n m : Nat} {Γ : Context n} {Δ : Context m}

private theorem relabelContext_congr {G K : Context m} {a : Term m} {A : Ty m} {first next : TermDerivation G a A}
    (same : TermStructuralEq first next) (context : G = K) :
    TermStructuralEq (first.relabelContext context) (next.relabelContext context) := by
  cases context
  exact same

private theorem principal_relabel {P Q : Ty m} (base : WellFormed Δ) (first : Formed Δ P) (next : Formed Δ Q) (same : P = Q) :
    ((principalVariable base first).relabel rfl (congrArg (fun U => U.substitute (projection m)) same)).relabelContext
        (congrArg (Context.snoc Δ) same) = principalVariable base next := by
  cases same
  rfl

private theorem project_relabel {P Q : Ty m} (first : Formed Δ P) (next : Formed Δ Q) (same : P = Q) :
    (TermTuple.project first).relabelTarget (congrArg (Context.snoc Δ) same) = TermTuple.project next := by
  cases same
  rfl

private theorem apply_relabel_context {G K : Context m} {A D : Ty m} {B E : Ty (m+1)} {f g a b : Term m}
    (domain : Formed G A) (codomain : Formed (G.snoc A) B) (nextDomain : Formed K D) (nextCodomain : Formed (K.snoc D) E)
    (fn : TermDerivation G f (HoTTRaw.pi A B)) (arg : TermDerivation G a A) (context : G = K)
    (sameA : A = D) (sameB : B = E) (sameFn : f = g) (sameArg : a = b)
    (read : HoTTRaw.apply A B f a = HoTTRaw.apply D E g b)
    (write : B.substitute (Substitution.termSection a) = E.substitute (Substitution.termSection b)) :
    ((TermDerivation.apply domain codomain fn arg).relabel read write).relabelContext context =
      TermDerivation.apply nextDomain nextCodomain
        ((fn.relabelContext context).relabel sameFn
          ((congrArg (fun ty => HoTTRaw.pi ty B) sameA).trans (congrArg (HoTTRaw.pi D) sameB)))
        ((arg.relabelContext context).relabel sameArg sameA) := by
  cases context
  cases sameA
  cases sameB
  cases sameFn
  cases sameArg
  rfl

private theorem projected_argument_exchange {P : Ty n} {A : Ty n} {a : Term n} {f : Sub n m}
    (principal : Formed Γ P) (target : WellFormed Δ) (argument : TermDerivation Γ a A) (map : TermTuple Γ Δ f) :
    TermStructuralEq
      (((argument.substitute (.project principal)).substitute (map.lift target principal)).relabel
        (reindex_projection a f) (reindex_projection A f))
      ((argument.substitute map).substitute (.project (principal.substitute map.typed))) := by
  let source := TermTuple.project principal
  let lifted := map.lift target principal
  let later := TermTuple.project (principal.substitute map.typed)
  let eq := projection_exchange f
  have first := (TermStructuralEq.fusion argument source lifted).relabel
    (congrArg (fun map => a.substitute map) eq) (congrArg (fun map => A.substitute map) eq)
  rw [TermDerivation.relabel_trans] at first
  have second := TermStructuralEq.substitute (.refl argument) (TermTupleEq.projection_lift map target principal)
  rw [← TermDerivation.substitute_relabel_map] at second
  have recovered := (first.trans (second.trans (TermStructuralEq.fusion argument map later).symm)).relabel
    (Expr.substitute_comp f (projection m) a).symm (Expr.substitute_comp f (projection m) A).symm
  rw [TermDerivation.relabel_trans, TermDerivation.relabel_trans] at recovered
  exact recovered

/-- The lexical reading of a substituted product head exchanges with the
    reindexed product head by the variable, projection and application laws. -/
theorem readPiHead_exchange {A : Ty n} {B : Ty (n+1)} {a : Term n} {f : Sub n m}
    (base : WellFormed Γ) (target : WellFormed Δ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (argument : TermDerivation Γ a A) (map : TermTuple Γ Δ f) :
    TermStructuralEq
      ((((TermDerivation.readPiHead base domain codomain argument).substitute (map.lift target (.pi domain codomain))).relabel
          (HoTTSequent.piHead_exchange f A B a) (piHead_result_exchange f B a)).relabelContext
            (congrArg (Context.snoc Δ) (piPrincipal_substitute f A B)))
      (TermDerivation.readPiHead target (domain.substitute map.typed) (codomain.substitute (map.lift target domain).typed)
        (argument.substitute map)) := by
  let P := HoTTRaw.pi A B
  let type : Formed Γ P := .pi domain codomain
  let projected := TermTuple.project type
  let lift := map.lift target type
  let prime := HoTTRaw.pi (A.substitute f) (B.substitute f.lift)
  have principalRead : P.substitute f = prime := piPrincipal_substitute f A B
  let contextRead := congrArg (Context.snoc Δ) principalRead
  let nextDomain := domain.substitute map.typed
  let nextCodomain := codomain.substitute (map.lift target domain).typed
  let newType : Formed Δ prime := .pi nextDomain nextCodomain
  let nextProjected := TermTuple.project newType
  let prior := projection n
  let later := projection m
  let previousDomain := domain.substitute projected.typed
  let previousCodomain := codomain.substitute (projected.lift (.snoc base type) domain).typed
  let headFn := (principalVariable base type).relabel rfl (piPrincipal_substitute prior A B)
  let headArg := argument.substitute projected
  have sameA := reindex_projection A f
  have sameB : (B.substitute prior.lift).substitute f.lift.lift = (B.substitute f.lift).substitute later.lift :=
    reindex_projection_under 1 B f
  have sameArg := reindex_projection a f
  let nextFn := (principalVariable target newType).relabel rfl
    (piPrincipal_substitute later (A.substitute f) (B.substitute f.lift))
  let nextArg := (argument.substitute map).substitute nextProjected
  let nextA := nextDomain.substitute nextProjected.typed
  let nextB := nextCodomain.substitute (nextProjected.lift (.snoc target newType) nextDomain).typed
  have fnRead : TermStructuralEq
      (((headFn.substitute lift).relabel rfl
        ((piPrincipal_substitute f.lift (A.substitute prior) (B.substitute prior.lift)).trans
          ((congrArg (fun ty => HoTTRaw.pi ty ((B.substitute prior.lift).substitute f.lift.lift)) sameA).trans
            (congrArg (HoTTRaw.pi ((A.substitute f).substitute later)) sameB)))).relabelContext contextRead) nextFn := by
    have step := TermStructuralEq.newest_lift base target type map
    have typedRead : (P.substitute f).substitute later =
        HoTTRaw.pi ((A.substitute f).substitute later) ((B.substitute f.lift).substitute later.lift) :=
      (congrArg (fun ty => ty.substitute later) principalRead).trans
        (piPrincipal_substitute later (A.substitute f) (B.substitute f.lift))
    have adjusted := step.relabel rfl typedRead
    rw [TermDerivation.relabel_trans] at adjusted
    unfold headFn
    rw [TermDerivation.substitute_relabel, TermDerivation.relabel_trans]
    have adjusted := relabelContext_congr adjusted contextRead
    have right : ((principalVariable target (type.substitute map.typed)).relabel rfl typedRead).relabelContext contextRead = nextFn := by
      unfold nextFn
      have typeProjection := congrArg (fun P => P.substitute later) principalRead
      have lexicalProjection := piPrincipal_substitute later (A.substitute f) (B.substitute f.lift)
      change ((principalVariable target (type.substitute map.typed)).relabel rfl (typeProjection.trans lexicalProjection)).relabelContext contextRead = _
      rw [← TermDerivation.relabel_trans rfl rfl typeProjection lexicalProjection, TermDerivation.relabelContext_relabel,
        principal_relabel target (type.substitute map.typed) newType principalRead]
    exact right ▸ adjusted
  have argRead : TermStructuralEq (((headArg.substitute lift).relabel sameArg sameA).relabelContext contextRead) nextArg := by
    have step := relabelContext_congr (projected_argument_exchange type target argument map) contextRead
    have after : ((argument.substitute map).substitute (.project (type.substitute map.typed))).relabelContext contextRead = nextArg := by
      rw [← TermDerivation.substitute_relabelTarget, project_relabel (type.substitute map.typed) newType principalRead]
    exact after ▸ step
  have rawTerm := piHead_exchange f A B a
  have rawType := piHead_result_exchange f B a
  let original := TermDerivation.apply previousDomain previousCodomain headFn headArg
  let readFn := piPrincipal_substitute f.lift (A.substitute prior) (B.substitute prior.lift)
  let lexical := TermDerivation.apply (previousDomain.substitute lift.typed)
    (previousCodomain.substitute (lift.lift (.snoc target (type.substitute map.typed)) previousDomain).typed)
    ((headFn.substitute lift).relabel rfl readFn) (headArg.substitute lift)
  have lexicalStart := productApplication_substitute (A.substitute prior) (B.substitute prior.lift) (newest n) (a.substitute prior) f.lift
  have lexicalType := productResult_substitute (B.substitute prior.lift) (a.substitute prior) f.lift
  have currentTerm : HoTTRaw.apply ((A.substitute prior).substitute f.lift) ((B.substitute prior.lift).substitute f.lift.lift)
      ((newest n).substitute f.lift) ((a.substitute prior).substitute f.lift) =
      piHeadTerm (A.substitute f) (B.substitute f.lift) (a.substitute f) := lexicalStart.symm.trans rawTerm
  have initialType : (B.substitute prior.lift).substitute (Substitution.termSection (a.substitute prior)) = piHeadResult B a := by
    rw [Expr.substitute_comp, lift_termSection]
    rfl
  have laterType : ((B.substitute prior.lift).substitute f.lift.lift).substitute
      (Substitution.termSection ((a.substitute prior).substitute f.lift)) =
      piHeadResult (B.substitute f.lift) (a.substitute f) :=
    lexicalType.symm.trans ((congrArg (fun T => T.substitute f.lift) initialType).trans rawType)
  have moved := (TermStructuralEq.apply_substitute previousDomain previousCodomain headFn headArg
    (.snoc target (type.substitute map.typed)) lift).relabel currentTerm laterType
  have combine := TermDerivation.relabel_trans lexicalStart currentTerm lexicalType laterType (original.substitute lift)
  have moved : TermStructuralEq
      ((original.substitute lift).relabel (lexicalStart.trans currentTerm) (lexicalType.trans laterType))
      (lexical.relabel currentTerm laterType) :=
    combine ▸ moved
  have moved := relabelContext_congr moved contextRead
  have leftRead : (((TermDerivation.readPiHead base domain codomain argument).substitute lift).relabel rawTerm rawType).relabelContext contextRead =
      (((original.substitute lift).relabel (lexicalStart.trans currentTerm) (lexicalType.trans laterType)).relabelContext contextRead) := by
    change (((original.relabel rfl initialType).substitute lift).relabel rawTerm rawType).relabelContext contextRead = _
    have pushed := TermDerivation.substitute_relabel rfl initialType original lift
    have fused := TermDerivation.relabel_trans rfl rawTerm (congrArg (fun ty => ty.substitute f.lift) initialType)
      rawType (original.substitute lift)
    exact congrArg (fun tree => tree.relabelContext contextRead)
      ((congrArg (fun tree => tree.relabel rawTerm rawType) pushed).trans fused)
  have finalType : ((B.substitute prior.lift).substitute f.lift.lift).substitute
      (Substitution.termSection ((a.substitute prior).substitute f.lift)) =
      ((B.substitute f.lift).substitute later.lift).substitute (Substitution.termSection ((a.substitute f).substitute later)) := by
    rw [sameB, sameArg]
  let relabeled := TermDerivation.apply nextA nextB
      (((headFn.substitute lift).relabel rfl
          ((piPrincipal_substitute f.lift (A.substitute prior) (B.substitute prior.lift)).trans
            ((congrArg (fun ty => HoTTRaw.pi ty ((B.substitute prior.lift).substitute f.lift.lift)) sameA).trans
              (congrArg (HoTTRaw.pi ((A.substitute f).substitute later)) sameB)))).relabelContext contextRead)
      (((headArg.substitute lift).relabel sameArg sameA).relabelContext contextRead)
  let finalRead := finalType.symm.trans laterType
  have rightRead : (lexical.relabel currentTerm laterType).relabelContext contextRead = relabeled.relabel rfl finalRead := by
    let retag := lexical.relabelContext contextRead
    let appliedFn := (headFn.substitute lift).relabel rfl readFn
    let appliedArg := headArg.substitute lift
    let fnType := ((congrArg (fun ty => HoTTRaw.pi ty ((B.substitute prior.lift).substitute f.lift.lift)) sameA).trans
      (congrArg (HoTTRaw.pi ((A.substitute f).substitute later)) sameB))
    have declared := apply_relabel_context (previousDomain.substitute lift.typed)
      (previousCodomain.substitute (lift.lift (.snoc target (type.substitute map.typed)) previousDomain).typed)
      nextA nextB appliedFn appliedArg contextRead sameA sameB rfl sameArg currentTerm finalType
    have valueRead : ((appliedFn.relabelContext contextRead).relabel rfl fnType) =
        (((headFn.substitute lift).relabel rfl (readFn.trans fnType)).relabelContext contextRead) := by
      rw [← TermDerivation.relabelContext_relabel, TermDerivation.relabel_trans]
    have argumentRead : ((appliedArg.relabelContext contextRead).relabel sameArg sameA) =
        ((appliedArg.relabel sameArg sameA).relabelContext contextRead) :=
      (TermDerivation.relabelContext_relabel appliedArg contextRead sameArg sameA).symm
    have operands : TermDerivation.apply nextA nextB ((appliedFn.relabelContext contextRead).relabel rfl fnType)
        ((appliedArg.relabelContext contextRead).relabel sameArg sameA) = relabeled := calc
      _ = TermDerivation.apply nextA nextB
          (((headFn.substitute lift).relabel rfl (readFn.trans fnType)).relabelContext contextRead)
          ((appliedArg.relabelContext contextRead).relabel sameArg sameA) :=
        congrArg (fun fn => TermDerivation.apply nextA nextB fn
          ((appliedArg.relabelContext contextRead).relabel sameArg sameA)) valueRead
      _ = _ := congrArg (TermDerivation.apply nextA nextB
        (((headFn.substitute lift).relabel rfl (readFn.trans fnType)).relabelContext contextRead)) argumentRead
    have transported : (retag.relabel currentTerm finalType) = relabeled :=
      (TermDerivation.relabelContext_relabel lexical contextRead currentTerm finalType).symm.trans
        (declared.trans operands)
    exact (TermDerivation.relabelContext_relabel lexical contextRead currentTerm laterType).trans
      ((TermDerivation.relabel_trans currentTerm rfl finalType finalRead retag).symm.trans
        (congrArg (fun tree => tree.relabel rfl finalRead) transported))
  change TermStructuralEq _ (TermDerivation.readPiHead target nextDomain nextCodomain (argument.substitute map))
  rw [leftRead]
  apply moved.trans
  change TermStructuralEq (lexical.relabel currentTerm laterType |>.relabelContext contextRead) _
  rw [rightRead]
  exact (TermStructuralEq.apply nextA nextB fnRead argRead).relabel rfl finalRead

/-- Reverse reading preserves the actual local sequent product exchange. -/
theorem piHeadExchange_reads {A : Ty n} {B : Ty (n+1)} {a : Term n} {f : Sub n m}
    (base : WellFormed Γ) (target : WellFormed Δ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (argument : Proof Γ a A) (map : SubstitutionProof Γ Δ f) :
    TermStructuralEq
      ((((Proof.piHead base domain codomain argument).substitute (map.lift target (.pi domain codomain))).relabel
          (HoTTSequent.piHead_exchange f A B a) (piHead_result_exchange f B a)).relabelContext
            (congrArg (Context.snoc Δ) (piPrincipal_substitute f A B))).toTermDerivation
      (Proof.reindexPiHead target domain codomain argument map).toTermDerivation := by
  rw [Proof.toTermDerivation_relabelContext, Proof.toTermDerivation_relabels]
  change TermStructuralEq
    ((((TermDerivation.readPiHead base domain codomain argument.toTermDerivation).substitute
        (map.lift target (.pi domain codomain)).toTermTuple).relabel
          (HoTTSequent.piHead_exchange f A B a) (piHead_result_exchange f B a)).relabelContext
            (congrArg (Context.snoc Δ) (piPrincipal_substitute f A B)))
    (TermDerivation.readPiHead target (domain.substitute map.toTermTuple.typed)
      (codomain.substitute (map.toTermTuple.lift target domain).typed) (argument.toTermDerivation.substitute map.toTermTuple))
  rw [SubstitutionProof.toTermTuple_lift]
  exact readPiHead_exchange base target domain codomain argument.toTermDerivation map.toTermTuple

end SyntacticCwF.HoTTSequent
