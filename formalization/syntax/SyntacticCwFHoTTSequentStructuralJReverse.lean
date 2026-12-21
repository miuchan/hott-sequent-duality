import SyntacticCwFHoTTSequentStructuralReverseCongruence
import SyntacticCwFHoTTSequentStructuralReverseLiftSquare

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub)
open RawBinders (Expr Substitution)

section Branch

variable {n m : Nat} {Γ : Context n} {Δ : Context m} {A P : Ty n} {Q : Ty m} {map : Sub n m}
  (tuple : TermTuple Γ Δ map) (base : WellFormed Γ) (target : WellFormed Δ)
  (domain : Formed Γ A) (principal : Formed Γ P) (newPrincipal : Formed Δ Q)
  (principalRead : P.substitute map = Q)

include principalRead in
/-- The diagonal branch of a based eliminator opens one actual
    parameter. Lift the principal projection square through this
    dependent parameter, comparing the complete typed branch tuples. -/
theorem jHeadBranchSquare :
    TransportedTupleEq
      ((((TermTuple.project principal).lift (.snoc base principal) domain).compose
        ((tuple.lift target principal).lift (.snoc target (principal.substitute tuple.typed))
          (domain.substitute (TermTuple.project principal).typed))))
      (((tuple.lift target domain).compose
        ((TermTuple.project newPrincipal).lift (.snoc target newPrincipal) (domain.substitute tuple.typed)))) :=
  (projectionLiftSquare tuple target principal newPrincipal principalRead).liftCompose
    (.snoc base principal) (.snoc target (principal.substitute tuple.typed))
    target (.snoc target newPrincipal) domain

end Branch

section Transported

variable {n : Nat} {Γ Δ : Context n}

structure TransportedTermEq {a b : Term n} {A B : Ty n}
    (first : TermDerivation Γ a A) (next : TermDerivation Δ b B) where
  context : Γ = Δ
  term : a = b
  type : A = B
  structural : TermStructuralEq ((first.relabelContext context).relabel term type) next

namespace TransportedTermEq

variable {a b c : Term n} {A B C : Ty n}

theorem exactEq {first next : TermDerivation Γ a A} (same : first = next) :
    TransportedTermEq first next := ⟨rfl, rfl, rfl, same ▸ .refl first⟩

theorem sameIndices {first next : TermDerivation Γ a A} (same : TransportedTermEq first next) :
    TermStructuralEq first next := same.structural

theorem ordinary {first next : TermDerivation Γ a A} (same : TermStructuralEq first next) :
    TransportedTermEq first next := ⟨rfl, rfl, rfl, same⟩

theorem relabel {first : TermDerivation Γ a A} (term : a = b) (type : A = B) :
    TransportedTermEq first (first.relabel term type) := ⟨rfl, term, type, .refl _⟩

theorem relabelContext (first : TermDerivation Γ a A) (same : Γ = Δ) :
    TransportedTermEq first (first.relabelContext same) := ⟨same, rfl, rfl, .refl _⟩

theorem symm {first : TermDerivation Γ a A} {next : TermDerivation Δ b B}
    (same : TransportedTermEq first next) : TransportedTermEq next first := by
  rcases same with ⟨rfl, rfl, rfl, law⟩
  exact ⟨rfl, rfl, rfl, law.symm⟩

theorem trans {Θ : Context n} {first : TermDerivation Γ a A} {middle : TermDerivation Δ b B} {next : TermDerivation Θ c C}
    (same : TransportedTermEq first middle) (after : TransportedTermEq middle next) : TransportedTermEq first next := by
  rcases same with ⟨rfl, rfl, rfl, left⟩
  rcases after with ⟨rfl, rfl, rfl, right⟩
  exact ⟨rfl, rfl, rfl, left.trans right⟩

theorem substitute {source : Context m} {f g : Sub m n} {first : TermTuple source Γ f} {next : TermTuple source Δ g}
    (same : TransportedTupleEq first next) {a : Term m} {A : Ty m} (tree : TermDerivation source a A) :
    TransportedTermEq (tree.substitute first) (tree.substitute next) :=
  ⟨same.context, congrArg (fun s => a.substitute s) same.map,
    congrArg (fun s => A.substitute s) same.map, same.substitute tree⟩

theorem fusion {m k : Nat} {M : Context m} {K : Context k} {f : Sub m k} {g : Sub k n}
    {a : Term m} {A : Ty m} (tree : TermDerivation M a A) (first : TermTuple M K f) (next : TermTuple K Γ g) :
    TransportedTermEq ((tree.substitute first).substitute next) (tree.substitute (.compose first next)) :=
  ⟨rfl, Expr.substitute_comp f g a, Expr.substitute_comp f g A, .fusion tree first next⟩

theorem substituteRight {m : Nat} {M : Context m} {map : Sub n m} {first next : TermDerivation Γ a A}
    (same : TransportedTermEq first next) (tuple : TermTuple Γ M map) :
    TransportedTermEq (first.substitute tuple) (next.substitute tuple) :=
  ⟨rfl, rfl, rfl, .substitute same.structural (.refl _)⟩

/-- The raw J node respects related branch and endpoint terms across the
    exact equal context, domain and motive indices. -/
theorem j {A A' : Ty n} {C C' : Ty (n+3)} {branch branch' : Term (n+1)}
    {a a' b b' p p' : Term n}
    (type : Formed Γ A) (type' : Formed Δ A')
    (motive : Formed (identityContext Γ A) C) (motive' : Formed (identityContext Δ A') C')
    {method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A))}
    {method' : TermDerivation (Δ.snoc A') branch' (C'.substitute (HoTTRaw.identityDiagonal A'))}
    {left : TermDerivation Γ a A} {left' : TermDerivation Δ a' A'}
    {right : TermDerivation Γ b A} {right' : TermDerivation Δ b' A'}
    {path : TermDerivation Γ p (HoTTRaw.identity A a b)}
    {path' : TermDerivation Δ p' (HoTTRaw.identity A' a' b')}
    (sameMotive : C = C')
    (sameMethod : TransportedTermEq method method') (sameLeft : TransportedTermEq left left')
    (sameRight : TransportedTermEq right right') (samePath : TransportedTermEq path path') :
    TransportedTermEq (.j type motive method left right path) (.j type' motive' method' left' right' path') := by
  rcases sameLeft with ⟨rfl, rfl, rfl, leftEq⟩
  cases sameMotive
  rcases sameRight with ⟨_, rfl, _, rightEq⟩
  rcases samePath with ⟨_, rfl, _, proofEq⟩
  rcases sameMethod with ⟨_, rfl, _, methodEq⟩
  exact ordinary (.j type motive methodEq leftEq rightEq proofEq)

end TransportedTermEq
end Transported

section Exchange

open TransportedTermEq
variable {n m : Nat} {Γ : Context n} {Δ : Context m} {A : Ty n} {C : Ty (n+3)}
  {branch : Term (n+1)} {a b : Term n} {f : Sub n m}

private theorem relatedProjectionTerm {P : Ty n} {Q : Ty m} (base : WellFormed Δ)
    (old : Formed Γ P) (new : Formed Δ Q) (u : TermTuple Γ Δ f) (eq : P.substitute f = Q)
    {x : Term n} {T : Ty n} (tree : TermDerivation Γ x T) :
    TransportedTermEq ((tree.substitute (.project old)).substitute (u.lift base old))
      ((tree.substitute u).substitute (.project new)) :=
  (TransportedTermEq.fusion tree (.project old) (u.lift base old)).trans
    ((TransportedTermEq.substitute (projectionLiftSquare u base old new eq) tree).trans
      (TransportedTermEq.fusion tree u (.project new)).symm)

private theorem relatedPrincipal {P : Ty n} {Q : Ty m}
    (base : WellFormed Γ) (target : WellFormed Δ)
    (old : Formed Γ P) (new : Formed Δ Q) (u : TermTuple Γ Δ f) (eq : P.substitute f = Q) :
    TransportedTermEq ((principalVariable base old).substitute (u.lift target old))
      (principalVariable target new) := by
  cases eq
  exact (TransportedTermEq.relabel rfl (reindex_projection P f)).trans
    (TransportedTermEq.ordinary (.newest_lift base target old u))

/-- Reverse reading of the actual J head commutes with its written
    principal lift. The proof uses only the lexical J substitution
    generator and the projection-variable laws of the structural tuple. -/
theorem reverseJHeadExchange (base : WellFormed Γ) (target : WellFormed Δ) (type : Formed Γ A)
    (motive : Formed (identityContext Γ A) C)
    (method : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : Proof Γ a A) (next : Proof Γ b A) (map : SubstitutionProof Γ Δ f) :
    TermStructuralEq
      ((((Proof.jHead base type motive method first next).substitute
          (map.lift target (.identity type first.read next.read))).relabel
          (HoTTSequent.jHead_exchange f A C branch a b) (jHead_result_exchange f C a b)).relabelContext
            (congrArg (Context.snoc Δ) (substitute_identityType A a b f))).toTermDerivation
      (Proof.reindexJHead base target type motive method first next map).toTermDerivation := by
  let P := HoTTRaw.identity A a b
  let Q := HoTTRaw.identity (A.substitute f) (a.substitute f) (b.substitute f)
  let PAt : Formed Γ P := .identity type first.read next.read
  let QAt : Formed Δ Q := .identity (type.substitute map.read) ((first.substitute map).read) ((next.substitute map).read)
  let sameP : P.substitute f = Q := substitute_identityType A a b f
  let p := projection n
  let q := projection m
  let baseP := WellFormed.snoc base PAt
  let baseQ := WellFormed.snoc target QAt
  let pp := TermTuple.project PAt
  let qq := TermTuple.project QAt
  let u := map.toTermTuple
  let outer := u.lift target PAt
  let baseMoved := WellFormed.snoc target (PAt.substitute u.typed)
  let typeP := type.substitute pp.typed
  let motiveP := motive.substitute (identityContext_lift base baseP type pp.typed)
  let bodyP := method.toTermDerivation.substitute (pp.lift baseP type)
  have bodyPRead : (C.substitute (HoTTRaw.identityDiagonal A)).substitute p.lift =
      (C.substitute (p.under 3)).substitute (HoTTRaw.identityDiagonal (A.substitute p)) := by
    rw [Expr.substitute_comp, Expr.substitute_comp, HoTTRaw.identityDiagonal_exchange]
  let branchP := bodyP.relabel rfl bodyPRead
  let leftP := first.toTermDerivation.substitute pp
  let rightP := next.toTermDerivation.substitute pp
  let pathP := (principalVariable base PAt).relabel rfl (substitute_identityType A a b p)
  let core := TermDerivation.j typeP motiveP branchP leftP rightP pathP
  have coreRead : (C.substitute (p.under 3)).substitute
      (identityArguments (a.substitute p) (b.substitute p) (newest n)) =
        C.substitute (HoTTRaw.identityEndpoints a b) := by
    rw [Expr.substitute_comp, identityHead_arguments]
  have sourceRead : (Proof.jHead base type motive method first next).toTermDerivation =
      core.relabel rfl coreRead := rfl
  let changed := TermDerivation.jReindexed typeP motiveP branchP leftP rightP pathP baseMoved outer
  have jChanged : TransportedTermEq (core.substitute outer) changed :=
    ⟨rfl, _, _, .j_substitute typeP motiveP branchP leftP rightP pathP baseMoved outer⟩
  let typeNew := type.substitute u.typed
  let motiveNew := motive.substitute (identityContext_lift base target type u.typed)
  let methodNewRaw := method.toTermDerivation.substitute (u.lift target type)
  have methodNewRead : (C.substitute (HoTTRaw.identityDiagonal A)).substitute f.lift =
      (C.substitute (f.under 3)).substitute (HoTTRaw.identityDiagonal (A.substitute f)) := by
    rw [Expr.substitute_comp, Expr.substitute_comp, HoTTRaw.identityDiagonal_exchange]
  let methodNew := methodNewRaw.relabel rfl methodNewRead
  let leftNew := first.toTermDerivation.substitute u
  let rightNew := next.toTermDerivation.substitute u
  let typeQ := typeNew.substitute qq.typed
  let motiveQ := motiveNew.substitute (identityContext_lift target baseQ typeNew qq.typed)
  let bodyQ := methodNew.substitute (qq.lift baseQ typeNew)
  have bodyQRead :
      ((C.substitute (f.under 3)).substitute (HoTTRaw.identityDiagonal (A.substitute f))).substitute q.lift =
      ((C.substitute (f.under 3)).substitute (q.under 3)).substitute
        (HoTTRaw.identityDiagonal ((A.substitute f).substitute q)) := by
    rw [Expr.substitute_comp (HoTTRaw.identityDiagonal (A.substitute f)) q.lift (C.substitute (f.under 3)),
      Expr.substitute_comp (q.under 3) (HoTTRaw.identityDiagonal ((A.substitute f).substitute q)) (C.substitute (f.under 3)),
      HoTTRaw.identityDiagonal_exchange]
  let branchQ := bodyQ.relabel rfl bodyQRead
  let leftQ := leftNew.substitute qq
  let rightQ := rightNew.substitute qq
  let pathQ := (principalVariable target QAt).relabel rfl
    (substitute_identityType (A.substitute f) (a.substitute f) (b.substitute f) q)
  let result := TermDerivation.j typeQ motiveQ branchQ leftQ rightQ pathQ
  have resultRead : ((C.substitute (f.under 3)).substitute (q.under 3)).substitute
      (identityArguments ((a.substitute f).substitute q) ((b.substitute f).substitute q) (newest m)) =
      (C.substitute (f.under 3)).substitute (HoTTRaw.identityEndpoints (a.substitute f) (b.substitute f)) := by
    rw [Expr.substitute_comp, identityHead_arguments]
  have targetRead : (Proof.reindexJHead base target type motive method first next map).toTermDerivation =
      result.relabel rfl resultRead := by
    unfold Proof.reindexJHead
    simp only [Proof.toTermDerivation]
    have branchReadLiteral := Proof.toTermDerivation_relabels
      (method.substitute (map.lift target type)) rfl methodNewRead
    rw [branchReadLiteral]
    simp only [Proof.toTermDerivation, SubstitutionProof.toTermTuple_lift]
    rfl
  have leftBranch := (TransportedTermEq.fusion method.toTermDerivation (pp.lift baseP type)
    (outer.lift baseMoved typeP)).trans
    ((TransportedTermEq.substitute
      (jHeadBranchSquare u base target type PAt QAt sameP) method.toTermDerivation).trans
      (TransportedTermEq.fusion method.toTermDerivation (u.lift target type) (qq.lift baseQ typeNew)).symm)
  have matchC : ((C.substitute (p.under 3)).substitute (f.lift.under 3)) =
      ((C.substitute (f.under 3)).substitute (q.under 3)) := by
    rw [Expr.substitute_comp, Expr.substitute_comp, ← Substitution.under_thenDo, ← Substitution.under_thenDo,
      projection_exchange]
  have operands : TransportedTermEq changed result := by
    unfold changed TermDerivation.jReindexed result
    apply TransportedTermEq.j _ _ _ _ matchC
    · unfold branchP branchQ bodyQ methodNew bodyP methodNewRaw
      rw [TermDerivation.substitute_relabel, TermDerivation.substitute_relabel]
      exact ((TransportedTermEq.relabel _ _).trans (TransportedTermEq.relabel _ _)).symm.trans
        (leftBranch.trans ((TransportedTermEq.relabel _ _).trans (TransportedTermEq.relabel _ _)))
    · exact relatedProjectionTerm target PAt QAt u sameP first.toTermDerivation
    · exact relatedProjectionTerm target PAt QAt u sameP next.toTermDerivation
    · unfold pathP pathQ
      rw [TermDerivation.substitute_relabel]
      exact ((TransportedTermEq.relabel _ _).trans (TransportedTermEq.relabel _ _)).symm.trans
        ((relatedPrincipal base target PAt QAt u sameP).trans (TransportedTermEq.relabel _ _))
  have sourceExpansion :
      TransportedTermEq (core.substitute outer)
        ((((Proof.jHead base type motive method first next).substitute (map.lift target PAt)).relabel
          (HoTTSequent.jHead_exchange f A C branch a b) (jHead_result_exchange f C a b)).relabelContext
            (congrArg (Context.snoc Δ) sameP)).toTermDerivation := by
    rw [Proof.toTermDerivation_relabelContext, Proof.toTermDerivation_relabels]
    simp only [Proof.toTermDerivation, SubstitutionProof.toTermTuple_lift]
    change TransportedTermEq (core.substitute outer)
      ((((Proof.jHead base type motive method first next).toTermDerivation.substitute outer).relabel _ _).relabelContext _)
    rw [sourceRead]
    have staged : TransportedTermEq (core.substitute outer) ((core.relabel rfl coreRead).substitute outer) :=
      (TransportedTermEq.relabel rfl _).trans
        (TransportedTermEq.exactEq (TermDerivation.substitute_relabel rfl coreRead core outer).symm)
    exact staged.trans ((TransportedTermEq.relabel _ _).trans (TransportedTermEq.relabelContext _ _))
  rw [targetRead]
  exact (sourceExpansion.symm.trans (jChanged.trans (operands.trans (TransportedTermEq.relabel _ _)))).sameIndices

end Exchange
end SyntacticCwF.HoTTSequent
