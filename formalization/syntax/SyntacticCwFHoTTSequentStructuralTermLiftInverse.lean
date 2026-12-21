import SyntacticCwFHoTTSequentStructuralTermInverse

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)

variable {n m k : Nat} {Γ : Context n} {Δ : Context m}

private theorem TermTuple.relabel_trans {f g h : Sub n m} (tuple : TermTuple Γ Δ f)
    (first : f = g) (next : g = h) : (tuple.relabel first).relabel next = tuple.relabel (first.trans next) := by
  cases first
  cases next
  rfl

private theorem TermTuple.relabelTarget_trans {X Y : Context m} {f : Sub n m} (tuple : TermTuple Γ Δ f)
    (first : Δ = X) (next : X = Y) :
    (tuple.relabelTarget first).relabelTarget next = tuple.relabelTarget (first.trans next) := by
  cases first
  cases next
  rfl

private theorem TermTuple.relabelTarget_map {X : Context m} {f g : Sub n m} (tuple : TermTuple Γ Δ f)
    (map : f = g) (target : Δ = X) :
    (tuple.relabel map).relabelTarget target = (tuple.relabelTarget target).relabel map := by
  cases map
  cases target
  rfl

private theorem TermTuple.compose_relabelTarget {X Y : Context k} {f : Sub n m} {g : Sub m k}
    (first : TermTuple Γ Δ f) (next : TermTuple Δ X g) (same : X = Y) :
    first.compose (next.relabelTarget same) = (first.compose next).relabelTarget same := by
  cases same
  rfl

private theorem TermTuple.lift_relabel {f g : Sub n m} {A : Ty n} (tuple : TermTuple Γ Δ f)
    (same : f = g) (target : WellFormed Δ) (type : Formed Γ A) :
    (tuple.relabel same).lift target type =
      ((tuple.lift target type).relabelTarget (congrArg (fun map => Δ.snoc (A.substitute map)) same)).relabel
        (congrArg Substitution.lift same) := by
  cases same
  rfl

theorem TermTuple.lift_relabelTarget {X : Context m} {f : Sub n m} {A : Ty n} (tuple : TermTuple Γ Δ f)
    (same : Δ = X) (before : WellFormed Δ) (after : WellFormed X) (type : Formed Γ A) :
    (tuple.relabelTarget same).lift after type =
      (tuple.lift before type).relabelTarget (congrArg (fun ctx => ctx.snoc (A.substitute f)) same) := by
  cases same
  rfl

/-- Context transport and exact term/type transport commute. -/
theorem TermDerivation.relabelContext_relabel {X : Context n} {a b : Term n} {A B : Ty n} (tree : TermDerivation Γ a A)
    (context : Γ = X) (term : a = b) (type : A = B) :
    (tree.relabel term type).relabelContext context = (tree.relabelContext context).relabel term type := by
  cases context
  cases term
  cases type
  rfl

/-- Move the congruence along the established equalities of a tuple's
    target context and raw map. -/
theorem TermTupleEq.relabelTarget {X : Context m} {f g : Sub n m} {first next : TermTuple Γ Δ f}
    (comparison : TermTupleEq first next) (target : Δ = X) (map : f = g) :
    TermTupleEq ((first.relabelTarget target).relabel map) ((next.relabelTarget target).relabel map) := by
  cases target
  cases map
  exact comparison

/-- Substitution through the relabelled target is literal context transport. -/
theorem TermDerivation.substitute_relabelTarget {X : Context m} {a : Term n} {A : Ty n} {f : Sub n m}
    (term : TermDerivation Γ a A) (tuple : TermTuple Γ Δ f) (context : Δ = X) :
    term.substitute (tuple.relabelTarget context) = (term.substitute tuple).relabelContext context := by
  cases context
  rfl

/-- A concrete term tuple followed by a return tuple that is certified as
    identity in the generated structural rules. -/
structure TupleRetraction {f : Sub n m} {g : Sub m n} (base : WellFormed Γ)
    (first : TermTuple Γ Δ f) (back : TermTuple Δ Γ g) where
  cancels : f.thenDo g = Expr.var
  structural : TermTupleEq ((first.compose back).relabel cancels) (.identity base)

namespace TupleRetraction

/-- The base retraction starts with the original projection and the
    section of the actual supplied term. -/
theorem projectionSection {P : Ty n} {a : Term n} (base : WellFormed Γ) (type : Formed Γ P) (term : TermDerivation Γ a P) :
    TupleRetraction base (TermTuple.project type) (TermTuple.termSection base type term) :=
  ⟨Substitution.projection_section a, .projection_section base type term⟩

variable {f : Sub n m} {g : Sub m n} {base : WellFormed Γ} {first : TermTuple Γ Δ f} {back : TermTuple Δ Γ g}
  (data : TupleRetraction base first back)

include data in
/-- The return context after one pair of lifts has the original type,
    by fusion and the exact retraction of the old map. -/

theorem liftedType (A : Ty n) : (A.substitute f).substitute g = A :=
  (Expr.substitute_comp f g A).trans
    ((congrArg (fun map => A.substitute map) data.cancels).trans A.substitute_identity)

/-- Lift the return tuple and restore its original context by the previous
    exact type equation. -/
def liftedBack {A : Ty n} (type : Formed Γ A) : TermTuple (Δ.snoc (A.substitute f)) (Γ.snoc A) g.lift :=
  (back.lift base (type.substitute first.typed)).relabelTarget (congrArg (Context.snoc Γ) (data.liftedType A))

/-- Lift a concrete structural retraction across an arbitrary dependent
    type. The proof uses composition of lifted tuples, the old structural
    comparison under its binder, and lift of identity. -/
theorem lift {A : Ty n} (middle : WellFormed Δ) (type : Formed Γ A) :
    TupleRetraction (.snoc base type) (first.lift middle type) (data.liftedBack type) := by
  let c₁ := congrArg (Context.snoc Γ) (Expr.substitute_comp f g A)
  let c₂ := congrArg (fun map => Γ.snoc (A.substitute map)) data.cancels
  let c₃ := congrArg (Context.snoc Γ) (Expr.substitute_identity A)
  let r₁ := (Substitution.lift_thenDo f g).symm
  let r₂ := congrArg Substitution.lift data.cancels
  let r₃ := Substitution.lift_identity (S := signature) (n := n)
  refine ⟨(r₁.trans r₂).trans r₃, ?_⟩
  have compose := (TermTupleEq.lift_compose first back middle base type).relabelTarget c₂ r₂
  rw [TermTuple.relabelTarget_map, TermTuple.relabelTarget_trans, TermTuple.relabel_trans] at compose
  have previous := TermTupleEq.lift_congr base type data.structural
  rw [TermTuple.lift_relabel] at previous
  have normalized := (compose.trans previous).relabelTarget c₃ r₃
  rw [TermTuple.relabelTarget_map, TermTuple.relabelTarget_trans, TermTuple.relabel_trans] at normalized
  unfold liftedBack
  rw [TermTuple.compose_relabelTarget]
  exact normalized.trans (.lift_identity base type)

/-- A term weakened along the original tuple and reindexed along its
    structural return tuple recovers its original tree. -/
theorem term {A : Ty n} {a : Term n} (tree : TermDerivation Γ a A) :
    TermStructuralEq (((tree.substitute first).substitute back).relabel
      ((Expr.substitute_comp f g a).trans ((congrArg (fun map => a.substitute map) data.cancels).trans a.substitute_identity))
      (data.liftedType A)) tree := by
  let termRead := (congrArg (fun map => a.substitute map) data.cancels).trans a.substitute_identity
  let typeRead := (congrArg (fun map => A.substitute map) data.cancels).trans A.substitute_identity
  have fused := (TermStructuralEq.fusion tree first back).relabel termRead typeRead
  rw [TermDerivation.relabel_trans] at fused
  have discharged := (TermStructuralEq.substitute (.refl tree) data.structural).relabel a.substitute_identity A.substitute_identity
  rw [← TermDerivation.substitute_relabel_map, TermDerivation.relabel_trans] at discharged
  exact fused.trans (discharged.trans (.identity base tree))

/-- Two successive return lifts recover the original dependent two-binder
    context by the two literal type returns. -/
theorem liftedBack_twice {A : Ty n} {B : Ty (n+1)} (middle : WellFormed Δ)
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) :
    (data.lift middle domain).liftedBack codomain =
      (((back.lift base (domain.substitute first.typed)).lift
        (.snoc base ((domain.substitute first.typed).substitute back.typed))
        (codomain.substitute (first.lift middle domain).typed)).relabelTarget
          ((congrArg (fun A' => (Γ.snoc A').snoc ((B.substitute f.lift).substitute g.lift)) (data.liftedType A)).trans
            (congrArg (Context.snoc (Γ.snoc A)) ((data.lift middle domain).liftedType B)))) := by
  unfold liftedBack
  rw [TermTuple.lift_relabelTarget, TermTuple.relabelTarget_trans]

include data in

/-- Recover a term after a certified return tuple, allowing the exact
    context return and literal annotation readbacks used by a branch. -/
theorem term_transported {X : Context n} {A : Ty n} {a : Term n} {B : Ty m}
    (tree : TermDerivation Γ a A) (branchRead : A.substitute f = B) (returnTuple : TermTuple Δ X g)
    (contextRead : X = Γ) (tupleRead : returnTuple.relabelTarget contextRead = back)
    (termRead : (a.substitute f).substitute g = a) (typeRead : B.substitute g = A) :
    TermStructuralEq
      (((((tree.substitute first).relabel rfl branchRead).substitute returnTuple).relabelContext contextRead).relabel termRead typeRead)
      tree := by
  rw [TermDerivation.substitute_relabel, TermDerivation.relabelContext_relabel, ← TermDerivation.substitute_relabelTarget,
    tupleRead, TermDerivation.relabel_trans]
  exact data.term tree

end TupleRetraction
end SyntacticCwF.HoTTSequent
