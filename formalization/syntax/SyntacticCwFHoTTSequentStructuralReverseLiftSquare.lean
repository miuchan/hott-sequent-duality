import SyntacticCwFHoTTSequentStructuralEliminatorInverse

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)

variable {n m : Nat} {Γ : Context n} {Δ E : Context m}

/-- A proof-relevant tuple comparison transported across its exact target
    context and raw map. The last field is the generated structural relation. -/
structure TransportedTupleEq {f g : Sub n m} (first : TermTuple Γ Δ f) (next : TermTuple Γ E g) where
  context : Δ = E
  map : f = g
  structural : TermTupleEq ((first.relabelTarget context).relabel map) next

private theorem TermTuple.relabel_trans {f g h : Sub n m} (tuple : TermTuple Γ Δ f) (same : f = g) (after : g = h) :
    (tuple.relabel same).relabel after = tuple.relabel (same.trans after) := by
  cases same
  cases after
  rfl

private theorem TermTuple.relabelTarget_trans {X Y : Context m} {f : Sub n m} (tuple : TermTuple Γ Δ f)
    (same : Δ = X) (after : X = Y) :
    (tuple.relabelTarget same).relabelTarget after = tuple.relabelTarget (same.trans after) := by
  cases same
  cases after
  rfl

private theorem TermTuple.relabelTarget_map {X : Context m} {f g : Sub n m} (tuple : TermTuple Γ Δ f)
    (map : f = g) (context : Δ = X) :
    (tuple.relabel map).relabelTarget context = (tuple.relabelTarget context).relabel map := by
  cases map
  cases context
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

private theorem TermTuple.project_relabelType {A B : Ty m} (same : A = B) (first : Formed Δ A) (next : Formed Δ B) :
    (TermTuple.project first).relabelTarget (congrArg (Context.snoc Δ) same) = TermTuple.project next := by
  cases same
  rfl

/-- The actual square of a projection and a lifted tuple. Its second
    route can use a literally equal presentation of the lifted type. -/
theorem projectionLiftSquare {P : Ty n} {Q : Ty m} {map : Sub n m} (tuple : TermTuple Γ Δ map)
    (target : WellFormed Δ) (type : Formed Γ P) (newType : Formed Δ Q) (typeRead : P.substitute map = Q) :
    TransportedTupleEq ((TermTuple.project type).compose (tuple.lift target type)) (tuple.compose (.project newType)) := by
  let context := congrArg (Context.snoc Δ) typeRead
  refine ⟨context, projection_exchange map, ?_⟩
  have moved := (TermTupleEq.projection_lift tuple target type).relabelTarget context rfl
  rw [TermTuple.relabelTarget_map, TermTuple.relabel_trans] at moved
  have rightRead : (tuple.compose (.project (type.substitute tuple.typed))).relabelTarget context =
      tuple.compose (.project newType) := by
    rw [← TermTuple.compose_relabelTarget, TermTuple.project_relabelType typeRead _ newType]
  rw [rightRead] at moved
  exact moved

section LiftCompose

variable {p q k : Nat} {X : Context p} {Y : Context q} {T U : Context k}
variable {f : Sub n p} {g : Sub p k} {a : Sub n q} {b : Sub q k}

/-- Lift both composed routes of a related typed square. Each route
    extends the local domain and retains its actual component terms. -/
theorem TransportedTupleEq.liftCompose {A : Ty n}
    {first : TermTuple Γ X f} {next : TermTuple X T g} {left : TermTuple Γ Y a} {right : TermTuple Y U b}
    (same : TransportedTupleEq (first.compose next) (left.compose right))
    (leftBase : WellFormed X) (leftEnd : WellFormed T) (rightBase : WellFormed Y) (rightEnd : WellFormed U)
    (type : Formed Γ A) :
    TransportedTupleEq
      ((first.lift leftBase type).compose (next.lift leftEnd (type.substitute first.typed)))
      ((left.lift rightBase type).compose (right.lift rightEnd (type.substitute left.typed))) := by
  obtain ⟨rfl, eq, related⟩ := same
  let firstContext := congrArg (Context.snoc T) (Expr.substitute_comp f g A)
  let secondContext := congrArg (fun map => T.snoc (A.substitute map)) eq
  let finalContext := congrArg (Context.snoc T) (Expr.substitute_comp a b A).symm
  let firstMap := (Substitution.lift_thenDo f g).symm
  let secondMap := congrArg Substitution.lift eq
  let finalMap := Substitution.lift_thenDo a b
  refine ⟨(firstContext.trans secondContext).trans finalContext, (firstMap.trans secondMap).trans finalMap, ?_⟩
  have firstStep := (TermTupleEq.lift_compose first next leftBase leftEnd type).relabelTarget secondContext secondMap
  rw [TermTuple.relabelTarget_map, TermTuple.relabelTarget_trans, TermTuple.relabel_trans] at firstStep
  have lifted := TermTupleEq.lift_congr leftEnd type related
  rw [TermTuple.lift_relabel] at lifted
  have rightStep := TermTupleEq.lift_compose left right rightBase rightEnd type
  have moved := (firstStep.trans (lifted.trans rightStep.symm)).relabelTarget finalContext finalMap
  rw [TermTuple.relabelTarget_map, TermTuple.relabelTarget_trans, TermTuple.relabel_trans,
    TermTuple.relabelTarget_map, TermTuple.relabelTarget_trans, TermTuple.relabel_trans] at moved
  exact moved

end LiftCompose

/-- Related tuples induce related substitutions of the same intrinsic
    term tree after its exact context and annotation reads are restored. -/
theorem TransportedTupleEq.substitute {f g : Sub n m} {first : TermTuple Γ Δ f} {next : TermTuple Γ E g}
    (same : TransportedTupleEq first next) {a : Term n} {A : Ty n} (tree : TermDerivation Γ a A) :
    TermStructuralEq (((tree.substitute first).relabelContext same.context).relabel
      (congrArg (fun map => a.substitute map) same.map) (congrArg (fun map => A.substitute map) same.map))
      (tree.substitute next) := by
  rw [← TermDerivation.substitute_relabelTarget, TermDerivation.substitute_relabel_map tree (first.relabelTarget same.context) same.map]
  exact .substitute (.refl tree) same.structural

end SyntacticCwF.HoTTSequent
