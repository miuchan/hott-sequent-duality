import CubicalMixedConfluence

namespace NatCubical.SimpleFunctions

deriving instance DecidableEq for Ty

def Var.position : Var Γ A → Nat
  | .here => 0
  | .there name => name.position + 1

private theorem Var.position_injective {left right : Var Γ A} (same : left.position = right.position) :
    left = right := by
  induction left with
  | here =>
    cases right with
    | here => rfl
    | there _ => simp [Var.position] at same
  | there left ih =>
    cases right with
    | here => simp [Var.position] at same
    | there right =>
      have child := ih (Nat.succ.inj same)
      exact congrArg Var.there child

mutual
  /-- The ordered shape keeps the hidden application domain and native arity.
      Typing certificates contribute no equality data. -/
  private inductive Shape (d : Nat) where
    | var (position : Nat)
    | lam (body : Shape d)
    | app (domain : Ty) (function argument : Shape d)
    | native (arity : Nat) (code : BoundSides.Expr arity d) (args : Shapes d)
  private inductive Shapes (d : Nat) where
    | nil
    | cons (head : Shape d) (tail : Shapes d)
end

deriving instance DecidableEq for Shape, Shapes

private def Shapes.ofList : List (Shape d) → Shapes d
  | [] => .nil
  | head :: tail => .cons head (ofList tail)

private theorem Shapes.ofList_injective {left right : List (Shape d)} (same : Shapes.ofList left = Shapes.ofList right) :
    left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp [Shapes.ofList] at same ⊢
  | cons head tail ih =>
    cases right with
    | nil => simp [Shapes.ofList] at same
    | cons first rest =>
      have ⟨headEq, tailEq⟩ := Shapes.cons.inj same
      rw [headEq, ih tailEq]

private def Term.shape : Term Γ d A → Shape d
  | .var name => .var name.position
  | .lam body => .lam body.shape
  | @Term.app Γ d A B function argument => .app A function.shape argument.shape
  | @Term.natOp arity d Γ code _ args =>
    .native arity code (Shapes.ofList (List.ofFn (fun i => (args i).shape)))

private theorem Term.shape_injective {left right : Term Γ d A} (same : left.shape = right.shape) :
    left = right := by
  induction left with
  | var name =>
    cases right <;> simp [Term.shape] at same
    exact congrArg Term.var (Var.position_injective same)
  | lam body ih =>
    cases right <;> simp [Term.shape] at same
    exact congrArg Term.lam (ih same)
  | app function argument ihFunction ihArgument =>
    cases right <;> simp [Term.shape] at same
    obtain ⟨domains, functions, arguments⟩ := same
    cases domains
    rw [ihFunction functions, ihArgument arguments]
  | natOp code typed args ih =>
    cases right <;> simp [Term.shape] at same
    obtain ⟨arities, codes, arguments⟩ := same
    cases arities
    cases codes
    apply congrArg (Term.natOp code typed)
    funext i
    apply ih i
    have lists := Shapes.ofList_injective arguments
    have atIndex := congrArg (fun values => values[i.val]?) lists
    simpa [List.getElem?_ofFn, i.isLt] using atIndex

/-- Decides literal equality of typed simple terms, with proof fields erased. -/
def termDecidableEq : DecidableEq (Term Γ d A) := fun left right =>
  decidable_of_iff (left.shape = right.shape) ⟨Term.shape_injective, congrArg Term.shape⟩

/-- Decides whether two terms have a common reduct under the mixed relation. -/
def checkSpliceMixedJoin (left right : Term Γ d A) : Bool :=
  @decide _ (termDecidableEq (normalizeSpliceMixed left).result (normalizeSpliceMixed right).result)

theorem checkSpliceMixedJoin_iff (left right : Term Γ d A) :
    checkSpliceMixedJoin left right = true ↔ SpliceMixedJoin left right := by
  rw [spliceMixedJoin_iff_normalForms_eq]
  unfold checkSpliceMixedJoin
  simp only [decide_eq_true_eq]

namespace Examples

private def openNat : Term [.nat] 0 .nat := .var .here

private def projection : Term [.nat] 0 .nat :=
  .natOp (.var (0 : Fin 1)) (.var 0) (fun _ => openNat)

#guard checkSpliceMixedJoin (.app (.lam (.var .here)) projection) projection
#guard !(checkSpliceMixedJoin projection openNat)

example : SimpleEq [] projection openNat := .input _ _

end Examples

end NatCubical.SimpleFunctions
