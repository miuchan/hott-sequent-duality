import CubicalFaithfulQuotientSource
import CubicalOpenSourceMixedConfluence

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open BoundSides (CubeSub Dimension)
open ComposedKanInference (Family Term Rows)
open ComposedKanInference.NestedSystems (Expr Lines Points)
open ComposedKanInference.NestedSystems.OpenPrograms

variable {original : Family} {Γ : List Family} {d e f : Nat}

mutual

theorem quoteTerm_reindex : {original : Family} → {d e : Nat} →
    (term : Term original d) → (sub : CubeSub d e) →
    (quoteTerm term).reindex sub = quoteTerm (term.reindex sub)
  | _, _, _, .known _, _ | _, _, _, .given _, _ => rfl
  | _, _, _, .unary _ child, sub => by
    simp only [quoteTerm, Term.reindex, quoteTerm_reindex child sub]
  | _, _, _, .binary _ left right, sub => by
    simp only [quoteTerm, Term.reindex, quoteTerm_reindex left sub, quoteTerm_reindex right sub]
  | _, _, _, .compose _ cap rows, sub => by
    simp only [quoteTerm, Term.reindex, quoteTerm_reindex cap sub, quoteTerms_reindex rows sub]
    rfl

theorem quoteTerms_reindex : {original : Family} → {d e : Nat} →
    (rows : Rows original d) → (sub : CubeSub d e) →
    (quoteTerms rows).reindex sub = quoteTerms (rows.reindex sub)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ line tail, sub => by
    simp only [quoteTerms, Rows.reindex, quoteTerm_reindex line sub.lift, quoteTerms_reindex tail sub]

end

mutual

theorem quoteTerm_compose : {original : Family} → {d e f : Nat} →
    (term : Term original d) → (first : CubeSub d e) → (next : CubeSub e f) →
    ((quoteTerm term).reindex first).reindex next = (quoteTerm term).reindex (first.thenDo next)
  | original, _, _, _, .known field, first, next =>
    congrArg Term.given (rename_compose original.codes.language (quote _ field.code) first next)
  | original, _, _, _, .given code, first, next =>
    congrArg Term.given (rename_compose original.codes.language (quote _ code) first next)
  | _, _, _, _, .unary _ child, first, next => by
    simp only [quoteTerm, Term.reindex, quoteTerm_compose child first next]
  | _, _, _, _, .binary _ left right, first, next => by
    simp only [quoteTerm, Term.reindex, quoteTerm_compose left first next, quoteTerm_compose right first next]
  | original, _, _, _, .compose base cap rows, first, next => by
    have baseEq := rename_compose original.context (quote _ base) first.lift next.lift
    rw [CubeSub.lift_compose] at baseEq
    simp only [quoteTerm, Term.reindex, quoteTerm_compose cap first next, quoteTerms_compose rows first next]
    exact congrArg (fun p => Term.compose p ((quoteTerm cap).reindex (first.thenDo next))
      ((quoteTerms rows).reindex (first.thenDo next))) baseEq

theorem quoteTerms_compose : {original : Family} → {d e f : Nat} →
    (rows : Rows original d) → (first : CubeSub d e) → (next : CubeSub e f) →
    ((quoteTerms rows).reindex first).reindex next = (quoteTerms rows).reindex (first.thenDo next)
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons guard line tail, first, next => by
    have lineEq := quoteTerm_compose line first.lift next.lift
    rw [CubeSub.lift_compose] at lineEq
    simp only [quoteTerms, Rows.reindex, lineEq, quoteTerms_compose tail first next, Dimension.subst_compose]

end

mutual

def quoteExpr : {original : Family} → {d : Nat} → Expr original d → Expr (family original) d
  | _, _, .ordinary term => .ordinary (quoteTerm term)
  | _, _, .unary rule child => .unary (unary rule) (quoteExpr child)
  | _, _, .binary rule left right => .binary (binary rule) (quoteExpr left) (quoteExpr right)
  | _, _, .compose base cap sides => .compose (quote _ base) (quoteExpr cap) (quoteLines sides)
  | _, _, .system base points => .system (quote _ base) (quotePoints points)

def quoteLines : {original : Family} → {d : Nat} → Lines original d → Lines (family original) d
  | _, _, .nil => .nil
  | _, _, .cons guard line tail => .cons guard (quoteExpr line) (quoteLines tail)

def quotePoints : {original : Family} → {d : Nat} → Points original d → Points (family original) d
  | _, _, .nil => .nil
  | _, _, .cons guard point tail => .cons guard (quoteExpr point) (quotePoints tail)

end

mutual

theorem quoteExpr_compose : {original : Family} → {d e f : Nat} →
    (expression : Expr original d) → (first : CubeSub d e) → (next : CubeSub e f) →
    ((quoteExpr expression).reindex first).reindex next = (quoteExpr expression).reindex (first.thenDo next)
  | _, _, _, _, .ordinary term, first, next => congrArg Expr.ordinary (quoteTerm_compose term first next)
  | _, _, _, _, .unary _ child, first, next => by
    simp only [quoteExpr, Expr.reindex, quoteExpr_compose child first next]
  | _, _, _, _, .binary _ left right, first, next => by
    simp only [quoteExpr, Expr.reindex, quoteExpr_compose left first next, quoteExpr_compose right first next]
  | original, _, _, _, .compose base cap sides, first, next => by
    have baseEq := rename_compose original.context (quote _ base) first.lift next.lift
    rw [CubeSub.lift_compose] at baseEq
    simp only [quoteExpr, Expr.reindex, quoteExpr_compose cap first next, quoteLines_compose sides first next]
    exact congrArg (fun p => Expr.compose p ((quoteExpr cap).reindex (first.thenDo next))
      ((quoteLines sides).reindex (first.thenDo next))) baseEq
  | original, _, _, _, .system base points, first, next => by
    have baseEq := rename_compose original.context (quote _ base) first next
    simp only [quoteExpr, Expr.reindex, quotePoints_compose points first next]
    exact congrArg (fun p => Expr.system p ((quotePoints points).reindex (first.thenDo next))) baseEq

theorem quoteLines_compose : {original : Family} → {d e f : Nat} →
    (lines : Lines original d) → (first : CubeSub d e) → (next : CubeSub e f) →
    ((quoteLines lines).reindex first).reindex next = (quoteLines lines).reindex (first.thenDo next)
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons guard line tail, first, next => by
    have lineEq := quoteExpr_compose line first.lift next.lift
    rw [CubeSub.lift_compose] at lineEq
    simp only [quoteLines, Lines.reindex, lineEq, quoteLines_compose tail first next, Dimension.subst_compose]

theorem quotePoints_compose : {original : Family} → {d e f : Nat} →
    (points : Points original d) → (first : CubeSub d e) → (next : CubeSub e f) →
    ((quotePoints points).reindex first).reindex next = (quotePoints points).reindex (first.thenDo next)
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons guard point tail, first, next => by
    simp only [quotePoints, Points.reindex, quoteExpr_compose point first next,
      quotePoints_compose tail first next, Dimension.subst_compose]

end

def quoteVariable : {Γ : List Family} → {original : Family} →
    Variable Γ original → Variable (Γ.map family) (family original)
  | _, _, .here => .here
  | _, _, .there old => .there (quoteVariable old)

mutual

def quoteOpen : {Γ : List Family} → {original : Family} → {d : Nat} →
    OpenExpr Γ original d → OpenExpr (Γ.map family) (family original) d
  | _, _, _, .closed expression => .closed (quoteExpr expression)
  | _, _, _, .var name => .var (quoteVariable name)
  | _, _, _, .unary rule child => .unary (unary rule) (quoteOpen child)
  | _, _, _, .binary rule left right => .binary (binary rule) (quoteOpen left) (quoteOpen right)
  | _, _, _, .compose base cap sides => .compose (quote _ base) (quoteOpen cap) (quoteOpenLines sides)
  | _, _, _, .system base branches => .system (quote _ base) (quoteOpenPoints branches)
  | _, _, _, .cut argument body => .cut (quoteOpen argument) (quoteOpen body)

def quoteOpenLines : {Γ : List Family} → {original : Family} → {d : Nat} →
    OpenLines Γ original d → OpenLines (Γ.map family) (family original) d
  | _, _, _, .nil => .nil
  | _, _, _, .cons guard line tail => .cons guard (quoteOpen line) (quoteOpenLines tail)

def quoteOpenPoints : {Γ : List Family} → {original : Family} → {d : Nat} →
    OpenPoints Γ original d → OpenPoints (Γ.map family) (family original) d
  | _, _, _, .nil => .nil
  | _, _, _, .cons guard branch tail => .cons guard (quoteOpen branch) (quoteOpenPoints tail)

end

mutual

/-- Every transferred written datum satisfies the hypotheses for
literal mixed source confluence. -/
theorem quoteOpen_strict : {Γ : List Family} → {original : Family} → {d : Nat} →
    (term : OpenExpr Γ original d) → (quoteOpen term).Strict
  | _, _, _, .closed term => by
    intro first next
    exact quoteExpr_compose term first next
  | _, _, _, .var _ => True.intro
  | _, _, _, .unary _ child => quoteOpen_strict child
  | _, _, _, .binary _ left right => ⟨quoteOpen_strict left, quoteOpen_strict right⟩
  | _, original, _, .compose base cap sides =>
    ⟨fun first next => rename_compose original.context (quote _ base) first next,
      quoteOpen_strict cap, quoteOpenLines_strict sides⟩
  | _, original, _, .system base points =>
    ⟨fun first next => rename_compose original.context (quote _ base) first next, quoteOpenPoints_strict points⟩
  | _, _, _, .cut argument body => ⟨quoteOpen_strict argument, quoteOpen_strict body⟩

theorem quoteOpenLines_strict : {Γ : List Family} → {original : Family} → {d : Nat} →
    (lines : OpenLines Γ original d) → (quoteOpenLines lines).Strict
  | _, _, _, .nil => True.intro
  | _, _, _, .cons _ line tail => ⟨quoteOpen_strict line, quoteOpenLines_strict tail⟩

theorem quoteOpenPoints_strict : {Γ : List Family} → {original : Family} → {d : Nat} →
    (points : OpenPoints Γ original d) → (quoteOpenPoints points).Strict
  | _, _, _, .nil => True.intro
  | _, _, _, .cons _ branch tail => ⟨quoteOpen_strict branch, quoteOpenPoints_strict tail⟩

end

mutual

theorem quoteOpen_faithful : {Γ : List Family} → {original : Family} → {d : Nat} →
    (term : OpenExpr Γ original d) → (quoteOpen term).AllFaithful
  | _, original, _, .closed _ | _, original, _, .var _ => family_faithful original
  | _, original, _, .unary _ child => ⟨family_faithful original, quoteOpen_faithful child⟩
  | _, original, _, .binary _ left right => ⟨family_faithful original, quoteOpen_faithful left, quoteOpen_faithful right⟩
  | _, original, _, .compose _ cap sides => ⟨family_faithful original, quoteOpen_faithful cap, quoteOpenLines_faithful sides⟩
  | _, original, _, .system _ points => ⟨family_faithful original, quoteOpenPoints_faithful points⟩
  | _, original, _, .cut argument body => ⟨family_faithful original, quoteOpen_faithful argument, quoteOpen_faithful body⟩

theorem quoteOpenLines_faithful : {Γ : List Family} → {original : Family} → {d : Nat} →
    (lines : OpenLines Γ original d) → (quoteOpenLines lines).AllFaithful
  | _, _, _, .nil => True.intro
  | _, _, _, .cons _ line tail => ⟨quoteOpen_faithful line, quoteOpenLines_faithful tail⟩

theorem quoteOpenPoints_faithful : {Γ : List Family} → {original : Family} → {d : Nat} →
    (points : OpenPoints Γ original d) → (quoteOpenPoints points).AllFaithful
  | _, _, _, .nil => True.intro
  | _, _, _, .cons _ branch tail => ⟨quoteOpen_faithful branch, quoteOpenPoints_faithful tail⟩

end

end NatCubical.Glue.Sections.FaithfulCodeQuotient
