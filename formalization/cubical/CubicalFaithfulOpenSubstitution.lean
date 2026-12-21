import CubicalFaithfulOpenInference

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open BoundSides (CubeSub)
open ComposedKanInference (Family)
open ComposedKanInference.NestedSystems.OpenPrograms

variable {Γ Δ : List Family} {original : Family} {d e : Nat}

mutual

theorem quoteOpen_reindex : {Γ : List Family} → {original : Family} → {d e : Nat} →
    (term : OpenExpr Γ original d) → (sub : CubeSub d e) →
    quoteOpen (term.reindex sub) = (quoteOpen term).reindex sub
  | _, _, _, _, .closed expression, sub => congrArg OpenExpr.closed (quoteExpr_reindex expression sub)
  | _, _, _, _, .var _, _ => rfl
  | _, _, _, _, .unary _ child, sub => by
    simp only [quoteOpen, OpenExpr.reindex, quoteOpen_reindex child sub]
  | _, _, _, _, .binary _ left right, sub => by
    simp only [quoteOpen, OpenExpr.reindex, quoteOpen_reindex left sub, quoteOpen_reindex right sub]
  | _, _, _, _, .compose _ cap sides, sub => by
    simp only [quoteOpen, OpenExpr.reindex, quoteOpen_reindex cap sub, quoteOpenLines_reindex sides sub]
    rfl
  | _, _, _, _, .system _ points, sub => by
    simp only [quoteOpen, OpenExpr.reindex, quoteOpenPoints_reindex points sub]
    rfl
  | _, _, _, _, .cut arg body, sub => by
    simp only [quoteOpen, OpenExpr.reindex, quoteOpen_reindex arg sub, quoteOpen_reindex body sub]

theorem quoteOpenLines_reindex : {Γ : List Family} → {original : Family} → {d e : Nat} →
    (lines : OpenLines Γ original d) → (sub : CubeSub d e) →
    quoteOpenLines (lines.reindex sub) = (quoteOpenLines lines).reindex sub
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons _ line rest, sub => by
    simp only [quoteOpenLines, OpenLines.reindex, quoteOpen_reindex line sub.lift, quoteOpenLines_reindex rest sub]

theorem quoteOpenPoints_reindex : {Γ : List Family} → {original : Family} → {d e : Nat} →
    (points : OpenPoints Γ original d) → (sub : CubeSub d e) →
    quoteOpenPoints (points.reindex sub) = (quoteOpenPoints points).reindex sub
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons _ point rest, sub => by
    simp only [quoteOpenPoints, OpenPoints.reindex, quoteOpen_reindex point sub, quoteOpenPoints_reindex rest sub]

end

mutual

theorem quoteOpen_renameVars : {Γ Δ : List Family} → {original : Family} → {d : Nat} →
    (term : OpenExpr Γ original d) → (old : Renaming Γ Δ) → (next : Renaming (Γ.map family) (Δ.map family)) →
    (∀ {family} (name : Variable Γ family), quoteVariable (old name) = next (quoteVariable name)) →
    quoteOpen (term.renameVars old) = (quoteOpen term).renameVars next
  | _, _, _, _, .closed _, _, _, _ => rfl
  | _, _, _, _, .var name, _, _, agrees => congrArg OpenExpr.var (agrees name)
  | _, _, _, _, .unary _ child, old, next, agrees => by
    simp only [quoteOpen, OpenExpr.renameVars, quoteOpen_renameVars child old next agrees]
  | _, _, _, _, .binary _ left right, old, next, agrees => by
    simp only [quoteOpen, OpenExpr.renameVars, quoteOpen_renameVars left old next agrees, quoteOpen_renameVars right old next agrees]
  | _, _, _, _, .compose _ cap sides, old, next, agrees => by
    simp only [quoteOpen, OpenExpr.renameVars, quoteOpen_renameVars cap old next agrees,
      quoteOpenLines_renameVars sides old next agrees]
  | _, _, _, _, .system _ points, old, next, agrees => by
    simp only [quoteOpen, OpenExpr.renameVars, quoteOpenPoints_renameVars points old next agrees]
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, old, next, agrees => by
    have bodyEq := quoteOpen_renameVars body (old.lift binder) (next.lift (family binder)) (by
      intro source name
      cases name with
      | here => rfl
      | there prior => exact congrArg Variable.there (agrees prior))
    simp only [quoteOpen, OpenExpr.renameVars, quoteOpen_renameVars argument old next agrees, bodyEq]

theorem quoteOpenLines_renameVars : {Γ Δ : List Family} → {original : Family} → {d : Nat} →
    (lines : OpenLines Γ original d) → (old : Renaming Γ Δ) → (next : Renaming (Γ.map family) (Δ.map family)) →
    (∀ {family} (name : Variable Γ family), quoteVariable (old name) = next (quoteVariable name)) →
    quoteOpenLines (lines.renameVars old) = (quoteOpenLines lines).renameVars next
  | _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, .cons _ line rest, old, next, agrees => by
    simp only [quoteOpenLines, OpenLines.renameVars, quoteOpen_renameVars line old next agrees,
      quoteOpenLines_renameVars rest old next agrees]

theorem quoteOpenPoints_renameVars : {Γ Δ : List Family} → {original : Family} → {d : Nat} →
    (points : OpenPoints Γ original d) → (old : Renaming Γ Δ) → (next : Renaming (Γ.map family) (Δ.map family)) →
    (∀ {family} (name : Variable Γ family), quoteVariable (old name) = next (quoteVariable name)) →
    quoteOpenPoints (points.renameVars old) = (quoteOpenPoints points).renameVars next
  | _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, .cons _ point rest, old, next, agrees => by
    simp only [quoteOpenPoints, OpenPoints.renameVars, quoteOpen_renameVars point old next agrees,
      quoteOpenPoints_renameVars rest old next agrees]

end

mutual

/-- Translate simultaneous substitution by comparing the replacement
at each original slot with the replacement at its quoted slot. -/
theorem quoteOpen_subst : {Γ Δ : List Family} → {original : Family} → {d : Nat} →
    (term : OpenExpr Γ original d) → (old : OrdinarySubstitution Γ Δ d) →
    (next : OrdinarySubstitution (Γ.map family) (Δ.map family) d) →
    (∀ {family} (name : Variable Γ family), quoteOpen (old name) = next (quoteVariable name)) →
    quoteOpen (term.substVars old) = (quoteOpen term).substVars next
  | _, _, _, _, .closed _, _, _, _ => rfl
  | _, _, _, _, .var name, _, _, agrees => agrees name
  | _, _, _, _, .unary _ child, old, next, agrees => by
    simp only [quoteOpen, OpenExpr.substVars, quoteOpen_subst child old next agrees]
  | _, _, _, _, .binary _ left right, old, next, agrees => by
    simp only [quoteOpen, OpenExpr.substVars, quoteOpen_subst left old next agrees, quoteOpen_subst right old next agrees]
  | _, _, _, _, .compose _ cap sides, old, next, agrees => by
    simp only [quoteOpen, OpenExpr.substVars, quoteOpen_subst cap old next agrees,
      quoteOpenLines_subst sides old next agrees]
  | _, _, _, _, .system _ points, old, next, agrees => by
    simp only [quoteOpen, OpenExpr.substVars, quoteOpenPoints_subst points old next agrees]
  | _, target, _, _, @OpenExpr.cut _ binder _ _ argument body, old, next, agrees => by
    have bodyEq := quoteOpen_subst body (old.lift binder) (next.lift (family binder)) (by
      intro source name
      cases name with
      | here => rfl
      | there prior =>
        change quoteOpen ((old prior).renameVars (Renaming.shift target binder)) =
          (next (quoteVariable prior)).renameVars (Renaming.shift (target.map family) (family binder))
        have shifted := quoteOpen_renameVars (old prior) (Renaming.shift target binder)
          (Renaming.shift (target.map family) (family binder)) (fun _ => rfl)
        rw [shifted, agrees prior])
    simp only [quoteOpen, OpenExpr.substVars, quoteOpen_subst argument old next agrees, bodyEq]

theorem quoteOpenLines_subst : {Γ Δ : List Family} → {original : Family} → {d : Nat} →
    (lines : OpenLines Γ original d) → (old : OrdinarySubstitution Γ Δ d) →
    (next : OrdinarySubstitution (Γ.map family) (Δ.map family) d) →
    (∀ {family} (name : Variable Γ family), quoteOpen (old name) = next (quoteVariable name)) →
    quoteOpenLines (lines.substVars old) = (quoteOpenLines lines).substVars next
  | _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, .cons _ line rest, old, next, agrees => by
    have lineEq := quoteOpen_subst line old.weakenDimension next.weakenDimension (by
      intro source name
      change quoteOpen ((old name).reindex CubeSub.weaken) = (next (quoteVariable name)).reindex CubeSub.weaken
      rw [quoteOpen_reindex, agrees name])
    simp only [quoteOpenLines, OpenLines.substVars, lineEq, quoteOpenLines_subst rest old next agrees]

theorem quoteOpenPoints_subst : {Γ Δ : List Family} → {original : Family} → {d : Nat} →
    (points : OpenPoints Γ original d) → (old : OrdinarySubstitution Γ Δ d) →
    (next : OrdinarySubstitution (Γ.map family) (Δ.map family) d) →
    (∀ {family} (name : Variable Γ family), quoteOpen (old name) = next (quoteVariable name)) →
    quoteOpenPoints (points.substVars old) = (quoteOpenPoints points).substVars next
  | _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, .cons _ point rest, old, next, agrees => by
    simp only [quoteOpenPoints, OpenPoints.substVars, quoteOpen_subst point old next agrees,
      quoteOpenPoints_subst rest old next agrees]

end

def quoteSubstitution : (context : List Family) → OrdinarySubstitution context Δ d →
    {image : Family} → Variable (context.map family) image → OpenExpr (Δ.map family) image d
  | [], _, _, name => nomatch name
  | _ :: rest, substitution, _, name => by
    cases name with
    | here => exact quoteOpen (substitution .here)
    | there previous => exact quoteSubstitution rest (fun {_} slot => substitution (.there slot)) previous

theorem quoteSubstitution_at : {context : List Family} → {source : Family} →
    (name : Variable context source) → (substitution : OrdinarySubstitution context Δ d) →
    quoteSubstitution context substitution (quoteVariable name) = quoteOpen (substitution name)
  | _, _, .here, _ => rfl
  | _, _, .there name, substitution => quoteSubstitution_at name (fun {_} slot => substitution (.there slot))

theorem quote_open_substitute (term : OpenExpr Γ original d) (substitution : OrdinarySubstitution Γ Δ d) :
    quoteOpen (term.substVars substitution) = (quoteOpen term).substVars (quoteSubstitution Γ substitution) :=
  quoteOpen_subst term substitution (quoteSubstitution Γ substitution)
    (fun name => (quoteSubstitution_at name substitution).symm)

end NatCubical.Glue.Sections.FaithfulCodeQuotient
