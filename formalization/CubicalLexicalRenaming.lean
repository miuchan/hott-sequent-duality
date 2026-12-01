import CubicalLexicalSyntax

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (CubeSub Dimension)

/-- Ordinary names are renamed and dimension names are replaced by
signed De Morgan expressions. The two name counts are independent. -/
structure LexicalRenaming (terms dimensions newTerms newDimensions : Nat) where
  variables : Fin terms → Fin newTerms
  dimensions : CubeSub dimensions newDimensions

namespace LexicalRenaming

def identity : LexicalRenaming n d n d := ⟨id, CubeSub.identity⟩

def thenDo (first : LexicalRenaming n d m e) (next : LexicalRenaming m e p f) :
    LexicalRenaming n d p f :=
  ⟨next.variables ∘ first.variables, first.dimensions.thenDo next.dimensions⟩

theorem identity_dimensions : (identity : LexicalRenaming n d n d).dimensions = CubeSub.identity :=
  rfl

theorem thenDo_dimensions (first : LexicalRenaming n d m e) (next : LexicalRenaming m e p f) :
    (first.thenDo next).dimensions = first.dimensions.thenDo next.dimensions :=
  rfl

def ofVariables (variables : Fin n → Fin m) : LexicalRenaming n d m d :=
  ⟨variables, CubeSub.identity⟩

def ofDimensions (change : CubeSub d e) : LexicalRenaming n d n e :=
  ⟨id, change⟩

@[simp] theorem identity_thenDo (rho : LexicalRenaming n d m e) : identity.thenDo rho = rho := by
  cases rho
  rfl

@[simp] theorem thenDo_identity (rho : LexicalRenaming n d m e) : rho.thenDo identity = rho := by
  have dimension : rho.dimensions.thenDo CubeSub.identity = rho.dimensions :=
    funext fun i => Dimension.subst_identity (rho.dimensions i)
  cases rho
  exact congrArg (LexicalRenaming.mk _) dimension

theorem thenDo_assoc (first : LexicalRenaming n d m e) (next : LexicalRenaming m e p f)
    (last : LexicalRenaming p f q g) :
    (first.thenDo next).thenDo last = first.thenDo (next.thenDo last) := by
  exact congrArg (LexicalRenaming.mk (last.variables ∘ next.variables ∘ first.variables))
    (funext fun i => Dimension.subst_compose (first.dimensions i) next.dimensions last.dimensions)

theorem axes_commute (variables : Fin n → Fin m) (change : CubeSub d e) :
    (ofVariables (d := d) variables).thenDo (ofDimensions change) =
      (ofDimensions (n := n) change).thenDo (ofVariables (d := e) variables) := by
  exact congrArg (LexicalRenaming.mk variables)
    (funext fun i => (Dimension.subst_identity (change i)).symm)

def termBinder (rho : LexicalRenaming n d m e) : LexicalRenaming (n + 1) d (m + 1) e :=
  ⟨Fin.cases 0 (fun index => (rho.variables index).succ), rho.dimensions⟩

def dimensionBinder (rho : LexicalRenaming n d m e) : LexicalRenaming n (d + 1) m (e + 1) :=
  ⟨rho.variables, rho.dimensions.lift⟩

@[simp] theorem termBinder_identity :
    (identity : LexicalRenaming n d n d).termBinder = identity := by
  have found : (Fin.cases (0 : Fin (n + 1)) Fin.succ : Fin (n + 1) → Fin (n + 1)) = id := by
    funext index
    exact Fin.cases rfl (fun _ => rfl) index
  exact congrArg (fun variables => LexicalRenaming.mk variables (CubeSub.identity : CubeSub d d)) found

@[simp] theorem dimensionBinder_identity :
    (identity : LexicalRenaming n d n d).dimensionBinder = identity :=
  congrArg (fun change => LexicalRenaming.mk (id : Fin n → Fin n) change) (cube_lift_identity d)

theorem termBinder_compose (first : LexicalRenaming n d m e) (next : LexicalRenaming m e p f) :
    first.termBinder.thenDo next.termBinder = (first.thenDo next).termBinder := by
  have variables : (next.termBinder.variables ∘ first.termBinder.variables) = (first.thenDo next).termBinder.variables := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact congrArg (fun variables => LexicalRenaming.mk variables (first.dimensions.thenDo next.dimensions)) variables

theorem dimensionBinder_compose (first : LexicalRenaming n d m e) (next : LexicalRenaming m e p f) :
    first.dimensionBinder.thenDo next.dimensionBinder = (first.thenDo next).dimensionBinder :=
  congrArg (LexicalRenaming.mk (next.variables ∘ first.variables)) (CubeSub.lift_compose _ _)

theorem binders_commute (rho : LexicalRenaming n d m e) :
    rho.termBinder.dimensionBinder = rho.dimensionBinder.termBinder :=
  rfl

end LexicalRenaming

mutual
  def LexicalType.rename (term : LexicalType n d) (rho : LexicalRenaming n d m e) : LexicalType m e :=
    match term with
    | .name label => .name label
    | .pi domain codomain => .pi (domain.rename rho) (codomain.rename rho.termBinder)
    | .sigma domain codomain => .sigma (domain.rename rho) (codomain.rename rho.termBinder)
    | .path family lower upper =>
      .path (family.rename rho.dimensionBinder) (lower.rename rho) (upper.rename rho)

  def LexicalTerm.rename (term : LexicalTerm n d) (rho : LexicalRenaming n d m e) : LexicalTerm m e :=
    match term with
    | .name label => .name label
    | .variable index => .variable (rho.variables index)
    | .lambda body => .lambda (body.rename rho.termBinder)
    | .apply function argument => .apply (function.rename rho) (argument.rename rho)
    | .pair first second => .pair (first.rename rho) (second.rename rho)
    | .first operand => .first (operand.rename rho)
    | .second operand => .second (operand.rename rho)
    | .pathAbstract body => .pathAbstract (body.rename rho.dimensionBinder)
    | .pathApply path position => .pathApply (path.rename rho) (position.subst rho.dimensions)
    | .glue base part => .glue (base.rename rho) (part.rename rho)
    | .unglue operand => .unglue (operand.rename rho)
    | .annotate type operand => .annotate (type.rename rho) (operand.rename rho)
    | .compose family cap walls =>
      .compose (family.rename rho.dimensionBinder) (cap.rename rho) (walls.rename rho)

  def LexicalWalls.rename (walls : LexicalWalls n d) (rho : LexicalRenaming n d m e) : LexicalWalls m e :=
    match walls with
    | .empty => .empty
    | .extend guard line rest =>
      .extend (guard.subst rho.dimensions) (line.rename rho.dimensionBinder) (rest.rename rho)
end

mutual
  @[simp] theorem LexicalType.rename_identity :
      {n d : Nat} → (term : LexicalType n d) → term.rename LexicalRenaming.identity = term
    | _, _, .name _ => rfl
    | _, _, .pi domain codomain | _, _, .sigma domain codomain => by
      simp only [LexicalType.rename, LexicalRenaming.termBinder_identity,
        domain.rename_identity, codomain.rename_identity]
    | _, _, .path family lower upper => by
      simp only [LexicalType.rename, LexicalRenaming.dimensionBinder_identity,
        family.rename_identity, lower.rename_identity, upper.rename_identity]

  @[simp] theorem LexicalTerm.rename_identity :
      {n d : Nat} → (term : LexicalTerm n d) → term.rename LexicalRenaming.identity = term
    | _, _, .name _ | _, _, .variable _ => rfl
    | _, _, .lambda body => by
      simp only [LexicalTerm.rename, LexicalRenaming.termBinder_identity, body.rename_identity]
    | _, _, .apply left right | _, _, .pair left right | _, _, .glue left right => by
      simp only [LexicalTerm.rename, left.rename_identity, right.rename_identity]
    | _, _, .first operand | _, _, .second operand | _, _, .unglue operand => by
      simp only [LexicalTerm.rename, operand.rename_identity]
    | _, _, .pathAbstract body => by
      simp only [LexicalTerm.rename, LexicalRenaming.dimensionBinder_identity, body.rename_identity]
    | _, _, .pathApply path position => by
      simp only [LexicalTerm.rename, LexicalRenaming.identity_dimensions, Dimension.subst_identity, path.rename_identity]
    | _, _, .annotate type operand => by
      simp only [LexicalTerm.rename, type.rename_identity, operand.rename_identity]
    | _, _, .compose family cap walls => by
      simp only [LexicalTerm.rename, LexicalRenaming.dimensionBinder_identity,
        family.rename_identity, cap.rename_identity, walls.rename_identity]

  @[simp] theorem LexicalWalls.rename_identity :
      {n d : Nat} → (walls : LexicalWalls n d) → walls.rename LexicalRenaming.identity = walls
    | _, _, .empty => rfl
    | _, _, .extend guard line rest => by
      simp only [LexicalWalls.rename, LexicalRenaming.dimensionBinder_identity,
        LexicalRenaming.identity_dimensions, Dimension.subst_identity, line.rename_identity, rest.rename_identity]
end

mutual
  theorem LexicalType.rename_compose :
      {n d m e p f : Nat} → (term : LexicalType n d) → (first : LexicalRenaming n d m e) →
        (next : LexicalRenaming m e p f) → (term.rename first).rename next = term.rename (first.thenDo next)
    | _, _, _, _, _, _, .name _, _, _ => rfl
    | _, _, _, _, _, _, .pi domain codomain, first, next
    | _, _, _, _, _, _, .sigma domain codomain, first, next => by
      simp only [LexicalType.rename, domain.rename_compose first next,
        codomain.rename_compose first.termBinder next.termBinder, LexicalRenaming.termBinder_compose]
    | _, _, _, _, _, _, .path family lower upper, first, next => by
      simp only [LexicalType.rename, family.rename_compose first.dimensionBinder next.dimensionBinder,
        LexicalRenaming.dimensionBinder_compose, lower.rename_compose first next, upper.rename_compose first next]

  theorem LexicalTerm.rename_compose :
      {n d m e p f : Nat} → (term : LexicalTerm n d) → (first : LexicalRenaming n d m e) →
        (next : LexicalRenaming m e p f) → (term.rename first).rename next = term.rename (first.thenDo next)
    | _, _, _, _, _, _, .name _, _, _ | _, _, _, _, _, _, .variable _, _, _ => rfl
    | _, _, _, _, _, _, .lambda body, first, next => by
      simp only [LexicalTerm.rename, body.rename_compose first.termBinder next.termBinder, LexicalRenaming.termBinder_compose]
    | _, _, _, _, _, _, .apply left right, first, next
    | _, _, _, _, _, _, .pair left right, first, next
    | _, _, _, _, _, _, .glue left right, first, next => by
      simp only [LexicalTerm.rename, left.rename_compose first next, right.rename_compose first next]
    | _, _, _, _, _, _, .first operand, first, next
    | _, _, _, _, _, _, .second operand, first, next
    | _, _, _, _, _, _, .unglue operand, first, next => by
      simp only [LexicalTerm.rename, operand.rename_compose first next]
    | _, _, _, _, _, _, .pathAbstract body, first, next => by
      simp only [LexicalTerm.rename, body.rename_compose first.dimensionBinder next.dimensionBinder,
        LexicalRenaming.dimensionBinder_compose]
    | _, _, _, _, _, _, .pathApply path position, first, next => by
      simp only [LexicalTerm.rename, path.rename_compose first next, Dimension.subst_compose, LexicalRenaming.thenDo_dimensions]
    | _, _, _, _, _, _, .annotate type operand, first, next => by
      simp only [LexicalTerm.rename, type.rename_compose first next, operand.rename_compose first next]
    | _, _, _, _, _, _, .compose family cap walls, first, next => by
      simp only [LexicalTerm.rename, family.rename_compose first.dimensionBinder next.dimensionBinder,
        LexicalRenaming.dimensionBinder_compose, cap.rename_compose first next, walls.rename_compose first next]

  theorem LexicalWalls.rename_compose :
      {n d m e p f : Nat} → (walls : LexicalWalls n d) → (first : LexicalRenaming n d m e) →
        (next : LexicalRenaming m e p f) → (walls.rename first).rename next = walls.rename (first.thenDo next)
    | _, _, _, _, _, _, .empty, _, _ => rfl
    | _, _, _, _, _, _, .extend guard line rest, first, next => by
      simp only [LexicalWalls.rename, line.rename_compose first.dimensionBinder next.dimensionBinder,
        LexicalRenaming.dimensionBinder_compose, rest.rename_compose first next, Dimension.subst_compose,
        LexicalRenaming.thenDo_dimensions]
end

namespace LexicalRenamingExample

private def nested : LexicalTerm 1 1 :=
  .lambda (.compose (.name 0) (.variable 0) (.extend (.literal 0 true)
    (.pathApply (.variable 1) (.join (.literal 0 true) (.literal 1 false))) .empty))

private def rename : LexicalRenaming 1 1 2 1 :=
  ⟨fun _ => 1, fun _ => .literal 0 false⟩

/-- The ordinary binder and the wall dimension stay fresh. The guard
and the old dimension occurrence are changed with their actual signs. -/
theorem nested_wall_renaming :
    nested.rename rename = .lambda (.compose (.name 0) (.variable 0) (.extend (.literal 0 false)
      (.pathApply (.variable 2) (.join (.literal 0 true) (.literal 1 true))) .empty)) :=
  rfl

end LexicalRenamingExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
