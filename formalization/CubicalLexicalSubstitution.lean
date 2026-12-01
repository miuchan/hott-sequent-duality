import CubicalLexicalRenaming

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (CubeSub Dimension)

/-- Replace ordinary variables by lexical terms and dimension names by
signed expressions, in the same target scope. -/
structure LexicalSubstitution (terms dimensions newTerms newDimensions : Nat) where
  «variable» : Fin terms → LexicalTerm newTerms newDimensions
  dimension : CubeSub dimensions newDimensions

namespace LexicalSubstitution

def ofRenaming (rho : LexicalRenaming n d m e) : LexicalSubstitution n d m e :=
  ⟨fun index => .variable (rho.variables index), rho.dimensions⟩

def identity : LexicalSubstitution n d n d := ofRenaming LexicalRenaming.identity

def termWeakening : LexicalRenaming n d (n + 1) d := .ofVariables Fin.succ

def dimensionWeakening : LexicalRenaming n d n (d + 1) := .ofDimensions CubeSub.weaken

/-- The new variable names itself; every old replacement is weakened
into the extended target scope. -/
def termBinder (sigma : LexicalSubstitution n d m e) : LexicalSubstitution (n + 1) d (m + 1) e :=
  ⟨Fin.cases (.variable 0) (fun index => (sigma.variable index).rename termWeakening), sigma.dimension⟩

/-- Keep the fresh dimension and weaken all the earlier term and
dimension replacements across it. -/
def dimensionBinder (sigma : LexicalSubstitution n d m e) : LexicalSubstitution n (d + 1) m (e + 1) :=
  ⟨fun index => (sigma.variable index).rename dimensionWeakening, sigma.dimension.lift⟩

def singleTerm (argument : LexicalTerm n d) : LexicalSubstitution (n + 1) d n d :=
  ⟨Fin.cases argument LexicalTerm.variable, CubeSub.identity⟩

def singleDimension (position : Dimension d) : LexicalSubstitution n (d + 1) n d :=
  ⟨LexicalTerm.variable, Fin.cases position (fun index => .literal index true)⟩

@[simp] theorem termBinder_zero (sigma : LexicalSubstitution n d m e) :
    sigma.termBinder.variable 0 = .variable 0 := rfl

@[simp] theorem termBinder_succ (sigma : LexicalSubstitution n d m e) (index : Fin n) :
    sigma.termBinder.variable index.succ = (sigma.variable index).rename termWeakening := rfl

@[simp] theorem dimensionBinder_variable (sigma : LexicalSubstitution n d m e) (index : Fin n) :
    sigma.dimensionBinder.variable index = (sigma.variable index).rename dimensionWeakening := rfl

@[simp] theorem singleTerm_zero (argument : LexicalTerm n d) : (singleTerm argument).variable 0 = argument := rfl

@[simp] theorem singleTerm_succ (argument : LexicalTerm n d) (index : Fin n) :
    (singleTerm argument).variable index.succ = .variable index := rfl

@[simp] theorem singleDimension_zero (position : Dimension d) : (singleDimension (n := n) position).dimension 0 = position := rfl

@[simp] theorem singleDimension_succ (position : Dimension d) (index : Fin d) :
    (singleDimension (n := n) position).dimension index.succ = .literal index true := rfl

end LexicalSubstitution

mutual
  def LexicalType.subst (type : LexicalType n d) (sigma : LexicalSubstitution n d m e) : LexicalType m e :=
    match type with
    | .name label => .name label
    | .pi domain codomain => .pi (domain.subst sigma) (codomain.subst sigma.termBinder)
    | .sigma domain codomain => .sigma (domain.subst sigma) (codomain.subst sigma.termBinder)
    | .path family lower upper =>
      .path (family.subst sigma.dimensionBinder) (lower.subst sigma) (upper.subst sigma)

  def LexicalTerm.subst (term : LexicalTerm n d) (sigma : LexicalSubstitution n d m e) : LexicalTerm m e :=
    match term with
    | .name label => .name label
    | .variable index => sigma.variable index
    | .lambda body => .lambda (body.subst sigma.termBinder)
    | .apply function argument => .apply (function.subst sigma) (argument.subst sigma)
    | .pair left right => .pair (left.subst sigma) (right.subst sigma)
    | .first operand => .first (operand.subst sigma)
    | .second operand => .second (operand.subst sigma)
    | .pathAbstract body => .pathAbstract (body.subst sigma.dimensionBinder)
    | .pathApply path position => .pathApply (path.subst sigma) (position.subst sigma.dimension)
    | .glue base part => .glue (base.subst sigma) (part.subst sigma)
    | .unglue operand => .unglue (operand.subst sigma)
    | .annotate type operand => .annotate (type.subst sigma) (operand.subst sigma)
    | .compose family cap walls =>
      .compose (family.subst sigma.dimensionBinder) (cap.subst sigma) (walls.subst sigma)

  def LexicalWalls.subst (walls : LexicalWalls n d) (sigma : LexicalSubstitution n d m e) : LexicalWalls m e :=
    match walls with
    | .empty => .empty
    | .extend guard line rest =>
      .extend (guard.subst sigma.dimension) (line.subst sigma.dimensionBinder) (rest.subst sigma)
end

namespace LexicalSubstitution

def thenDo (first : LexicalSubstitution n d m e) (next : LexicalSubstitution m e p f) :
    LexicalSubstitution n d p f :=
  ⟨fun index => (first.variable index).subst next, first.dimension.thenDo next.dimension⟩

theorem thenDo_dimension (first : LexicalSubstitution n d m e) (next : LexicalSubstitution m e p f) :
    (first.thenDo next).dimension = first.dimension.thenDo next.dimension := rfl

theorem ext {first next : LexicalSubstitution n d m e}
    (variables : ∀ index, first.variable index = next.variable index)
    (dimensions : ∀ index, first.dimension index = next.dimension index) : first = next := by
  cases first
  cases next
  cases funext variables
  cases funext dimensions
  rfl

theorem ofRenaming_termBinder (rho : LexicalRenaming n d m e) :
    (ofRenaming rho).termBinder = ofRenaming rho.termBinder := by
  refine ext ?_ ?_
  · intro index
    exact Fin.cases rfl (fun _ => rfl) index
  · intro _
    rfl

theorem ofRenaming_dimensionBinder (rho : LexicalRenaming n d m e) :
    (ofRenaming rho).dimensionBinder = ofRenaming rho.dimensionBinder := rfl

theorem ofRenaming_dimension (rho : LexicalRenaming n d m e) : (ofRenaming rho).dimension = rho.dimensions := rfl

@[simp] theorem termBinder_dimension (sigma : LexicalSubstitution n d m e) :
    sigma.termBinder.dimension = sigma.dimension := rfl

@[simp] theorem dimensionBinder_dimension (sigma : LexicalSubstitution n d m e) :
    sigma.dimensionBinder.dimension = sigma.dimension.lift := rfl

private theorem termWeakening_then_binder (rho : LexicalRenaming n d m e) :
    termWeakening.thenDo rho.termBinder = rho.thenDo termWeakening := by
  change LexicalRenaming.mk (fun i => (rho.variables i).succ) rho.dimensions =
    LexicalRenaming.mk (fun i => (rho.variables i).succ) (rho.dimensions.thenDo CubeSub.identity)
  rw [cube_right_identity]

private theorem dimensionWeakening_then_binder (rho : LexicalRenaming n d m e) :
    dimensionWeakening.thenDo rho.dimensionBinder = rho.thenDo dimensionWeakening :=
  congrArg (LexicalRenaming.mk rho.variables) (weaken_lift rho.dimensions)

/-- Compose a renaming into the source of a substitution. -/
def preRename (rho : LexicalRenaming n d m e) (sigma : LexicalSubstitution m e p f) : LexicalSubstitution n d p f :=
  ⟨sigma.variable ∘ rho.variables, rho.dimensions.thenDo sigma.dimension⟩

/-- Rename every replacement in the target of a substitution. -/
def postRename (sigma : LexicalSubstitution n d m e) (rho : LexicalRenaming m e p f) : LexicalSubstitution n d p f :=
  ⟨fun index => (sigma.variable index).rename rho, sigma.dimension.thenDo rho.dimensions⟩

theorem preRename_dimension (rho : LexicalRenaming n d m e) (sigma : LexicalSubstitution m e p f) :
    (preRename rho sigma).dimension = rho.dimensions.thenDo sigma.dimension := rfl

theorem postRename_dimension (sigma : LexicalSubstitution n d m e) (rho : LexicalRenaming m e p f) :
    (postRename sigma rho).dimension = sigma.dimension.thenDo rho.dimensions := rfl

theorem preRename_termBinder (rho : LexicalRenaming n d m e) (sigma : LexicalSubstitution m e p f) :
    (preRename rho sigma).termBinder = preRename rho.termBinder sigma.termBinder := by
  refine ext ?_ ?_
  · intro index
    exact Fin.cases rfl (fun _ => rfl) index
  · intro _
    rfl

theorem preRename_dimensionBinder (rho : LexicalRenaming n d m e) (sigma : LexicalSubstitution m e p f) :
    (preRename rho sigma).dimensionBinder = preRename rho.dimensionBinder sigma.dimensionBinder := by
  refine ext ?_ (congrFun (CubeSub.lift_compose rho.dimensions sigma.dimension).symm)
  intro _
  rfl

theorem postRename_termBinder (sigma : LexicalSubstitution n d m e) (rho : LexicalRenaming m e p f) :
    (postRename sigma rho).termBinder = postRename sigma.termBinder rho.termBinder := by
  refine ext ?_ (fun _ => rfl)
  intro index
  refine Fin.cases rfl (fun old => ?_) index
  change ((sigma.variable old).rename rho).rename termWeakening =
    ((sigma.variable old).rename termWeakening).rename rho.termBinder
  rw [LexicalTerm.rename_compose, LexicalTerm.rename_compose, termWeakening_then_binder]

theorem postRename_dimensionBinder (sigma : LexicalSubstitution n d m e) (rho : LexicalRenaming m e p f) :
    (postRename sigma rho).dimensionBinder = postRename sigma.dimensionBinder rho.dimensionBinder := by
  apply ext ?_ (congrFun (CubeSub.lift_compose sigma.dimension rho.dimensions).symm)
  intro index
  change ((sigma.variable index).rename rho).rename dimensionWeakening =
    ((sigma.variable index).rename dimensionWeakening).rename rho.dimensionBinder
  rw [LexicalTerm.rename_compose, LexicalTerm.rename_compose, dimensionWeakening_then_binder]

private theorem preRename_termWeakening (sigma : LexicalSubstitution n d m e) :
    preRename termWeakening sigma.termBinder = postRename sigma termWeakening := by
  refine ext ?_ (congrFun (cube_right_identity sigma.dimension).symm)
  intro _
  rfl

private theorem preRename_dimensionWeakening (sigma : LexicalSubstitution n d m e) :
    preRename dimensionWeakening sigma.dimensionBinder = postRename sigma dimensionWeakening := by
  apply ext (fun _ => rfl)
  exact congrFun (weaken_lift sigma.dimension)

end LexicalSubstitution

mutual
  theorem LexicalType.subst_renaming :
      {n d m e : Nat} → (term : LexicalType n d) → (rho : LexicalRenaming n d m e) →
        term.subst (LexicalSubstitution.ofRenaming rho) = term.rename rho
    | _, _, _, _, .name _, _ => rfl
    | _, _, _, _, .pi domain codomain, rho
    | _, _, _, _, .sigma domain codomain, rho => by
      simp only [LexicalType.subst, LexicalType.rename, domain.subst_renaming rho,
        codomain.subst_renaming rho.termBinder, LexicalSubstitution.ofRenaming_termBinder]
    | _, _, _, _, .path family lower upper, rho => by
      simp only [LexicalType.subst, LexicalType.rename, family.subst_renaming rho.dimensionBinder,
        lower.subst_renaming rho, upper.subst_renaming rho, LexicalSubstitution.ofRenaming_dimensionBinder]

  theorem LexicalTerm.subst_renaming :
      {n d m e : Nat} → (term : LexicalTerm n d) → (rho : LexicalRenaming n d m e) →
        term.subst (LexicalSubstitution.ofRenaming rho) = term.rename rho
    | _, _, _, _, .name _, _
    | _, _, _, _, .variable _, _ => rfl
    | _, _, _, _, .lambda body, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename, body.subst_renaming rho.termBinder,
        LexicalSubstitution.ofRenaming_termBinder]
    | _, _, _, _, .apply left right, rho
    | _, _, _, _, .pair left right, rho
    | _, _, _, _, .glue left right, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename, left.subst_renaming rho, right.subst_renaming rho]
    | _, _, _, _, .first operand, rho
    | _, _, _, _, .second operand, rho
    | _, _, _, _, .unglue operand, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename, operand.subst_renaming rho]
    | _, _, _, _, .pathAbstract body, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename, body.subst_renaming rho.dimensionBinder,
        LexicalSubstitution.ofRenaming_dimensionBinder]
    | _, _, _, _, .pathApply path position, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename, path.subst_renaming rho, LexicalSubstitution.ofRenaming_dimension]
    | _, _, _, _, .annotate type operand, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename, type.subst_renaming rho, operand.subst_renaming rho]
    | _, _, _, _, .compose family cap walls, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename, family.subst_renaming rho.dimensionBinder,
        cap.subst_renaming rho, walls.subst_renaming rho, LexicalSubstitution.ofRenaming_dimensionBinder]

  theorem LexicalWalls.subst_renaming :
      {n d m e : Nat} → (term : LexicalWalls n d) → (rho : LexicalRenaming n d m e) →
        term.subst (LexicalSubstitution.ofRenaming rho) = term.rename rho
    | _, _, _, _, .empty, _ => rfl
    | _, _, _, _, .extend guard line rest, rho => by
      simp only [LexicalWalls.subst, LexicalWalls.rename, line.subst_renaming rho.dimensionBinder,
        rest.subst_renaming rho, LexicalSubstitution.ofRenaming_dimensionBinder, LexicalSubstitution.ofRenaming_dimension]
end

mutual
  theorem LexicalType.rename_subst :
      {n d m e p f : Nat} → (term : LexicalType n d) → (rho : LexicalRenaming n d m e) → (sigma : LexicalSubstitution m e p f) →
        (term.rename rho).subst sigma = term.subst (LexicalSubstitution.preRename rho sigma)
    | _, _, _, _, _, _, .name _, _, _ => rfl
    | _, _, _, _, _, _, .pi domain codomain, rho, sigma
    | _, _, _, _, _, _, .sigma domain codomain, rho, sigma => by
      simp only [LexicalType.rename, LexicalType.subst, domain.rename_subst rho sigma,
        codomain.rename_subst rho.termBinder sigma.termBinder, LexicalSubstitution.preRename_termBinder]
    | _, _, _, _, _, _, .path family lower upper, rho, sigma => by
      simp only [LexicalType.rename, LexicalType.subst,
        family.rename_subst rho.dimensionBinder sigma.dimensionBinder, lower.rename_subst rho sigma,
        upper.rename_subst rho sigma, LexicalSubstitution.preRename_dimensionBinder]

  theorem LexicalTerm.rename_subst :
      {n d m e p f : Nat} → (term : LexicalTerm n d) → (rho : LexicalRenaming n d m e) → (sigma : LexicalSubstitution m e p f) →
        (term.rename rho).subst sigma = term.subst (LexicalSubstitution.preRename rho sigma)
    | _, _, _, _, _, _, .name _, _, _
    | _, _, _, _, _, _, .variable _, _, _ => rfl
    | _, _, _, _, _, _, .lambda body, rho, sigma => by
      simp only [LexicalTerm.rename, LexicalTerm.subst, body.rename_subst rho.termBinder sigma.termBinder,
        LexicalSubstitution.preRename_termBinder]
    | _, _, _, _, _, _, .apply left right, rho, sigma
    | _, _, _, _, _, _, .pair left right, rho, sigma
    | _, _, _, _, _, _, .glue left right, rho, sigma => by
      simp only [LexicalTerm.rename, LexicalTerm.subst, left.rename_subst rho sigma, right.rename_subst rho sigma]
    | _, _, _, _, _, _, .first operand, rho, sigma
    | _, _, _, _, _, _, .second operand, rho, sigma
    | _, _, _, _, _, _, .unglue operand, rho, sigma => by
      simp only [LexicalTerm.rename, LexicalTerm.subst, operand.rename_subst rho sigma]
    | _, _, _, _, _, _, .pathAbstract body, rho, sigma => by
      simp only [LexicalTerm.rename, LexicalTerm.subst,
        body.rename_subst rho.dimensionBinder sigma.dimensionBinder,
        LexicalSubstitution.preRename_dimensionBinder]
    | _, _, _, _, _, _, .pathApply path position, rho, sigma => by
      simp only [LexicalTerm.rename, LexicalTerm.subst, path.rename_subst rho sigma, Dimension.subst_compose,
        LexicalSubstitution.preRename_dimension]
    | _, _, _, _, _, _, .annotate type operand, rho, sigma => by
      simp only [LexicalTerm.rename, LexicalTerm.subst, type.rename_subst rho sigma,
        operand.rename_subst rho sigma]
    | _, _, _, _, _, _, .compose family cap walls, rho, sigma => by
      simp only [LexicalTerm.rename, LexicalTerm.subst,
        family.rename_subst rho.dimensionBinder sigma.dimensionBinder, cap.rename_subst rho sigma,
        walls.rename_subst rho sigma, LexicalSubstitution.preRename_dimensionBinder]

  theorem LexicalWalls.rename_subst :
      {n d m e p f : Nat} → (term : LexicalWalls n d) → (rho : LexicalRenaming n d m e) → (sigma : LexicalSubstitution m e p f) →
        (term.rename rho).subst sigma = term.subst (LexicalSubstitution.preRename rho sigma)
    | _, _, _, _, _, _, .empty, _, _ => rfl
    | _, _, _, _, _, _, .extend guard line rest, rho, sigma => by
      simp only [LexicalWalls.rename, LexicalWalls.subst,
        line.rename_subst rho.dimensionBinder sigma.dimensionBinder, rest.rename_subst rho sigma,
        LexicalSubstitution.preRename_dimensionBinder, Dimension.subst_compose,
        LexicalSubstitution.preRename_dimension]
end

mutual
  theorem LexicalType.subst_rename :
      {n d m e p f : Nat} → (term : LexicalType n d) → (sigma : LexicalSubstitution n d m e) → (rho : LexicalRenaming m e p f) →
        (term.subst sigma).rename rho = term.subst (LexicalSubstitution.postRename sigma rho)
    | _, _, _, _, _, _, .name _, _, _ => rfl
    | _, _, _, _, _, _, .pi domain codomain, sigma, rho
    | _, _, _, _, _, _, .sigma domain codomain, sigma, rho => by
      simp only [LexicalType.subst, LexicalType.rename, domain.subst_rename sigma rho,
        codomain.subst_rename sigma.termBinder rho.termBinder, LexicalSubstitution.postRename_termBinder]
    | _, _, _, _, _, _, .path family lower upper, sigma, rho => by
      simp only [LexicalType.subst, LexicalType.rename,
        family.subst_rename sigma.dimensionBinder rho.dimensionBinder, lower.subst_rename sigma rho,
        upper.subst_rename sigma rho, LexicalSubstitution.postRename_dimensionBinder]

  theorem LexicalTerm.subst_rename :
      {n d m e p f : Nat} → (term : LexicalTerm n d) → (sigma : LexicalSubstitution n d m e) → (rho : LexicalRenaming m e p f) →
        (term.subst sigma).rename rho = term.subst (LexicalSubstitution.postRename sigma rho)
    | _, _, _, _, _, _, .name _, _, _
    | _, _, _, _, _, _, .variable _, _, _ => rfl
    | _, _, _, _, _, _, .lambda body, sigma, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename, body.subst_rename sigma.termBinder rho.termBinder,
        LexicalSubstitution.postRename_termBinder]
    | _, _, _, _, _, _, .apply left right, sigma, rho
    | _, _, _, _, _, _, .pair left right, sigma, rho
    | _, _, _, _, _, _, .glue left right, sigma, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename, left.subst_rename sigma rho, right.subst_rename sigma rho]
    | _, _, _, _, _, _, .first operand, sigma, rho
    | _, _, _, _, _, _, .second operand, sigma, rho
    | _, _, _, _, _, _, .unglue operand, sigma, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename, operand.subst_rename sigma rho]
    | _, _, _, _, _, _, .pathAbstract body, sigma, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename,
        body.subst_rename sigma.dimensionBinder rho.dimensionBinder,
        LexicalSubstitution.postRename_dimensionBinder]
    | _, _, _, _, _, _, .pathApply path position, sigma, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename, path.subst_rename sigma rho, Dimension.subst_compose,
        LexicalSubstitution.postRename_dimension]
    | _, _, _, _, _, _, .annotate type operand, sigma, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename, type.subst_rename sigma rho,
        operand.subst_rename sigma rho]
    | _, _, _, _, _, _, .compose family cap walls, sigma, rho => by
      simp only [LexicalTerm.subst, LexicalTerm.rename,
        family.subst_rename sigma.dimensionBinder rho.dimensionBinder, cap.subst_rename sigma rho,
        walls.subst_rename sigma rho, LexicalSubstitution.postRename_dimensionBinder]

  theorem LexicalWalls.subst_rename :
      {n d m e p f : Nat} → (term : LexicalWalls n d) → (sigma : LexicalSubstitution n d m e) → (rho : LexicalRenaming m e p f) →
        (term.subst sigma).rename rho = term.subst (LexicalSubstitution.postRename sigma rho)
    | _, _, _, _, _, _, .empty, _, _ => rfl
    | _, _, _, _, _, _, .extend guard line rest, sigma, rho => by
      simp only [LexicalWalls.subst, LexicalWalls.rename,
        line.subst_rename sigma.dimensionBinder rho.dimensionBinder, rest.subst_rename sigma rho,
        LexicalSubstitution.postRename_dimensionBinder, Dimension.subst_compose,
        LexicalSubstitution.postRename_dimension]
end

@[simp] theorem LexicalType.subst_identity (type : LexicalType n d) : type.subst LexicalSubstitution.identity = type :=
  (type.subst_renaming _).trans type.rename_identity

@[simp] theorem LexicalTerm.subst_identity (term : LexicalTerm n d) : term.subst LexicalSubstitution.identity = term :=
  (term.subst_renaming _).trans term.rename_identity

@[simp] theorem LexicalWalls.subst_identity (walls : LexicalWalls n d) : walls.subst LexicalSubstitution.identity = walls :=
  (walls.subst_renaming _).trans walls.rename_identity

namespace LexicalSubstitution

theorem thenDo_termBinder (first : LexicalSubstitution n d m e) (next : LexicalSubstitution m e p f) :
    (first.thenDo next).termBinder = first.termBinder.thenDo next.termBinder := by
  refine ext ?_ (fun _ => rfl)
  intro index
  refine Fin.cases rfl (fun old => ?_) index
  change ((first.variable old).subst next).rename termWeakening =
    ((first.variable old).rename termWeakening).subst next.termBinder
  rw [LexicalTerm.subst_rename, LexicalTerm.rename_subst, preRename_termWeakening]

theorem thenDo_dimensionBinder (first : LexicalSubstitution n d m e) (next : LexicalSubstitution m e p f) :
    (first.thenDo next).dimensionBinder = first.dimensionBinder.thenDo next.dimensionBinder := by
  refine ext ?_ (congrFun (CubeSub.lift_compose first.dimension next.dimension).symm)
  intro index
  change ((first.variable index).subst next).rename dimensionWeakening =
    ((first.variable index).rename dimensionWeakening).subst next.dimensionBinder
  rw [LexicalTerm.subst_rename, LexicalTerm.rename_subst, preRename_dimensionWeakening]

private theorem weaken_singleTerm (argument : LexicalTerm n d) :
    preRename termWeakening (singleTerm argument) = identity := rfl

private theorem weaken_singleDimension (position : Dimension d) :
    preRename (dimensionWeakening (n := n)) (singleDimension position) = identity := rfl

/-- Specializing the newest ordinary binder commutes with every
simultaneous substitution when the argument is substituted as well. -/
theorem singleTerm_thenDo (argument : LexicalTerm n d) (sigma : LexicalSubstitution n d m e) :
    (singleTerm argument).thenDo sigma = sigma.termBinder.thenDo (singleTerm (argument.subst sigma)) := by
  refine ext ?_ ?_
  · intro index
    refine Fin.cases rfl (fun old => ?_) index
    change sigma.variable old =
      ((sigma.variable old).rename termWeakening).subst (singleTerm (argument.subst sigma))
    rw [LexicalTerm.rename_subst, weaken_singleTerm, LexicalTerm.subst_identity]
  · intro index
    exact (Dimension.subst_identity (sigma.dimension index)).symm

/-- Specializing the newest interval binder commutes with every
simultaneous substitution at the substituted signed position. -/
theorem singleDimension_thenDo (position : Dimension d) (sigma : LexicalSubstitution n d m e) :
    (singleDimension position).thenDo sigma = sigma.dimensionBinder.thenDo (singleDimension (position.subst sigma.dimension)) := by
  refine ext ?_ ?_
  · intro index
    change sigma.variable index =
      ((sigma.variable index).rename dimensionWeakening).subst (singleDimension (position.subst sigma.dimension))
    rw [LexicalTerm.rename_subst, weaken_singleDimension, LexicalTerm.subst_identity]
  · intro index
    refine Fin.cases rfl (fun old => ?_) index
    change sigma.dimension old =
      ((sigma.dimension old).subst CubeSub.weaken).subst ((singleDimension (n := m) (position.subst sigma.dimension)).dimension)
    rw [Dimension.subst_compose]
    exact (Dimension.subst_identity (sigma.dimension old)).symm

end LexicalSubstitution

mutual
  theorem LexicalType.subst_compose :
      {n d m e p f : Nat} → (term : LexicalType n d) → (first : LexicalSubstitution n d m e) → (next : LexicalSubstitution m e p f) →
        (term.subst first).subst next = term.subst (first.thenDo next)
    | _, _, _, _, _, _, .name _, _, _ => rfl
    | _, _, _, _, _, _, .pi domain codomain, first, next
    | _, _, _, _, _, _, .sigma domain codomain, first, next => by
      simp only [LexicalType.subst, domain.subst_compose first next,
        codomain.subst_compose first.termBinder next.termBinder, LexicalSubstitution.thenDo_termBinder]
    | _, _, _, _, _, _, .path family lower upper, first, next => by
      simp only [LexicalType.subst, family.subst_compose first.dimensionBinder next.dimensionBinder,
        lower.subst_compose first next, upper.subst_compose first next,
        LexicalSubstitution.thenDo_dimensionBinder]

  theorem LexicalTerm.subst_compose :
      {n d m e p f : Nat} → (term : LexicalTerm n d) → (first : LexicalSubstitution n d m e) → (next : LexicalSubstitution m e p f) →
        (term.subst first).subst next = term.subst (first.thenDo next)
    | _, _, _, _, _, _, .name _, _, _
    | _, _, _, _, _, _, .variable _, _, _ => rfl
    | _, _, _, _, _, _, .lambda body, first, next => by
      simp only [LexicalTerm.subst, body.subst_compose first.termBinder next.termBinder,
        LexicalSubstitution.thenDo_termBinder]
    | _, _, _, _, _, _, .apply left right, first, next
    | _, _, _, _, _, _, .pair left right, first, next
    | _, _, _, _, _, _, .glue left right, first, next => by
      simp only [LexicalTerm.subst, left.subst_compose first next, right.subst_compose first next]
    | _, _, _, _, _, _, .first operand, first, next
    | _, _, _, _, _, _, .second operand, first, next
    | _, _, _, _, _, _, .unglue operand, first, next => by
      simp only [LexicalTerm.subst, operand.subst_compose first next]
    | _, _, _, _, _, _, .pathAbstract body, first, next => by
      simp only [LexicalTerm.subst, body.subst_compose first.dimensionBinder next.dimensionBinder,
        LexicalSubstitution.thenDo_dimensionBinder]
    | _, _, _, _, _, _, .pathApply path position, first, next => by
      simp only [LexicalTerm.subst, path.subst_compose first next, Dimension.subst_compose,
        LexicalSubstitution.thenDo_dimension]
    | _, _, _, _, _, _, .annotate type operand, first, next => by
      simp only [LexicalTerm.subst, type.subst_compose first next, operand.subst_compose first next]
    | _, _, _, _, _, _, .compose family cap walls, first, next => by
      simp only [LexicalTerm.subst, family.subst_compose first.dimensionBinder next.dimensionBinder,
        cap.subst_compose first next, walls.subst_compose first next, LexicalSubstitution.thenDo_dimensionBinder]

  theorem LexicalWalls.subst_compose :
      {n d m e p f : Nat} → (term : LexicalWalls n d) → (first : LexicalSubstitution n d m e) → (next : LexicalSubstitution m e p f) →
        (term.subst first).subst next = term.subst (first.thenDo next)
    | _, _, _, _, _, _, .empty, _, _ => rfl
    | _, _, _, _, _, _, .extend guard line rest, first, next => by
      simp only [LexicalWalls.subst, line.subst_compose first.dimensionBinder next.dimensionBinder,
        rest.subst_compose first next, LexicalSubstitution.thenDo_dimensionBinder, Dimension.subst_compose,
        LexicalSubstitution.thenDo_dimension]
end

namespace LexicalSubstitution

@[simp] theorem identity_thenDo (sigma : LexicalSubstitution n d m e) : identity.thenDo sigma = sigma := rfl

@[simp] theorem thenDo_identity (sigma : LexicalSubstitution n d m e) : sigma.thenDo identity = sigma :=
  ext (fun index => (sigma.variable index).subst_identity) (fun index => (sigma.dimension index).subst_identity)

theorem thenDo_assoc (first : LexicalSubstitution n d m e) (next : LexicalSubstitution m e p f)
    (last : LexicalSubstitution p f q g) : (first.thenDo next).thenDo last = first.thenDo (next.thenDo last) :=
  ext (fun index => (first.variable index).subst_compose next last)
    (fun index => (first.dimension index).subst_compose next.dimension last.dimension)

theorem ofRenaming_thenDo (first : LexicalRenaming n d m e) (next : LexicalRenaming m e p f) :
    ofRenaming (first.thenDo next) = (ofRenaming first).thenDo (ofRenaming next) := rfl

@[simp] theorem termBinder_identity : (identity : LexicalSubstitution n d n d).termBinder = identity := by
  unfold identity
  rw [ofRenaming_termBinder, LexicalRenaming.termBinder_identity]

@[simp] theorem dimensionBinder_identity : (identity : LexicalSubstitution n d n d).dimensionBinder = identity := by
  unfold identity
  rw [ofRenaming_dimensionBinder, LexicalRenaming.dimensionBinder_identity]

@[simp] theorem dimensionBinder_zero (sigma : LexicalSubstitution n d m e) :
    sigma.dimensionBinder.dimension 0 = .literal 0 true := rfl

@[simp] theorem dimensionBinder_succ (sigma : LexicalSubstitution n d m e) (index : Fin d) :
    sigma.dimensionBinder.dimension index.succ = (sigma.dimension index).subst CubeSub.weaken := rfl

theorem binders_commute (sigma : LexicalSubstitution n d m e) :
    sigma.termBinder.dimensionBinder = sigma.dimensionBinder.termBinder := by
  refine ext ?_ (fun _ => rfl)
  intro index
  refine Fin.cases rfl (fun old => ?_) index
  change ((sigma.variable old).rename termWeakening).rename dimensionWeakening =
    ((sigma.variable old).rename dimensionWeakening).rename termWeakening
  rw [LexicalTerm.rename_compose, LexicalTerm.rename_compose]
  exact congrArg (sigma.variable old).rename (LexicalRenaming.axes_commute Fin.succ CubeSub.weaken)

theorem singleDimension_as_renaming (position : Dimension d) :
    singleDimension (n := n) position = ofRenaming (.ofDimensions (Fin.cases position (fun index => .literal index true))) := rfl

end LexicalSubstitution

namespace LexicalSubstitutionExample

private def nested : LexicalTerm 1 1 :=
  .lambda (.compose (.name 0) (.variable 1) (.extend (.literal 0 true)
    (.pathApply (.variable 1) (.join (.literal 0 true) (.literal 1 false))) .empty))

private def sigma : LexicalSubstitution 1 1 1 1 :=
  ⟨fun _ => .pathApply (.variable 0) (.literal 0 false), fun _ => .literal 0 false⟩

/-- The replacement's variable shifts under the lambda and its
dimension shifts under the whole wall. Only the original guard and
position are acted on by the supplied dimension component. -/
theorem nested_wall_substitution : nested.subst sigma = .lambda (.compose (.name 0)
    (.pathApply (.variable 1) (.literal 0 false)) (.extend (.literal 0 false)
      (.pathApply (.pathApply (.variable 1) (.literal 1 false)) (.join (.literal 0 true) (.literal 1 true))) .empty)) :=
  rfl

end LexicalSubstitutionExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
