import CubicalNativeIntegratedPartialNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.SuppliedTerminal

open ScheduledRussellProducts (Small)
open NativeCutProof.NatNormalization
open RecursiveSystemTerms (pack)
open LexicalRussell.Direct.SyntaxKey (Tree)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

private theorem tree_size (tree : NativeJudgement.RuleTree) :
    sizeOf (NativeJudgement.RuleTree.node .leaf []) ≤ sizeOf tree := by
  cases tree with
  | node rule children =>
    cases rule <;> cases children <;> simp [NativeJudgement.RuleTree.node.sizeOf_spec] <;> omega

private theorem fork_number (left right : Tree) : 1 ≤ (Tree.fork left right).number := by
  rw [Tree.number]
  omega

private theorem skeleton_number (proof : NativeJudgement true scope a) : 1 ≤ proof.skeleton.number := by
  cases proof <;> exact fork_number _ _

private theorem lex_no {C D : Type} {first : C → C → Prop} {second : D → D → Prop}
    {x y : C} {a b : D} (noFirst : ¬ first x y) (noSecond : ¬ second a b) :
    ¬ Prod.Lex first second (x, a) (y, b) := by
  intro step
  cases step with
  | left _ _ edge => exact noFirst edge
  | right _ edge => exact noSecond edge

/-- A supplied proof with a literal primitive formation has minimal
    native rank. It is a genuine terminal state of the full relation. -/
theorem terminal (value : Section A) :
    ∀ next, ¬ Integrated.Full (pack (.supplied (scope := scope) (.given A) value)) next := by
  intro next move
  obtain ⟨later, exactStep⟩ := Integrated.full_progress move
  have smaller := Integrated.exact_rank exactStep
  change Prod.Lex (Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt) Nat.lt later.endpointSkeletonRank
    (((sizeOf (NativeJudgement.RuleTree.node .leaf []), 0), 0), 1) at smaller
  exact (lex_no (lex_no (lex_no (Nat.not_lt_of_ge (tree_size later.proof.tree)) (Nat.not_lt_zero _))
    (Nat.not_lt_zero _)) (Nat.not_lt_of_ge (skeleton_number later.proof))) smaller

private theorem lex_eq_of_noLeft {C D : Type} {first : C → C → Prop} {second : D → D → Prop}
    {x y : C} {a b : D} (noFirst : ¬ first x y) (step : Prod.Lex first second (x, a) (y, b)) : x = y := by
  cases step with
  | left _ _ edge => exact (noFirst edge).elim
  | right => rfl

private theorem nonempty_tree (rule : NativeJudgement.Rule) (first : NativeJudgement.RuleTree)
    (rest : List NativeJudgement.RuleTree) :
    sizeOf (NativeJudgement.RuleTree.node .leaf []) < sizeOf (NativeJudgement.RuleTree.node rule (first :: rest)) := by
  have same : sizeOf rule = sizeOf NativeJudgement.Rule.leaf := by cases rule <;> rfl
  have restSize : 1 ≤ sizeOf rest := by
    cases rest <;> simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;> omega
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec, same]
  omega

private theorem supplied_or_variable (proof : NativeCutProof scope)
    (tree : sizeOf proof.proof.tree = sizeOf (NativeJudgement.RuleTree.node .leaf []))
    (noCuts : proof.proof.explicitCuts = 0) (noConversions : proof.proof.conversionCount = 0) :
    (∃ (form : FormationCompiler.Derivation c proof.type), proof.proof = .supplied form proof.member) ∨
      ∃ index : Fin n, proof = pack (.variable scope index) := by
  obtain ⟨type, value, proof⟩ := proof
  cases proof
  case supplied => exact .inl ⟨_, rfl⟩
  case «variable» index => exact .inr ⟨index, rfl⟩
  case substitute => simp [NativeJudgement.explicitCuts] at noCuts
  case convert => simp [NativeJudgement.conversionCount] at noConversions
  all_goals
    change sizeOf (NativeJudgement.RuleTree.node _ (_ :: _)) = _ at tree
    exact ((Nat.ne_of_gt (nonempty_tree _ _ _)) tree).elim

/-- A supplied proof is terminal if its formation and section cannot
    also be read as a variable from the same ordinary context. -/
theorem terminal_without_matching_variable (form : FormationCompiler.Derivation c A) (value : Section A)
    (noVariable : ∀ index : Fin n,
      (pack (.variable scope index)).inferredMember ≠ (pack (.supplied (scope := scope) form value)).inferredMember) :
    ∀ next, ¬ Integrated.Full (pack (.supplied (scope := scope) form value)) next := by
  let initial := pack (.supplied (scope := scope) form value)
  intro next move
  obtain ⟨later, step⟩ := Integrated.full_progress move
  change Integrated.Exact initial later at step
  have lower := Integrated.exact_rank step
  have reads := (Integrated.exact_reads step).symm
  have sameRank := lex_eq_of_noLeft
    (lex_no (lex_no (Nat.not_lt_of_ge (tree_size later.proof.tree)) (Nat.not_lt_zero _))
      (Nat.not_lt_zero _)) lower
  change ((sizeOf later.proof.tree, later.proof.explicitCuts), later.proof.conversionCount) =
    ((sizeOf (NativeJudgement.RuleTree.node .leaf []), 0), 0) at sameRank
  rcases supplied_or_variable later (congrArg (fun x => x.1.1) sameRank)
      (congrArg (fun x => x.1.2) sameRank) (congrArg Prod.snd sameRank) with ⟨nextForm, nextProof⟩ | ⟨index, rfl⟩
  · obtain ⟨nextType, nextValue, nextProofValue⟩ := later
    dsimp only at nextForm nextProof
    subst nextProofValue
    have same : (⟨nextType, nextValue, nextForm⟩ : InferredMember c) = ⟨A, value, form⟩ := reads
    obtain ⟨sameType, sameValue, sameForm⟩ := InferredMember.mk.inj same
    cases sameType
    cases eq_of_heq sameValue
    cases eq_of_heq sameForm
    have reflexive : Integrated.Exact initial initial := step
    exact (lex_no (lex_no (lex_no (Nat.lt_irrefl _) (Nat.lt_irrefl _)) (Nat.lt_irrefl _))
      (Nat.lt_irrefl _) (Integrated.exact_rank reflexive)).elim
  · exact noVariable index reads

theorem terminal_without_variables (empty : n = 0) (form : FormationCompiler.Derivation c A) (value : Section A) :
    ∀ next, ¬ Integrated.Full (pack (.supplied (scope := scope) form value)) next := by
  subst n
  exact terminal_without_matching_variable form value fun index => index.elim0

/-- A variable formation is always one pull of a primitive formation. -/
def variableForm : {c : Presheaf.{0}} → {A : Small c} → FormationCompiler.Derivation c A → Bool
  | _, _, .pull (.given _) _ => true
  | _, _, _ => false

theorem terminal_of_shape (form : FormationCompiler.Derivation c A) (value : Section A)
    (different : variableForm form = false) :
    ∀ next, ¬ Integrated.Full (pack (.supplied (scope := scope) form value)) next := by
  apply terminal_without_matching_variable form value
  intro index same
  have detected := congrArg (fun member : InferredMember c => variableForm member.formation) same
  change true = variableForm form at detected
  rw [different] at detected
  contradiction

private def readSupplied (form : FormationCompiler.Derivation c A) (value : Section A) :
    Option (PLift (∀ next, ¬ Integrated.Full (pack (.supplied (scope := scope) form value)) next)) :=
  if shape : variableForm form = false then some ⟨terminal_of_shape form value shape⟩
  else if empty : n = 0 then some ⟨terminal_without_variables empty form value⟩
  else none

/-- Recognize a supplied terminal in an ordinary-variable-free scope or
    by the literal shape of its formation. -/
def read (proof : NativeCutProof scope) : Option (PLift (∀ next, ¬ Integrated.Full proof next)) :=
  match proof with
  | ⟨_, _, .supplied form value⟩ => readSupplied form value
  | _ => none

theorem read_without_variables (empty : n = 0) (form : FormationCompiler.Derivation c A) (value : Section A) :
    (read (pack (.supplied (scope := scope) form value))).isSome = true := by
  change (readSupplied (scope := scope) form value).isSome = true
  unfold readSupplied
  subst n
  split <;> rfl

theorem read_of_shape (form : FormationCompiler.Derivation c A) (value : Section A)
    (different : variableForm form = false) :
    (read (pack (.supplied (scope := scope) form value))).isSome = true := by
  change (readSupplied (scope := scope) form value).isSome = true
  unfold readSupplied
  rw [dite_eq_left different]
  rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.SuppliedTerminal
