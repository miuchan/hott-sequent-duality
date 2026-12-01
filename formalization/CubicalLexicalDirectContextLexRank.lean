import CubicalLexicalDirectReductionContexts

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)

private def wallWords : {arity : Nat} → (Fin arity → List Bool) → List Bool
  | 0, _ => []
  | _ + 1, words => words 0 ++ wallWords (fun i => words i.succ)

/-- Record the root tag before the child words. Cut is tagged with
one and all other constructors with zero. Composition has four zero
bits of its own and visits the cap followed by the ordered walls. -/
def preorderWord : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → List Bool
  | _, _, _, _, .ascribe _ _ | _, _, _, _, .ascribeCode _ _
  | _, _, _, _, .name _ | _, _, _, _, .variable _ => [false]
  | _, _, _, _, .ascribeBuilt _ child | _, _, _, _, .ascribeBuiltCode _ child
  | _, _, _, _, .first child | _, _, _, _, .second child
  | _, _, _, _, .pathApply child _ | _, _, _, _, .unglue child => false :: child.preorderWord
  | _, _, _, _, .cut _ child => true :: child.preorderWord
  | _, _, _, _, .lambda _ body => false :: body.preorderWord
  | _, _, _, _, .apply left right | _, _, _, _, .pair _ _ left right =>
    false :: (left.preorderWord ++ right.preorderWord)
  | _, _, _, _, .pathAbstract body => false :: body.preorderWord
  | _, _, _, _, .pathAt _ lower upper body =>
    false :: ((lower.preorderWord ++ upper.preorderWord) ++ body.preorderWord)
  | _, _, _, _, .glue _ base part => false :: (base.preorderWord ++ part.preorderWord)
  | _, _, _, _, .compose _ cap _ walls =>
    false :: false :: false :: false :: (cap.preorderWord ++ wallWords (fun i => (walls i).preorderWord))

private theorem wallWords_length {arity : Nat} (words : Fin arity → List Bool) (weights : Fin arity → Nat)
    (lengths : ∀ i, (words i).length = weights i) :
    (wallWords words).length = wallWeight weights := by
  induction arity with
  | zero => rfl
  | succ arity ih =>
    simp only [wallWords, wallWeight, List.length_append, lengths 0]
    rw [ih (fun i => words i.succ) (fun i => weights i.succ) (fun i => lengths i.succ)]

theorem preorderWord_length {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (term : CutSource scope decls) :
    term.preorderWord.length = term.reductionWeight := by
  induction term with
  | compose family cap guards walls capLength wallLengths =>
    simp only [preorderWord, reductionWeight, List.length_cons, List.length_append, capLength,
      wallWords_length _ _ wallLengths]
  | _ => simp_all only [preorderWord, reductionWeight, List.length_cons, List.length_nil, List.length_append]

/-- Interpret the first bit as the most significant one. The length is
kept separately so leading zero bits are never lost in concatenation. -/
def preorderValue : List Bool → Nat
  | [] => 0
  | bit :: rest => (if bit then 2 ^ rest.length else 0) + preorderValue rest

theorem preorderValue_append (left right : List Bool) :
    preorderValue (left ++ right) = preorderValue left * 2 ^ right.length + preorderValue right := by
  induction left with
  | nil => simp [preorderValue]
  | cons bit left ih =>
    cases bit <;> simp [preorderValue, ih, Nat.pow_add, Nat.add_mul, Nat.add_assoc]

theorem preorderValue_lt_bound (word : List Bool) : preorderValue word < 2 ^ word.length := by
  induction word with
  | nil => decide
  | cons bit rest ih =>
    cases bit <;> simp only [preorderValue, List.length_cons, Bool.false_eq_true, ite_false, ite_true,
      Nat.zero_add, Nat.pow_succ] <;> omega

def preorderRank {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (term : CutSource scope decls) : Nat :=
  preorderValue term.preorderWord

theorem preorderRank_lt_bound {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (term : CutSource scope decls) :
    term.preorderRank < 2 ^ term.reductionWeight := by
  rw [← preorderWord_length term]
  exact preorderValue_lt_bound term.preorderWord

/-- The secondary rank is used only when the existing primary
reduction weight is tied. -/
def LexRankLt {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (after before : CutSource scope decls) : Prop :=
  after.reductionWeight < before.reductionWeight ∨
    (after.reductionWeight = before.reductionWeight ∧ after.preorderRank < before.preorderRank)

theorem cutAboveAscribe (ctx : SubstitutionContext)
    (type : Expr .formation ctx.m ctx.target.dimensionCount)
    (inside : CutSource ctx.source ctx.sourceDecls) (body : CutSource ctx.target ctx.targetDecls)
    (weights : (CutSource.ascribeBuilt type body).reductionWeight = (CutSource.cut ctx inside).reductionWeight) :
    LexRankLt (CutSource.ascribeBuilt type body) (CutSource.cut ctx inside) := by
  have children : body.reductionWeight = inside.reductionWeight := Nat.add_right_cancel weights
  refine Or.inr ⟨weights, ?_⟩
  simp only [preorderRank, preorderWord, preorderValue, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
  rw [preorderWord_length, ← children]
  exact Nat.lt_of_lt_of_le (preorderRank_lt_bound body) (Nat.le_add_right _ _)

private def WordLt (after before : List Bool) : Prop :=
  after.length < before.length ∨ (after.length = before.length ∧ preorderValue after < preorderValue before)

private theorem WordLt.appendPrefix {after before : List Bool} (step : WordLt after before) (front : List Bool) :
    WordLt (front ++ after) (front ++ before) := by
  rcases step with smaller | ⟨lengths, bits⟩
  · exact Or.inl (by simpa only [List.length_append] using Nat.add_lt_add_left smaller front.length)
  · refine Or.inr ⟨by simp only [List.length_append, lengths], ?_⟩
    simp only [preorderValue_append, lengths]
    exact Nat.add_lt_add_left bits _

private theorem WordLt.appendSuffix {after before : List Bool} (step : WordLt after before) (suffix : List Bool) :
    WordLt (after ++ suffix) (before ++ suffix) := by
  rcases step with smaller | ⟨lengths, bits⟩
  · exact Or.inl (by simpa only [List.length_append] using Nat.add_lt_add_right smaller suffix.length)
  · refine Or.inr ⟨by simp only [List.length_append, lengths], ?_⟩
    simp only [preorderValue_append]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right bits (Nat.pow_pos (by decide))) _

private theorem WordLt.prependBit {after before : List Bool} (step : WordLt after before) (tag : Bool) :
    WordLt (tag :: after) (tag :: before) :=
  step.appendPrefix [tag]

private theorem wallWords_lt_at {arity : Nat} {before after : Fin arity → List Bool} (index : Fin arity)
    (smaller : WordLt (after index) (before index)) (others : ∀ i, i ≠ index → before i = after i) :
    WordLt (wallWords after) (wallWords before) := by
  induction arity with
  | zero => exact index.elim0
  | succ arity ih =>
    cases index using Fin.cases with
    | zero =>
      have tail : (fun i : Fin arity => before i.succ) = fun i => after i.succ :=
        funext fun i => others i.succ (Fin.succ_ne_zero i)
      simp only [wallWords, tail]
      exact smaller.appendSuffix _
    | succ index =>
      have head := others 0 (Ne.symm (Fin.succ_ne_zero index))
      have tail := ih (before := fun i => before i.succ) (after := fun i => after i.succ) index smaller
        (fun i different => others i.succ (fun same => different (Fin.succ_inj.mp same)))
      simp only [wallWords, head]
      exact tail.appendPrefix (after 0)

private theorem wordLt_iff {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (after before : CutSource scope decls) :
    WordLt after.preorderWord before.preorderWord ↔ LexRankLt after before := by
  unfold WordLt LexRankLt preorderRank
  rw [preorderWord_length after, preorderWord_length before]

def RootLexDecreasing (rule : RootRelation) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {before after : CutSource scope decls},
    rule.moves before after → LexRankLt after before

/-- A lexicographic descent lifts through every actual term
position. For a whole wall, the word order is the fixed `Fin` order. -/
theorem ContextStep.decreasesLex {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {before after : CutSource scope decls}
    {rule : RootRelation} (step : ContextStep rule before after) (roots : RootLexDecreasing rule) :
    LexRankLt after before := by
  apply (wordLt_iff after before).mp
  induction step with
  | root move => exact (wordLt_iff _ _).mpr (roots move)
  | ascribeBuilt _ _ ih => exact ih.prependBit false
  | ascribeBuiltCode _ _ ih => exact ih.prependBit false
  | cut _ _ ih => exact ih.prependBit true
  | lambda _ _ ih => exact ih.prependBit false
  | applyFn right _ ih => exact (ih.appendSuffix right.preorderWord).prependBit false
  | applyArg left _ ih => exact (ih.appendPrefix left.preorderWord).prependBit false
  | pairLeft _ _ right _ ih => exact (ih.appendSuffix right.preorderWord).prependBit false
  | pairRight _ _ left _ ih => exact (ih.appendPrefix left.preorderWord).prependBit false
  | first _ ih => exact ih.prependBit false
  | second _ ih => exact ih.prependBit false
  | pathAbstract _ ih => exact ih.prependBit false
  | pathLower _ upper body _ ih =>
    exact ((ih.appendSuffix upper.preorderWord).appendSuffix body.preorderWord).prependBit false
  | pathUpper _ lower body _ ih =>
    exact ((ih.appendPrefix lower.preorderWord).appendSuffix body.preorderWord).prependBit false
  | pathBody _ lower upper _ ih =>
    exact (ih.appendPrefix (lower.preorderWord ++ upper.preorderWord)).prependBit false
  | pathApply _ _ ih => exact ih.prependBit false
  | glueBase _ part _ ih => exact (ih.appendSuffix part.preorderWord).prependBit false
  | gluePart _ base _ ih => exact (ih.appendPrefix base.preorderWord).prependBit false
  | unglue _ ih => exact ih.prependBit false
  | composeCap _ _ walls _ ih =>
    exact (ih.appendSuffix (wallWords (fun i => (walls i).preorderWord))).appendPrefix [false, false, false, false]
  | composeWall _ cap _ index _ others ih =>
    have table := wallWords_lt_at index ih (fun i different => congrArg preorderWord (others i different))
    exact (table.appendPrefix cap.preorderWord).appendPrefix [false, false, false, false]

def lexRank {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (term : CutSource scope decls) : Nat × Nat :=
  (term.reductionWeight, term.preorderRank)

theorem LexRankLt.toProdLex {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {before after : CutSource scope decls} (step : LexRankLt after before) :
    Prod.Lex Nat.lt Nat.lt after.lexRank before.lexRank := by
  rcases step with weight | ⟨equal, bits⟩
  · exact Prod.Lex.left _ _ weight
  · unfold lexRank
    rw [equal]
    exact Prod.Lex.right _ bits

theorem ContextStep.lexStronglyNormalizing {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {rule : RootRelation} (roots : RootLexDecreasing rule) :
    WellFounded (fun after before : CutSource scope decls => ContextStep rule before after) :=
  Subrelation.wf (fun step => (step.decreasesLex roots).toProdLex)
    (InvImage.wf lexRank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
