import CubicalLexicalBetaConversion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalTerm

open SimpleFunctions (ReductionPath)

/-- A finite family of finite reductions can be performed on the
whole assignment. Components outside the active entry take the
reflexive parallel step. -/
private theorem assignmentPath {d : Nat} : ∀ {n : Nat}
    {first next : Fin n → LexicalTerm m d},
    (∀ index, ReductionPath ParallelTerm (first index) (next index)) →
    ReductionPath (fun table result => ∀ index, ParallelTerm (table index) (result index)) first next := by
  intro n
  induction n with
  | zero =>
    intro first next _
    have equal : first = next := funext fun i => i.elim0
    exact equal ▸ .refl first
  | succ n ih =>
    intro first next routes
    let before : Fin (n+1) → LexicalTerm m d := Fin.cases (first 0) (fun i : Fin n => first i.succ)
    let after : Fin (n+1) → LexicalTerm m d := Fin.cases (next 0) (fun i : Fin n => next i.succ)
    have beforeEq : before = first := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have afterEq : after = next := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    let step (source target : Fin (n+1) → LexicalTerm m d) : Prop :=
      ∀ index, ParallelTerm (source index) (target index)
    let middle : Fin (n+1) → LexicalTerm m d := Fin.cases (next 0) (fun i : Fin n => first i.succ)
    let changeHead (word : LexicalTerm m d) : Fin (n+1) → LexicalTerm m d :=
      Fin.cases word (fun i : Fin n => first i.succ)
    let changeTail (tail : Fin n → LexicalTerm m d) : Fin (n+1) → LexicalTerm m d :=
      Fin.cases (next 0) tail
    have head : ReductionPath step before middle := by
      refine (routes 0).lift changeHead ?_
      intro oldWord newWord moved
      apply ReductionPath.single
      intro index
      refine Fin.cases (motive := fun i => ParallelTerm (changeHead oldWord i) (changeHead newWord i))
        moved (fun _ => ParallelTerm.refl _) index
    have rest : ReductionPath step middle after := by
      refine (ih (fun i : Fin n => routes i.succ)).lift changeTail ?_
      intro oldTail newTail moved
      apply ReductionPath.single
      intro index
      refine Fin.cases (motive := fun i => ParallelTerm (changeTail oldTail i) (changeTail newTail i))
        (ParallelTerm.refl _) moved index
    exact beforeEq ▸ afterEq ▸ head.trans rest

/-- Join independently beta-convertible assignments at one actual
substitution. Its signed dimension component is the original one. -/
private theorem joinAssignments {n d m e : Nat} (first next : LexicalSubstitution n d m e)
    (sameDimensions : first.dimension = next.dimension)
    (converted : ∀ index, BetaConvertible (first.variable index) (next.variable index)) :
    ∃ joined : LexicalSubstitution n d m e,
      ReductionPath ParallelSubstitution first joined ∧ ReductionPath ParallelSubstitution next joined := by
  classical
  let joins (i : Fin n) := (converted i).join
  let words (i : Fin n) := Classical.choose (joins i)
  have left : ∀ i, ReductionPath ParallelTerm (first.variable i) (words i) :=
    fun i => (Classical.choose_spec (joins i)).1
  have right : ∀ i, ReductionPath ParallelTerm (next.variable i) (words i) :=
    fun i => (Classical.choose_spec (joins i)).2
  let lift (terms : Fin n → LexicalTerm m e) : LexicalSubstitution n d m e := ⟨terms, first.dimension⟩
  have firstEq : lift first.variable = first := by cases first; rfl
  have nextEq : lift next.variable = next :=
    LexicalSubstitution.ext (fun _ => rfl) (congrFun sameDimensions)
  have leftPath : ReductionPath ParallelSubstitution (lift first.variable) (lift words) := (assignmentPath left).lift lift (fun step => ReductionPath.single ⟨step, rfl⟩)
  have rightPath : ReductionPath ParallelSubstitution (lift next.variable) (lift words) := (assignmentPath right).lift lift (fun step => ReductionPath.single ⟨step, rfl⟩)
  exact ⟨lift words, firstEq ▸ leftPath, nextEq ▸ rightPath⟩

/-- Source beta conversion is compatible with replacing any finite
assignment by pointwise beta-convertible terms at the same dimensions.
The proof also allows the two original bodies to be beta-convertible. -/
theorem BetaConvertible.subst_congr {n d m e : Nat} {body nextBody : LexicalTerm n d}
    (heads : BetaConvertible body nextBody) {first next : LexicalSubstitution n d m e}
    (sameDimensions : first.dimension = next.dimension)
    (converted : ∀ index, BetaConvertible (first.variable index) (next.variable index)) :
    BetaConvertible (body.subst first) (nextBody.subst next) := by
  obtain ⟨middle, toMiddle, fromNext⟩ := joinAssignments first next sameDimensions converted
  have left := toMiddle.lift nextBody.subst
    (fun step => ReductionPath.single ((ParallelTerm.refl nextBody).substRelated step))
  have right := fromNext.lift nextBody.subst
    (fun step => ReductionPath.single ((ParallelTerm.refl nextBody).substRelated step))
  exact (heads.subst first).trans (iff_join.mpr ⟨_, left, right⟩)

/-- The open body can use its newest variable under any of the
lexical binders or in a whole Kan wall. -/
theorem BetaConvertible.singleTerm_congr {n d : Nat} {first next : LexicalTerm n d}
    (converted : BetaConvertible first next) (body : LexicalTerm (n+1) d) :
    BetaConvertible (body.subst (.singleTerm first)) (body.subst (.singleTerm next)) :=
  (.refl body : BetaConvertible body body).subst_congr rfl
    (fun index => Fin.cases converted (fun earlier => .refl (.variable earlier)) index)

theorem name_beta_normal (label : Nat) : (LexicalTerm.name label : LexicalTerm n d).BetaNormal := by
  intro target moved
  cases moved
  rfl

/-- Source beta equations alone distinguish different primitive
name tokens, even when a host interprets them by the same section. -/
theorem betaConvertible_names {firstLabel nextLabel : Nat} :
    BetaConvertible (LexicalTerm.name firstLabel : LexicalTerm n d) (.name nextLabel) ↔ firstLabel = nextLabel := by
  have normalized := BetaConvertible.iff_equal_normal
    (.refl (LexicalTerm.name firstLabel : LexicalTerm n d))
    (.refl (LexicalTerm.name nextLabel : LexicalTerm n d))
    (name_beta_normal firstLabel) (name_beta_normal nextLabel)
  exact normalized.trans ⟨fun same => LexicalTerm.name.inj same, fun same => congrArg LexicalTerm.name same⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalTerm
