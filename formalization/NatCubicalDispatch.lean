import NatCubicalSides

namespace NatCubical.Dispatch

open CCHMGeometry Sides

/-- Expressions for a composition over core natural-number terms. Core
    terms include cap-derived boxes, and each chart line is itself a whole
    term in that core. A result can retain a varying-side box. -/
inductive Expr (variables : Nat) where
  | core (term : Term variables)
  | succ (previous : Expr variables)
  | box (cap : Term variables) (side : Side variables)

inductive SameSide : Side variables → Side variables → Prop
  | nil : SameSide [] []
  | cons :
    a.profile = b.profile → LocalConversion (openMask a.mask) a.line b.line → SameSide left right →
      SameSide (a :: left) (b :: right)

def ZeroSide (side : Side variables) : Prop :=
  ∀ branch ∈ side, branch.line = .zero

inductive Typed : Expr variables → Prop
  | core (term : Term variables) : Typed (.core term)
  | succ : Typed t → Typed (.succ t)
  | box : Valid cap side → Typed (.box cap side)

/-- The local equations of the varying-side fragment. For box congruence,
    the lines are compared in the complete composition dimension within
    their declared charts. -/
inductive Eqn : Expr variables → Expr variables → Prop
  | refl : Typed t → Eqn t t
  | symm : Eqn a b → Eqn b a
  | trans : Eqn a b → Eqn b c → Eqn a c
  | core : Conversion a b → Eqn (.core a) (.core b)
  | succ : Eqn a b → Eqn (.succ a) (.succ b)
  | coreSucc (term : Term variables) : Eqn (.core (.succ term)) (.succ (.core term))
  | boxCongr :
      Valid a left → Valid b right → Conversion a b → SameSide left right →
      Eqn (.box a left) (.box b right)
  | coverCongr :
      Valid a left → Valid b right → Conversion a b → CoverEq left right →
      Eqn (.box a left) (.box b right)
  | full :
      Valid cap side → branch ∈ side → branch.profile = [] →
      Eqn (.box cap side) (.core (closeAt true branch.line))
  | zero : Valid .zero side → ZeroSide side → Eqn (.box .zero side) (.core .zero)
  | successor :
      Valid (.succ cap) (mapLines Term.succ side) → Valid cap side →
      Eqn (.box (.succ cap) (mapLines Term.succ side)) (.succ (.box cap side))

theorem SameSide.append {left right earlier later : Side variables}
    (first : SameSide left right) (second : SameSide earlier later) :
    SameSide (left ++ earlier) (right ++ later) := by
  induction first with
  | nil => exact second
  | cons profiles lines _ ih => exact .cons profiles lines ih

private theorem branch_reindex_agrees (sub : MixedSubstitution source target)
    (left right : Branch source) (profiles : left.profile = right.profile)
    (lines : LocalConversion (openMask left.mask) left.line right.line) :
    SameSide (left.reindex sub) (right.reindex sub) := by
  have sameImage : left.imageMask sub = right.imageMask sub := by
    simp only [Branch.imageMask, Branch.mask, profiles]
  have whole := local_substitute (liftThrough sub) (newMask :=
      (openMask left.mask).subst (dimensionImage (liftDimensions sub.dimension)))
    ((faceImplies_iff _ _).mpr (fun _ _ h => h)) lines
  rw [openMask_substitution] at whole
  have chart_agreement (pieces : List Clause)
      (fromImage : ∀ p ∈ pieces, p ∈ (left.imageMask sub).clauses) :
      SameSide (pieces.map fun p => ⟨p, substitute (liftThrough sub) left.line⟩)
        (pieces.map fun p => ⟨p, substitute (liftThrough sub) right.line⟩) := by
    induction pieces with
    | nil => exact .nil
    | cons p rest ih =>
      have included := clause_implies (left.imageMask sub) (fromImage p List.mem_cons_self)
      exact .cons rfl (local_restrict (openMask_mono included) whole)
        (ih (fun q member => fromImage q (List.mem_cons_of_mem _ member)))
  unfold Branch.reindex
  rw [← sameImage]
  exact chart_agreement _ (fun _ member => (List.mem_filter.mp member).1)

theorem SameSide.reindex {left right : Side source}
    (equal : SameSide left right) (sub : MixedSubstitution source target) :
    SameSide (Sides.reindex sub left) (Sides.reindex sub right) := by
  induction equal with
  | nil => exact .nil
  | cons hProfiles hLines _ ih =>
    exact (branch_reindex_agrees sub _ _ hProfiles hLines).append ih

def reindexExpr (sub : MixedSubstitution source target) : Expr source → Expr target
  | .core term => .core (substitute sub term)
  | .succ previous => .succ (reindexExpr sub previous)
  | .box cap side => .box (substitute sub cap) (Sides.reindex sub side)

theorem Typed.reindex {term : Expr source} (typed : Typed term)
    (sub : MixedSubstitution source target) : Typed (reindexExpr sub term) := by
  induction typed with
  | core term => exact .core _
  | succ _ ih => exact .succ ih
  | box valid => exact .box valid.reindex

private theorem zero_side_reindex (sub : MixedSubstitution source target)
    {side : Side source} (zero : ZeroSide side) : ZeroSide (Sides.reindex sub side) := by
  intro branch member
  obtain ⟨old, oldMember, profile, _, _, rfl⟩ := reindex_entry member
  simp only [zero old oldMember, substitute]

/-- Reindexing preserves each primitive equation, with the fresh composition
    dimension kept fixed in every side line. -/
theorem Eqn.reindex {left right : Expr source} (equal : Eqn left right)
    (sub : MixedSubstitution source target) : Eqn (reindexExpr sub left) (reindexExpr sub right) := by
  induction equal with
  | refl typed => exact .refl (typed.reindex sub)
  | symm _ ih => exact .symm ih
  | trans _ _ ihLeft ihRight => exact .trans ihLeft ihRight
  | core equal => exact .core (substitute_preserves_conversion sub equal)
  | succ _ ih => exact .succ ih
  | coreSucc term => exact .coreSucc (substitute sub term)
  | boxCongr leftValid rightValid equal agreement =>
    exact .boxCongr leftValid.reindex rightValid.reindex (substitute_preserves_conversion sub equal)
      (agreement.reindex sub)
  | coverCongr leftValid rightValid equal agreement =>
    exact .coverCongr leftValid.reindex rightValid.reindex (substitute_preserves_conversion sub equal)
      (agreement.reindex sub)
  | @full cap side branch valid member full =>
    change Eqn (.box (substitute sub cap) (Sides.reindex sub side))
      (.core (substitute sub (closeAt true branch.line)))
    rw [← closeAt_lift]
    exact .full valid.reindex (reindex_full_entry sub member full) rfl
  | zero valid zero => exact .zero valid.reindex (zero_side_reindex sub zero)
  | @successor cap side valid previous =>
    have reindexed := valid.reindex (sub := sub)
    change Valid (.succ (substitute sub cap)) (Sides.reindex sub (mapLines Term.succ side)) at reindexed
    rw [reindex_map_succ] at reindexed
    change Eqn (.box (.succ (substitute sub cap)) (Sides.reindex sub (mapLines Term.succ side)))
      (.succ (.box (substitute sub cap) (Sides.reindex sub side)))
    rw [reindex_map_succ]
    exact .successor reindexed previous.reindex

theorem Eqn.typed {a b : Expr variables} (equal : Eqn a b) : Typed a ∧ Typed b := by
  induction equal with
  | refl typed => exact ⟨typed, typed⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ left right => exact ⟨left.1, right.2⟩
  | core _ => exact ⟨.core _, .core _⟩
  | succ _ ih => exact ⟨.succ ih.1, .succ ih.2⟩
  | coreSucc _ => exact ⟨.core _, .succ (.core _)⟩
  | boxCongr a b _ _ | coverCongr a b _ _ => exact ⟨.box a, .box b⟩
  | full valid _ _ => exact ⟨.box valid, .core _⟩
  | zero valid _ => exact ⟨.box valid, .core _⟩
  | successor input previous => exact ⟨.box input, .succ (.box previous)⟩

/-- The sequence of chart subdivisions under nested substitutions may change
    the raw side list, but both histories denote the same typed composition. -/
theorem reindexExpr_comp (first : MixedSubstitution source middle)
    (second : MixedSubstitution middle target) {term : Expr source} (typed : Typed term) :
    Eqn (reindexExpr second (reindexExpr first term)) (reindexExpr (first.thenDo second) term) := by
  induction typed with
  | core term =>
    change Eqn (.core (substitute second (substitute first term)))
      (.core (substitute (first.thenDo second) term))
    rw [substitute_composition]
    exact .core (.refl _)
  | succ _ ih => exact .succ ih
  | @box cap side valid =>
    change Eqn (.box (substitute second (substitute first cap))
      (Sides.reindex second (Sides.reindex first side)))
      (.box (substitute (first.thenDo second) cap) (Sides.reindex (first.thenDo second) side))
    have caps : Conversion (substitute second (substitute first cap)) (substitute (first.thenDo second) cap) := by
      rw [substitute_composition]
      exact .refl _
    exact .coverCongr (valid.reindex (sub := first)).reindex valid.reindex caps
      (reindex_comp_cover valid first second)

theorem reindexExpr_identity {term : Expr variables} (typed : Typed term) :
    reindexExpr (MixedSubstitution.identity variables) term = term := by
  induction typed with
  | core term => simp only [reindexExpr, substitute_identity]
  | succ _ ih => simp only [reindexExpr, ih]
  | box valid => simp only [reindexExpr, substitute_identity, reindex_identity _ valid.profiles]

private def normalReadback (term : Term variables) : Term variables :=
  readback (normalize term)

/-- Inspect an already prepared side, with the full rule taking precedence.
    The only recursive call consumes a successor of the cap and removes one
    successor from every whole side line. -/
def dispatch (cap : Term variables) (side : Side variables) : Expr variables :=
  match fullBranch side with
  | some branch => .core (normalReadback (closeAt true branch.line))
  | none =>
    match cap with
    | .zero => if zeroOnly side then .core .zero else .box .zero side
    | .succ previous =>
      match predecessors side with
      | some earlier => .succ (dispatch previous earlier)
      | none => .box (.succ previous) side
    | .var _ | .box _ _ => .box cap side
termination_by structural cap

theorem dispatch_sound (cap : Term variables) (side : Side variables) (valid : Valid cap side) :
    Eqn (.box cap side) (dispatch cap side) := by
  induction cap generalizing side with
  | zero =>
    rw [dispatch]
    cases found : fullBranch side with
    | some branch =>
      obtain ⟨member, empty⟩ := fullBranch_sound found
      exact .trans (.full valid member empty) (.core (normalize_sound _))
    | none =>
      by_cases tested : zeroOnly side = true
      · simpa [tested] using Eqn.zero valid ((zeroOnly_iff side).mp tested)
      · simpa [tested] using Eqn.refl (.box valid)
  | var index =>
    rw [dispatch]
    cases found : fullBranch side with
    | some branch =>
      obtain ⟨member, empty⟩ := fullBranch_sound found
      exact .trans (.full valid member empty) (.core (normalize_sound _))
    | none => exact .refl (.box valid)
  | box extent cap _ =>
    rw [dispatch]
    cases found : fullBranch side with
    | some branch =>
      obtain ⟨member, empty⟩ := fullBranch_sound found
      exact .trans (.full valid member empty) (.core (normalize_sound _))
    | none => exact .refl (.box valid)
  | succ cap ih =>
    rw [dispatch]
    cases found : fullBranch side with
    | some branch =>
      obtain ⟨member, empty⟩ := fullBranch_sound found
      exact .trans (.full valid member empty) (.core (normalize_sound _))
    | none =>
      cases stripped : predecessors side with
      | none => exact .refl (.box valid)
      | some earlier =>
        have allSucc := predecessors_sound stripped
        have nextValid : Valid cap earlier := Valid.predecessors (allSucc ▸ valid)
        have step : Eqn (.box (.succ cap) side) (.succ (.box cap earlier)) := by
          rw [allSucc]
          exact .successor (allSucc ▸ valid) nextValid
        exact .trans step (.succ (ih earlier nextValid))

theorem valid_replace_cap {left right : Term variables} {side : Side variables}
    (valid : Valid left side) (equal : Conversion left right) : Valid right side := by
  refine ⟨valid.profiles, ?_, valid.overlaps⟩
  intro branch member profile chartMember consistent
  exact .trans
    (substitute_preserves_conversion (chart variables profile) (.symm equal))
    (valid.lower branch member profile chartMember consistent)

theorem prepare_agrees (side : Side variables) : SameSide side (prepare side) := by
  induction side with
  | nil => exact .nil
  | cons branch rest ih => exact .cons rfl branch.prepare_agrees ih

def evaluateBox (cap : Term variables) (side : Side variables) : Expr variables :=
  dispatch (normalReadback cap) (prepare side)

theorem evaluateBox_sound (cap : Term variables) (side : Side variables) (valid : Valid cap side) :
    Eqn (.box cap side) (evaluateBox cap side) := by
  have preparedValid := (valid_replace_cap valid (normalize_sound cap)).prepare
  exact .trans (.boxCongr valid preparedValid (normalize_sound cap) (prepare_agrees side))
    (dispatch_sound _ _ preparedValid)

private def selected (profile : Clause) (side : Side variables) : Option (Branch variables) :=
  side.find? (fun branch => containsClause profile branch.profile)

def upperCode (profile : Clause) (branch : Branch variables) : Normal variables :=
  normalize (onChart profile (closeAt true branch.line))

/-- Observe a result on an outer chart. A residual box has an observable
    value on any chart forcing one of its exterior clauses. -/
def observe (profile : Clause) : Expr variables → Option (Normal variables)
  | .core term => some (normalize (onChart profile term))
  | .succ previous => (observe profile previous).map Normal.succ
  | .box _ side => (selected profile side).map (upperCode profile)

private theorem branch_holds {profile : Clause} {branch : Branch variables}
    (included : ∀ literal ∈ branch.profile, literal ∈ profile) :
    branch.mask.holds profile = true :=
  (eval_clauseFormula profile.contains branch.profile).mpr
    (fun l member => List.contains_iff_mem.mpr (included l member))

private theorem observe_box {cap : Term variables} {side : Side variables}
    (valid : Valid cap side) {profile : Clause} (consistent : Consistent profile)
    {branch : Branch variables} (member : branch ∈ side)
    (included : ∀ literal ∈ branch.profile, literal ∈ profile) :
    observe profile (Expr.box cap side) = some (upperCode profile branch) := by
  change (selected profile side).map (upperCode profile) = _
  cases chosen : selected profile side with
  | none =>
    have accepted : containsClause profile branch.profile = true := by
      simpa only [containsClause, List.all_eq_true, List.contains_iff_mem] using included
    exact (List.find?_eq_none.mp chosen branch member accepted).elim
  | some first =>
    have firstMember := List.mem_of_find?_eq_some
      (show side.find? (fun b => containsClause profile b.profile) = some first from chosen)
    have firstAccepts := List.find?_some
      (show side.find? (fun b => containsClause profile b.profile) = some first from chosen)
    have firstIncluded : ∀ l ∈ first.profile, l ∈ profile := by
      simpa only [containsClause, List.all_eq_true, List.contains_iff_mem] using firstAccepts
    have inside : (intersection first branch).holds profile = true := by
      change (first.mask.holds profile && branch.mask.holds profile) = true
      rw [Bool.and_eq_true]
      exact ⟨branch_holds firstIncluded, branch_holds included⟩
    exact congrArg some (normalize_equal
      (local_at_profile (valid.endpoints_overlap firstMember member true) consistent inside))

private theorem observe_full {cap : Term variables} {side : Side variables}
    (valid : Valid cap side) {profile : Clause} (consistent : Consistent profile)
    {first branch : Branch variables} (chosen : fullBranch side = some first)
    (member : branch ∈ side) (included : ∀ literal ∈ branch.profile, literal ∈ profile) :
    observe profile (.core (normalReadback (closeAt true first.line))) =
      some (upperCode profile branch) := by
  have equality := local_at_profile (valid.fullBranch_upper chosen member) consistent
    (branch_holds included)
  change some (normalize (onChart profile (normalReadback (closeAt true first.line)))) =
    some (upperCode profile branch)
  have replay := hereditary_normalize (chart variables profile) (closeAt true first.line)
  exact congrArg some (replay.trans (normalize_equal equality))

theorem dispatch_observes_upper (cap : Term variables) (side : Side variables)
    (valid : Valid cap side) (profile : Clause) (consistent : Consistent profile)
    (branch : Branch variables) (member : branch ∈ side)
    (included : ∀ l ∈ branch.profile, l ∈ profile) :
    observe profile (dispatch cap side) = some (upperCode profile branch) := by
  induction cap generalizing side branch <;> rw [dispatch] <;> cases full : fullBranch side
  all_goals try exact observe_full valid consistent full member included
  case zero.none =>
    by_cases allZero : zeroOnly side = true
    · have line := (zeroOnly_iff side).mp allZero branch member
      simp [allZero, upperCode, line, closeAt, onChart, substitute, normalize, observe]
    · simpa [allZero] using observe_box valid consistent member included
  case var.none => exact observe_box valid consistent member included
  case box.none => exact observe_box valid consistent member included
  case succ.none cap ih =>
    cases stripped : predecessors side with
    | none => exact observe_box valid consistent member included
    | some earlier =>
      have allSucc := predecessors_sound stripped
      have nextValid : Valid cap earlier := Valid.predecessors (allSucc ▸ valid)
      rw [allSucc] at member
      obtain ⟨previous, inEarlier, rfl⟩ := List.mem_map.mp member
      change (observe profile (dispatch cap earlier)).map Normal.succ = _
      rw [ih earlier nextValid previous inEarlier included]
      rfl

theorem evaluateBox_observes_upper (cap : Term variables) (side : Side variables)
    (valid : Valid cap side) (profile : Clause) (consistent : Consistent profile)
    (branch : Branch variables) (member : branch ∈ side)
    (included : ∀ l ∈ branch.profile, l ∈ profile) :
    observe profile (evaluateBox cap side) = some (upperCode profile branch) := by
  have preparedValid := (valid_replace_cap valid (normalize_sound cap)).prepare
  have inPrepared : branch.prepare ∈ prepare side := List.mem_map.mpr ⟨branch, member, rfl⟩
  have endMatches := local_at_profile (branch.prepare_end true) consistent (branch_holds included)
  exact (dispatch_observes_upper _ _ preparedValid profile consistent branch.prepare inPrepared
    included).trans (congrArg some (normalize_equal endMatches).symm)

/-- Reindex the whole side line while holding its fresh composition
    dimension fixed. Every chart in the image of a branch observes the
    substituted original upper endpoint. -/
theorem reindexed_observes_upper (sub : MixedSubstitution source target)
    {cap : Term source} {side : Side source} (valid : Valid cap side)
    (profile : Clause) (consistent : Consistent profile)
    {branch : Branch source} (member : branch ∈ side)
    (active : (branch.imageMask sub).holds profile = true) :
    observe profile (evaluateBox (substitute sub cap) (reindex sub side)) =
      some (normalize (onChart profile (substitute sub (closeAt true branch.line)))) := by
  obtain ⟨clause, inImage, implied⟩ := (holds_iff_clause _ _).mp active
  have validClause : Consistent clause :=
    fun l member opposite => consistent l (implied l member) (implied _ opposite)
  let newBranch : Branch target := ⟨clause, substitute (liftThrough sub) branch.line⟩
  have inSide : newBranch ∈ reindex sub side := by
    apply List.mem_flatMap.mpr
    exact ⟨branch, member, List.mem_map.mpr
      ⟨clause, List.mem_filter.mpr ⟨inImage, (consistentB_iff clause).mpr validClause⟩, rfl⟩⟩
  have observed := evaluateBox_observes_upper _ _ valid.reindex profile consistent newBranch inSide implied
  simpa only [upperCode, newBranch, closeAt_lift] using observed

def evaluate : Expr variables → Expr variables
  | .core term => .core (normalReadback term)
  | .succ expr => .succ (evaluate expr)
  | .box cap side => evaluateBox cap side

theorem evaluate_sound {expr : Expr variables} (input : Typed expr) :
    Eqn expr (evaluate expr) := by
  induction input with
  | core term => exact .core (normalize_sound term)
  | succ _ ih => exact .succ ih
  | box valid => exact evaluateBox_sound _ _ valid

/-- Evaluation and a mixed substitution commute up to the exact equations,
    including when a previously dormant exterior face becomes full. -/
theorem evaluate_reindex (sub : MixedSubstitution source target) {term : Expr source}
    (typed : Typed term) :
    Eqn (reindexExpr sub (evaluate term)) (evaluate (reindexExpr sub term)) :=
  .trans (.symm ((evaluate_sound typed).reindex sub)) (evaluate_sound (typed.reindex sub))

def hereditary (sub : MixedSubstitution source target) (term : Expr source) : Expr target :=
  evaluate (reindexExpr sub term)

theorem hereditary_identity {term : Expr variables} (typed : Typed term) :
    Eqn (hereditary (MixedSubstitution.identity variables) term) term := by
  rw [hereditary, reindexExpr_identity typed]
  exact .symm (evaluate_sound typed)

theorem hereditary_comp (first : MixedSubstitution source middle)
    (second : MixedSubstitution middle target) {term : Expr source} (typed : Typed term) :
    Eqn (hereditary second (hereditary first term)) (hereditary (first.thenDo second) term) := by
  have firstSound := evaluate_sound (typed.reindex first)
  exact .trans (.symm (evaluate_sound (firstSound.typed.2.reindex second)))
    (.trans (.symm (firstSound.reindex second))
      (.trans (reindexExpr_comp first second typed)
        (evaluate_sound (typed.reindex (first.thenDo second)))))

def checkTyped : Expr variables → Bool
  | .core _ => true
  | .succ previous => checkTyped previous
  | .box cap side => check cap side

theorem checkTyped_iff (term : Expr variables) : checkTyped term = true ↔ Typed term := by
  induction term with
  | core term => exact ⟨fun _ => .core term, fun _ => rfl⟩
  | succ previous ih =>
    exact ⟨fun h => .succ (ih.mp h), fun h => by cases h with | succ valid => exact ih.mpr valid⟩
  | box cap side =>
    exact ⟨fun h => .box ((check_iff cap side).mp h), fun h => by
      cases h with | box valid => exact (check_iff cap side).mpr valid⟩

private def instructions : Expr variables → Expr variables × List (Expr variables → Expr variables)
  | .core t => (.core t, [evaluate])
  | .succ t =>
    let (start, steps) := instructions t
    (start, steps ++ [Expr.succ])
  | .box cap side => (.box cap side, [evaluate])

private theorem instructions_eval (term : Expr variables) :
    (instructions term).2.foldl (fun state next => next state) (instructions term).1 =
      evaluate term := by
  induction term with
  | core _ => rfl
  | succ t ih =>
    cases tape : instructions t
    simp [tape, instructions, evaluate, ← ih]
  | box _ _ => rfl

def compile (term : Expr variables) : ReadyCuts.Program :=
  ReadyCuts.Tape.program (instructions term).1 (instructions term).2

def root (term : Expr variables) : Fin (compile term).count :=
  ⟨(instructions term).2.length, by simp [compile, ReadyCuts.Tape.program]⟩

theorem compiled_evaluates (term : Expr variables) :
    ReadyCuts.canonical (compile term) (root term) = evaluate term := by
  have result := ReadyCuts.Tape.value_at (instructions term).1 (instructions term).2 (root term)
  change ReadyCuts.canonical (compile term) (root term) =
    ((instructions term).2.take (instructions term).2.length).foldl
      (fun state next => next state) (instructions term).1 at result
  rw [List.take_length] at result
  exact result.trans (instructions_eval term)

theorem terminal_root (term : Expr variables) (result : ReadyCuts.State (compile term))
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (compile term)) result)
    (terminal : ReadyCuts.Terminal result) :
    result.values (root term) = some (evaluate term) :=
  (ReadyCuts.final_values reaches terminal _).trans (congrArg some (compiled_evaluates term))

end NatCubical.Dispatch
