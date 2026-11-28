import Std

namespace CCHMGeometry

abbrev Literal := Nat × Bool
abbrev Clause := List Literal

def opposite (literal : Literal) : Literal :=
  (literal.1, !literal.2)

@[simp] theorem opposite_opposite (literal : Literal) : opposite (opposite literal) = literal := by
  rcases literal with ⟨name, endpoint⟩
  cases endpoint <;> rfl

def Consistent (profile : Clause) : Prop :=
  ∀ literal ∈ profile, opposite literal ∉ profile

def consistentB (profile : Clause) : Bool :=
  profile.all (fun literal => !(profile.contains (opposite literal)))

theorem consistentB_iff (profile : Clause) : consistentB profile = true ↔ Consistent profile := by
  simp [consistentB, Consistent]

/-- Signed literals are separate generators for dimensions. The face semantics
    additionally requires consistency of the profile interpreting those literals. -/
inductive Formula where
  | bottom
  | top
  | atom (literal : Literal)
  | meet (left right : Formula)
  | join (left right : Formula)
  deriving Repr, DecidableEq

def Formula.eval (valuation : Literal → Bool) : Formula → Bool
  | .bottom => false
  | .top => true
  | .atom literal => valuation literal
  | .meet left right => left.eval valuation && right.eval valuation
  | .join left right => left.eval valuation || right.eval valuation

def Formula.clauses : Formula → List Clause
  | .bottom => []
  | .top => [[]]
  | .atom literal => [[literal]]
  | .meet left right =>
      left.clauses.flatMap (fun first => right.clauses.map (fun second => first ++ second))
  | .join left right => left.clauses ++ right.clauses

theorem eval_iff_clause (valuation : Literal → Bool) (formula : Formula) :
    formula.eval valuation = true ↔
      ∃ clause ∈ formula.clauses, ∀ literal ∈ clause, valuation literal = true := by
  induction formula with
  | bottom => simp [Formula.eval, Formula.clauses]
  | top => simp [Formula.eval, Formula.clauses]
  | atom literal =>
    constructor
    · intro h
      refine ⟨[literal], by simp [Formula.clauses], ?_⟩
      intro l hl
      have same := List.mem_singleton.mp hl
      subst l
      exact h
    · rintro ⟨clause, hc, evaluated⟩
      have same : clause = [literal] := by simpa [Formula.clauses] using hc
      subst clause
      exact evaluated literal (by simp)
  | meet left right leftIH rightIH =>
    rw [Formula.eval, Bool.and_eq_true, leftIH, rightIH]
    simp only [Formula.clauses, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨first, hFirst, evalFirst⟩, ⟨second, hSecond, evalSecond⟩⟩
      refine ⟨first ++ second, ⟨first, hFirst, second, hSecond, rfl⟩, ?_⟩
      intro literal hl
      rcases List.mem_append.mp hl with hl | hl
      · exact evalFirst literal hl
      · exact evalSecond literal hl
    · rintro ⟨_, ⟨first, hFirst, second, hSecond, rfl⟩, evaluated⟩
      exact ⟨⟨first, hFirst, fun l hl => evaluated l (List.mem_append_left _ hl)⟩,
        ⟨second, hSecond, fun l hl => evaluated l (List.mem_append_right _ hl)⟩⟩
  | join left right leftIH rightIH =>
    rw [Formula.eval, Bool.or_eq_true, leftIH, rightIH]
    simp only [Formula.clauses, List.mem_append]
    constructor
    · rintro (⟨clause, hClause, evaluated⟩ | ⟨clause, hClause, evaluated⟩)
      · exact ⟨clause, Or.inl hClause, evaluated⟩
      · exact ⟨clause, Or.inr hClause, evaluated⟩
    · rintro ⟨clause, hClause | hClause, evaluated⟩
      · exact Or.inl ⟨clause, hClause, evaluated⟩
      · exact Or.inr ⟨clause, hClause, evaluated⟩

def containsClause (profile clause : Clause) : Bool :=
  clause.all profile.contains

def Formula.holds (formula : Formula) (profile : Clause) : Bool :=
  formula.eval profile.contains

theorem holds_iff_clause (formula : Formula) (profile : Clause) :
    formula.holds profile = true ↔ ∃ clause ∈ formula.clauses, ∀ l ∈ clause, l ∈ profile := by
  simpa [Formula.holds] using eval_iff_clause profile.contains formula

def dimImplies (source target : Formula) : Bool :=
  source.clauses.all (fun clause => target.clauses.any (containsClause clause))

def faceImplies (source target : Formula) : Bool :=
  source.clauses.all (fun clause => !(consistentB clause) || target.clauses.any (containsClause clause))

theorem dimImplies_iff (source target : Formula) :
    dimImplies source target = true ↔
      ∀ valuation, source.eval valuation = true → target.eval valuation = true := by
  unfold dimImplies
  simp only [List.all_eq_true, List.any_eq_true, containsClause, List.contains_iff_mem]
  constructor
  · intro test valuation premise
    obtain ⟨clause, hc, evaluated⟩ := (eval_iff_clause valuation source).mp premise
    obtain ⟨next, hn, subset⟩ := test clause hc
    exact (eval_iff_clause valuation target).mpr
      ⟨next, hn, fun literal hl => evaluated literal (subset literal hl)⟩
  · intro implication clause hc
    have premise : source.holds clause = true :=
      (holds_iff_clause source clause).mpr ⟨clause, hc, fun _ hl => hl⟩
    exact (holds_iff_clause target clause).mp (implication clause.contains premise)

/-- Face equality examines partial consistent profiles, including the empty
    profile. In particular this test does not identify i=0 ∨ i=1 with the top face. -/
theorem faceImplies_iff (source target : Formula) :
    faceImplies source target = true ↔
      ∀ profile, Consistent profile → source.holds profile = true → target.holds profile = true := by
  unfold faceImplies
  simp only [List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    containsClause, List.contains_iff_mem]
  constructor
  · intro test profile consistent premise
    obtain ⟨clause, hc, contained⟩ := (holds_iff_clause source profile).mp premise
    have cc : Consistent clause := fun l hl hOpp =>
      consistent l (contained l hl) (contained (opposite l) hOpp)
    rcases test clause hc with invalid | ⟨next, hn, subset⟩
    · rw [(consistentB_iff clause).mpr cc] at invalid
      contradiction
    · exact (holds_iff_clause target profile).mpr
        ⟨next, hn, fun l hl => contained l (subset l hl)⟩
  · intro implication clause hc
    cases valid : consistentB clause with
    | false => exact Or.inl rfl
    | true =>
      have premise := (holds_iff_clause source clause).mpr ⟨clause, hc, fun _ hl => hl⟩
      exact Or.inr ((holds_iff_clause target clause).mp
        (implication clause ((consistentB_iff clause).mp valid) premise))

def dimEqual (left right : Formula) : Bool :=
  dimImplies left right && dimImplies right left

def faceEqual (left right : Formula) : Bool :=
  faceImplies left right && faceImplies right left

theorem dimEqual_iff (left right : Formula) :
    dimEqual left right = true ↔ ∀ valuation, left.eval valuation = right.eval valuation := by
  rw [dimEqual, Bool.and_eq_true, dimImplies_iff, dimImplies_iff]
  constructor
  · intro ⟨forward, reverse⟩ valuation
    cases hl : left.eval valuation <;> cases hr : right.eval valuation
    · rfl
    · have := reverse valuation hr; simp [hl] at this
    · have := forward valuation hl; simp [hr] at this
    · rfl
  · intro equality
    exact ⟨fun v h => (equality v).symm.trans h, fun v h => (equality v).trans h⟩

theorem faceEqual_iff (left right : Formula) :
    faceEqual left right = true ↔
      ∀ profile, Consistent profile → left.holds profile = right.holds profile := by
  rw [faceEqual, Bool.and_eq_true, faceImplies_iff, faceImplies_iff]
  constructor
  · intro ⟨forward, reverse⟩ profile hp
    cases hl : left.holds profile <;> cases hr : right.holds profile
    · rfl
    · have := reverse profile hp hr; simp [hl] at this
    · have := forward profile hp hl; simp [hr] at this
    · rfl
  · intro equality
    exact ⟨fun p hp h => (equality p hp).symm.trans h, fun p hp h => (equality p hp).trans h⟩

def Formula.neg : Formula → Formula
  | .bottom => .top
  | .top => .bottom
  | .atom literal => .atom (opposite literal)
  | .meet left right => .join left.neg right.neg
  | .join left right => .meet left.neg right.neg

def dual (valuation : Literal → Bool) (literal : Literal) : Bool :=
  !(valuation (opposite literal))

theorem eval_neg (formula : Formula) (valuation : Literal → Bool) :
    formula.neg.eval valuation = !(formula.eval (dual valuation)) := by
  induction formula with
  | bottom => rfl
  | top => rfl
  | atom literal => simp [Formula.neg, Formula.eval, dual]
  | meet left right leftIH rightIH =>
    simp [Formula.neg, Formula.eval, leftIH, rightIH, Bool.not_and]
  | join left right leftIH rightIH =>
    simp [Formula.neg, Formula.eval, leftIH, rightIH, Bool.not_or]

def Formula.subst (image : Literal → Formula) : Formula → Formula
  | .bottom => .bottom
  | .top => .top
  | .atom literal => image literal
  | .meet left right => .meet (left.subst image) (right.subst image)
  | .join left right => .join (left.subst image) (right.subst image)

theorem eval_subst (formula : Formula) (image : Literal → Formula) (valuation : Literal → Bool) :
    (formula.subst image).eval valuation = formula.eval (fun l => (image l).eval valuation) := by
  induction formula <;> simp [Formula.subst, Formula.eval, *]

theorem eval_monotone (formula : Formula) {lower upper : Literal → Bool}
    (included : ∀ l, lower l = true → upper l = true)
    (evaluated : formula.eval lower = true) : formula.eval upper = true := by
  obtain ⟨clause, hc, contained⟩ := (eval_iff_clause lower formula).mp evaluated
  exact (eval_iff_clause upper formula).mpr ⟨clause, hc, fun l hl => included l (contained l hl)⟩

def clamp (profile : Clause) (valuation : Literal → Bool) (literal : Literal) : Bool :=
  if profile.contains literal then true
  else if profile.contains (opposite literal) then false
  else valuation literal

def specialize (profile : Clause) (formula : Formula) : Formula :=
  formula.subst (fun l =>
    if profile.contains l then .top
    else if profile.contains (opposite l) then .bottom
    else .atom l)

theorem eval_specialize (profile : Clause) (formula : Formula) (valuation : Literal → Bool) :
    (specialize profile formula).eval valuation = formula.eval (clamp profile valuation) := by
  unfold specialize
  rw [eval_subst]
  congr
  funext literal
  unfold clamp
  split
  · rfl
  · split <;> rfl

theorem clamp_bottom (profile : Clause) : clamp profile (fun _ => false) = profile.contains := by
  funext literal
  cases hit : profile.contains literal <;> cases skip : profile.contains (opposite literal) <;>
    simp only [clamp, hit, skip, Bool.false_eq_true, ite_false, ite_true]

theorem clamp_top {profile : Clause} (consistent : Consistent profile) :
    clamp profile (fun _ => true) = dual profile.contains := by
  funext literal
  cases hit : profile.contains literal with
  | false =>
    cases skip : profile.contains (opposite literal) <;>
      simp only [clamp, dual, hit, skip, Bool.false_eq_true, ite_false, ite_true] <;> rfl
  | true =>
    cases skip : profile.contains (opposite literal) with
    | false => simp only [clamp, dual, hit, skip, ite_true]; rfl
    | true => exact (consistent literal (List.contains_iff_mem.mp hit)
        (List.contains_iff_mem.mp skip)).elim

theorem clamp_bounds (profile : Clause) (valuation : Literal → Bool) (literal : Literal) :
    (clamp profile (fun _ => false) literal = true → clamp profile valuation literal = true) ∧
      (clamp profile valuation literal = true → clamp profile (fun _ => true) literal = true) := by
  cases hit : profile.contains literal <;> cases skip : profile.contains (opposite literal) <;>
    simp only [clamp, hit, skip, Bool.false_eq_true, ite_false, ite_true] <;> simp

/-- The face substitution associated to comparison with a dimension endpoint. -/
def endpoint (formula : Formula) (value : Bool) : Formula :=
  if value then formula else formula.neg

theorem forces_endpoint (profile : Clause) (consistent : Consistent profile)
    (formula : Formula) (value : Bool) :
    (endpoint formula value).holds profile = true ↔
      ∀ valuation, (specialize profile formula).eval valuation = value := by
  simp only [eval_specialize]
  cases value with
  | true =>
    change formula.holds profile = true ↔ _
    rw [Formula.holds, ← clamp_bottom]
    exact ⟨fun h valuation => eval_monotone formula (fun l => (clamp_bounds profile valuation l).1) h,
      fun h => h (fun _ => false)⟩
  | false =>
    change formula.neg.eval profile.contains = true ↔ _
    rw [eval_neg, ← clamp_top consistent]
    constructor
    · intro maximal valuation
      cases result : formula.eval (clamp profile valuation) with
      | false => rfl
      | true =>
        have contradiction := eval_monotone formula (fun l => (clamp_bounds profile valuation l).2)
          result
        simp [contradiction] at maximal
    · intro h
      simp [h (fun _ => true)]

theorem endpoints_disjoint (profile : Clause) (consistent : Consistent profile) (formula : Formula)
    (at_zero : (endpoint formula false).holds profile = true) :
    (endpoint formula true).holds profile ≠ true := by
  intro at_one
  have zeroValue := (forces_endpoint profile consistent formula false).mp at_zero (fun _ => false)
  have oneValue := (forces_endpoint profile consistent formula true).mp at_one (fun _ => false)
  exact Bool.noConfusion (zeroValue.symm.trans oneValue)

def relativeDimEqual (mask left right : Formula) : Bool :=
  mask.clauses.all (fun clause => !(consistentB clause) ||
    dimEqual (specialize clause left) (specialize clause right))

theorem relativeDimEqual_iff (mask left right : Formula) :
    relativeDimEqual mask left right = true ↔
      ∀ clause ∈ mask.clauses, Consistent clause →
        ∀ valuation, (specialize clause left).eval valuation = (specialize clause right).eval valuation := by
  unfold relativeDimEqual
  simp only [List.all_eq_true, Bool.or_eq_true, dimEqual_iff]
  constructor
  · intro test clause hc consistent
    rcases test clause hc with invalid | equal
    · rw [(consistentB_iff clause).mpr consistent] at invalid
      contradiction
    · exact equal
  · intro equal clause hc
    cases valid : consistentB clause with
    | false => exact Or.inl rfl
    | true => exact Or.inr (equal clause hc ((consistentB_iff clause).mp valid))

/-- A source chart making the substituted target face full selects one
    target clause, forcing each of its dimension assignments. -/
theorem select_target_clause (image : Nat → Formula) (target : Formula)
    (sourceProfile : Clause) (consistent : Consistent sourceProfile)
    (full : (target.subst (fun l => endpoint (image l.1) l.2)).holds sourceProfile = true) :
    ∃ clause ∈ target.clauses,
      Consistent clause ∧
      ∀ literal ∈ clause, ∀ valuation,
        (specialize sourceProfile (image literal.1)).eval valuation = literal.2 := by
  unfold Formula.holds at full
  rw [eval_subst] at full
  obtain ⟨clause, hc, forced⟩ := (eval_iff_clause _ target).mp full
  have endpointForced (l : Literal) (hl : l ∈ clause) :
      ∀ valuation, (specialize sourceProfile (image l.1)).eval valuation = l.2 :=
    (forces_endpoint sourceProfile consistent (image l.1) l.2).mp (forced l hl)
  refine ⟨clause, hc, ?_, endpointForced⟩
  intro l hl repeated
  have collision := (endpointForced l hl (fun _ => false)).symm.trans
    (endpointForced (opposite l) repeated (fun _ => false))
  have impossible : l.2 = !l.2 := collision
  rcases l with ⟨index, value⟩
  cases value <;> cases impossible

structure LatticeModel where
  Carrier : Type u
  le : Carrier → Carrier → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  bottom : Carrier
  top : Carrier
  bottom_le : ∀ a, le bottom a
  le_top : ∀ a, le a top
  meet : Carrier → Carrier → Carrier
  join : Carrier → Carrier → Carrier
  le_meet_iff : ∀ {a b c}, le a (meet b c) ↔ le a b ∧ le a c
  join_le_iff : ∀ {a b c}, le (join a b) c ↔ le a c ∧ le b c
  distribute : ∀ a b c, meet a (join b c) = join (meet a b) (meet a c)

namespace LatticeModel

variable (model : LatticeModel)

def joinList (values : List model.Carrier) : model.Carrier :=
  values.foldr model.join model.bottom

def meetList (values : List model.Carrier) : model.Carrier :=
  values.foldr model.meet model.top

theorem joinList_le (values : List model.Carrier) (upper : model.Carrier) :
    model.le (model.joinList values) upper ↔ ∀ x ∈ values, model.le x upper := by
  induction values with
  | nil => simp [joinList, model.bottom_le]
  | cons value rest ih =>
    change model.le (model.join value (model.joinList rest)) upper ↔ _
    rw [model.join_le_iff, ih]
    simp

theorem le_meetList (values : List model.Carrier) (lower : model.Carrier) :
    model.le lower (model.meetList values) ↔ ∀ x ∈ values, model.le lower x := by
  induction values with
  | nil => simp [meetList, model.le_top]
  | cons value rest ih =>
    change model.le lower (model.meet value (model.meetList rest)) ↔ _
    rw [model.le_meet_iff, ih]
    simp

theorem joinList_append (left right : List model.Carrier) :
    model.joinList (left ++ right) = model.join (model.joinList left) (model.joinList right) := by
  have comparison (upper : model.Carrier) :
      model.le (model.joinList (left ++ right)) upper ↔
        model.le (model.join (model.joinList left) (model.joinList right)) upper := by
    rw [model.join_le_iff, model.joinList_le, model.joinList_le, model.joinList_le]
    simp only [List.mem_append]
    exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
      fun ⟨hl, hr⟩ x hx => hx.elim (hl x) (hr x)⟩
  exact model.antisymm
    ((comparison _).mpr (model.refl _)) ((comparison _).mp (model.refl _))

theorem meetList_append (left right : List model.Carrier) :
    model.meetList (left ++ right) = model.meet (model.meetList left) (model.meetList right) := by
  have comparison (lower : model.Carrier) :
      model.le lower (model.meetList (left ++ right)) ↔
        model.le lower (model.meet (model.meetList left) (model.meetList right)) := by
    rw [model.le_meet_iff, model.le_meetList, model.le_meetList, model.le_meetList]
    simp only [List.mem_append]
    exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
      fun ⟨hl, hr⟩ x hx => hx.elim (hl x) (hr x)⟩
  exact model.antisymm
    ((comparison _).mp (model.refl _)) ((comparison _).mpr (model.refl _))

theorem meet_comm (a b : model.Carrier) : model.meet a b = model.meet b a :=
  model.antisymm
    (model.le_meet_iff.mpr (model.le_meet_iff.mp (model.refl (model.meet a b))).symm)
    (model.le_meet_iff.mpr (model.le_meet_iff.mp (model.refl (model.meet b a))).symm)

theorem meet_joinList (left : model.Carrier) (right : List model.Carrier) :
    model.meet left (model.joinList right) = model.joinList (right.map (model.meet left)) := by
  induction right with
  | nil =>
    exact model.antisymm (model.le_meet_iff.mp (model.refl _)).2 (model.bottom_le _)
  | cons value rest ih =>
    change model.meet left (model.join value (model.joinList rest)) =
      model.join (model.meet left value) (model.joinList (rest.map (model.meet left)))
    rw [model.distribute, ih]

theorem joinList_meet (left : List model.Carrier) (right : model.Carrier) :
    model.meet (model.joinList left) right = model.joinList (left.map (fun x => model.meet x right)) := by
  rw [model.meet_comm, model.meet_joinList]
  congr
  funext x
  exact model.meet_comm right x

theorem joinList_flatMap {α : Type v} (left : List α) (build : α → List model.Carrier) :
    model.joinList (left.flatMap build) = model.joinList (left.map (fun x => model.joinList (build x))) := by
  induction left with
  | nil => rfl
  | cons item rest ih =>
    rw [List.flatMap_cons, model.joinList_append, ih]
    rfl

def eval (model : LatticeModel) (valuation : Literal → model.Carrier) : Formula → model.Carrier
  | .bottom => model.bottom
  | .top => model.top
  | .atom literal => valuation literal
  | .meet left right => model.meet (eval model valuation left) (eval model valuation right)
  | .join left right => model.join (eval model valuation left) (eval model valuation right)

def valueClause (valuation : Literal → model.Carrier) (clause : Clause) : model.Carrier :=
  model.meetList (clause.map valuation)

theorem valueClause_append (valuation : Literal → model.Carrier) (left right : Clause) :
    model.valueClause valuation (left ++ right) =
      model.meet (model.valueClause valuation left) (model.valueClause valuation right) := by
  simp only [valueClause, List.map_append, model.meetList_append]

theorem eval_clauses (valuation : Literal → model.Carrier) (formula : Formula) :
    model.eval valuation formula = model.joinList (formula.clauses.map (model.valueClause valuation)) := by
  induction formula with
  | bottom => rfl
  | top =>
    change model.top = model.join model.top model.bottom
    exact model.antisymm (model.join_le_iff.mp (model.refl _)).1
      (model.join_le_iff.mpr ⟨model.refl _, model.bottom_le _⟩)
  | atom l =>
    have meetTop : model.meet (valuation l) model.top = valuation l :=
      model.antisymm (model.le_meet_iff.mp (model.refl _)).1
        (model.le_meet_iff.mpr ⟨model.refl _, model.le_top _⟩)
    change valuation l = model.join (model.meet (valuation l) model.top) model.bottom
    rw [meetTop]
    exact model.antisymm (model.join_le_iff.mp (model.refl _)).1
      (model.join_le_iff.mpr ⟨model.refl _, model.bottom_le _⟩)
  | join left right ihLeft ihRight =>
    simp only [eval, Formula.clauses, ihLeft, ihRight, List.map_append, model.joinList_append]
  | meet left right ihLeft ihRight =>
    simp only [eval, Formula.clauses, ihLeft, ihRight, List.map_flatMap, List.map_map,
      model.joinList_flatMap, model.joinList_meet]
    apply congrArg model.joinList
    apply List.map_congr_left
    intro clause _
    simp only [Function.comp_def]
    rw [model.meet_joinList]
    simp only [List.map_map, Function.comp_def, model.valueClause_append]

theorem valueClause_le (valuation : Literal → model.Carrier) {source target : Clause}
    (covered : ∀ l ∈ target, l ∈ source) :
    model.le (model.valueClause valuation source) (model.valueClause valuation target) := by
  apply (model.le_meetList _ _).mpr
  intro value member
  obtain ⟨literal, hl, rfl⟩ := List.mem_map.mp member
  apply (model.le_meetList _ _).mp (model.refl (model.valueClause valuation source))
  exact List.mem_map.mpr ⟨literal, covered literal hl, rfl⟩

theorem clause_le_eval (valuation : Literal → model.Carrier) (formula : Formula) {clause : Clause}
    (member : clause ∈ formula.clauses) :
    model.le (model.valueClause valuation clause) (model.eval valuation formula) := by
  rw [model.eval_clauses]
  exact (model.joinList_le _ _).mp (model.refl _) _
    (List.mem_map.mpr ⟨clause, member, rfl⟩)

theorem dimImplies_sound (valuation : Literal → model.Carrier) (source target : Formula)
    (test : dimImplies source target = true) : model.le (model.eval valuation source) (model.eval valuation target) := by
  rw [model.eval_clauses valuation source]
  apply (model.joinList_le _ _).mpr
  intro value member
  obtain ⟨clause, hc, rfl⟩ := List.mem_map.mp member
  have evaluated : source.holds clause = true :=
    (holds_iff_clause source clause).mpr ⟨clause, hc, fun _ hl => hl⟩
  have targetHolds := (dimImplies_iff source target).mp test clause.contains evaluated
  obtain ⟨next, hn, included⟩ := (holds_iff_clause target clause).mp targetHolds
  exact model.trans (model.valueClause_le valuation included) (model.clause_le_eval valuation target hn)

theorem faceImplies_sound (valuation : Literal → model.Carrier) (source target : Formula)
    (disjoint : ∀ l, model.meet (valuation l) (valuation (opposite l)) = model.bottom)
    (test : faceImplies source target = true) : model.le (model.eval valuation source) (model.eval valuation target) := by
  rw [model.eval_clauses valuation source]
  apply (model.joinList_le _ _).mpr
  intro value member
  obtain ⟨clause, hc, rfl⟩ := List.mem_map.mp member
  cases checked : consistentB clause with
  | true =>
    have evaluated : source.holds clause = true :=
      (holds_iff_clause source clause).mpr ⟨clause, hc, fun _ hl => hl⟩
    have targetHolds := (faceImplies_iff source target).mp test clause
      ((consistentB_iff clause).mp checked) evaluated
    obtain ⟨next, hn, included⟩ := (holds_iff_clause target clause).mp targetHolds
    exact model.trans (model.valueClause_le valuation included) (model.clause_le_eval valuation target hn)
  | false =>
    have witness : ∃ l ∈ clause, opposite l ∈ clause := by
      by_cases consistent : Consistent clause
      · rw [(consistentB_iff clause).mpr consistent] at checked
        contradiction
      · unfold Consistent at consistent
        classical
        by_cases existsOpposite : ∃ l ∈ clause, opposite l ∈ clause
        · exact existsOpposite
        · exact (consistent (fun l hl ho => existsOpposite ⟨l, hl, ho⟩)).elim
    obtain ⟨literal, hl, oppositePresent⟩ := witness
    have lower := (model.le_meetList _ _).mp (model.refl (model.valueClause valuation clause))
    have toBottom : model.le (model.valueClause valuation clause) model.bottom := by
      rw [← disjoint literal]
      exact model.le_meet_iff.mpr ⟨lower _ (List.mem_map.mpr ⟨literal, hl, rfl⟩),
        lower _ (List.mem_map.mpr ⟨opposite literal, oppositePresent, rfl⟩)⟩
    exact model.trans toBottom (model.bottom_le _)

end LatticeModel

def booleanLattice : LatticeModel.{u} where
  Carrier := ULift Bool
  le a b := a.down = true → b.down = true
  refl := fun _ h => h
  trans := fun ab bc h => bc (ab h)
  antisymm := by
    intro a b ab ba
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    cases a <;> cases b <;> simp_all
  bottom := ⟨false⟩
  top := ⟨true⟩
  bottom_le := fun _ h => Bool.noConfusion h
  le_top := fun _ _ => rfl
  meet a b := ⟨a.down && b.down⟩
  join a b := ⟨a.down || b.down⟩
  le_meet_iff := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    cases a <;> cases b <;> cases c <;> decide
  join_le_iff := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    cases a <;> cases b <;> cases c <;> decide
  distribute := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    cases a <;> cases b <;> cases c <;> rfl

theorem eval_boolean (formula : Formula) (valuation : Literal → Bool) :
    (booleanLattice.eval (fun l => ⟨valuation l⟩) formula).down = formula.eval valuation := by
  induction formula with
  | bottom => rfl
  | top => rfl
  | atom _ => rfl
  | meet left right ihLeft ihRight =>
    change ((booleanLattice.eval (fun l => ⟨valuation l⟩) left).down &&
      (booleanLattice.eval (fun l => ⟨valuation l⟩) right).down) =
      (left.eval valuation && right.eval valuation)
    rw [ihLeft, ihRight]
  | join left right ihLeft ihRight =>
    change ((booleanLattice.eval (fun l => ⟨valuation l⟩) left).down ||
      (booleanLattice.eval (fun l => ⟨valuation l⟩) right).down) =
      (left.eval valuation || right.eval valuation)
    rw [ihLeft, ihRight]

/-- The dimension test is exact for bounded distributive lattices on the
    signed generators, with no disjointness axiom on opposite signs. -/
theorem dimImplies_exact (source target : Formula) :
    dimImplies source target = true ↔
      ∀ (model : LatticeModel.{u}) valuation, model.le (model.eval valuation source) (model.eval valuation target) := by
  constructor
  · intro test model valuation
    exact model.dimImplies_sound valuation source target test
  · intro valid
    apply (dimImplies_iff source target).mpr
    intro valuation
    have result := valid booleanLattice (fun l => ⟨valuation l⟩)
    change (booleanLattice.eval (fun l => ⟨valuation l⟩) source).down = true →
      (booleanLattice.eval (fun l => ⟨valuation l⟩) target).down = true at result
    simpa only [eval_boolean] using result

/-- The face test is exact for the same lattice presentation with the
    added disjointness equations for opposite endpoint faces. -/
theorem faceImplies_exact (source target : Formula) :
    faceImplies source target = true ↔
      ∀ (model : LatticeModel.{u}) (valuation : Literal → model.Carrier),
        (∀ l, model.meet (valuation l) (valuation (opposite l)) = model.bottom) →
        model.le (model.eval valuation source) (model.eval valuation target) := by
  constructor
  · intro test model valuation disjoint
    exact model.faceImplies_sound valuation source target disjoint test
  · intro valid
    apply (faceImplies_iff source target).mpr
    intro profile consistent
    have disjoint (l : Literal) :
        booleanLattice.meet ⟨profile.contains l⟩ ⟨profile.contains (opposite l)⟩ =
          booleanLattice.bottom := by
      change ULift.up (profile.contains l && profile.contains (opposite l)) = ULift.up false
      apply congrArg ULift.up
      cases first : profile.contains l with
      | false => rfl
      | true =>
        cases second : profile.contains (opposite l) with
        | false => rfl
        | true => exact (consistent l (List.contains_iff_mem.mp first)
            (List.contains_iff_mem.mp second)).elim
    have result := valid booleanLattice (fun l => ⟨profile.contains l⟩) disjoint
    change (booleanLattice.eval (fun l => ⟨profile.contains l⟩) source).down = true →
      (booleanLattice.eval (fun l => ⟨profile.contains l⟩) target).down = true at result
    simpa only [eval_boolean, Formula.holds] using result

def clauseFormula : Clause → Formula
  | [] => .top
  | first :: rest => .meet (.atom first) (clauseFormula rest)

def fromClauses : List Clause → Formula
  | [] => .bottom
  | first :: rest => .join (clauseFormula first) (fromClauses rest)

theorem eval_clauseFormula (valuation : Literal → Bool) (clause : Clause) :
    (clauseFormula clause).eval valuation = true ↔
      ∀ l ∈ clause, valuation l = true := by
  induction clause with
  | nil => simp [clauseFormula, Formula.eval]
  | cons literal rest ih =>
    rw [clauseFormula, Formula.eval, Bool.and_eq_true, Formula.eval, ih]
    simp

theorem eval_fromClauses (valuation : Literal → Bool) (clauses : List Clause) :
    (fromClauses clauses).eval valuation = true ↔
      ∃ c ∈ clauses, ∀ l ∈ c, valuation l = true := by
  induction clauses with
  | nil => simp [fromClauses, Formula.eval]
  | cons clause rest ih =>
    rw [fromClauses, Formula.eval, Bool.or_eq_true, eval_clauseFormula, ih]
    simp

/-- A universally quantified original face keeps just the clauses that
    do not mention the bound dimension. -/
def faceForall (name : Nat) (formula : Formula) : Formula :=
  fromClauses (formula.clauses.filter (fun c => c.all (fun l => l.1 != name)))

theorem faceForall_iff (name : Nat) (formula : Formula) (profile : Clause) :
    (faceForall name formula).holds profile = true ↔
      formula.holds (profile.filter (fun l => l.1 != name)) = true := by
  rw [Formula.holds, faceForall, eval_fromClauses, holds_iff_clause]
  simp only [List.mem_filter, List.all_eq_true, bne_iff_ne, List.contains_iff_mem]
  constructor
  · rintro ⟨clause, ⟨hc, unused⟩, included⟩
    exact ⟨clause, hc, fun l hl => ⟨included l hl, unused l hl⟩⟩
  · rintro ⟨clause, hc, included⟩
    exact ⟨clause, ⟨hc, fun l hl => (included l hl).2⟩, fun l hl => (included l hl).1⟩

def Formula.avoids (name : Nat) : Formula → Bool
  | .bottom | .top => true
  | .atom literal => literal.1 != name
  | .meet left right | .join left right => left.avoids name && right.avoids name

theorem holds_without_unused_dimension (name : Nat) (formula : Formula)
    (unused : formula.avoids name = true) (profile : Clause) :
    formula.holds (profile.filter (fun l => l.1 != name)) = formula.holds profile := by
  induction formula with
  | bottom => rfl
  | top => rfl
  | atom l =>
    have different : l.1 ≠ name := bne_iff_ne.mp unused
    change (profile.filter (fun l => l.1 != name)).contains l = profile.contains l
    have same :
        (profile.filter (fun l => l.1 != name)).contains l = true ↔ profile.contains l = true := by
      simp [List.mem_filter, different]
    cases before : profile.contains l <;>
      cases after : (profile.filter (fun l => l.1 != name)).contains l <;>
      simp_all
  | meet left right ihLeft ihRight =>
    change (left.avoids name && right.avoids name) = true at unused
    rw [Bool.and_eq_true] at unused
    obtain ⟨leftUnused, rightUnused⟩ := unused
    change (left.holds _ && right.holds _) = (left.holds profile && right.holds profile)
    rw [ihLeft leftUnused, ihRight rightUnused]
  | join left right ihLeft ihRight =>
    change (left.avoids name && right.avoids name) = true at unused
    rw [Bool.and_eq_true] at unused
    obtain ⟨leftUnused, rightUnused⟩ := unused
    change (left.holds _ || right.holds _) = (left.holds profile || right.holds profile)
    rw [ihLeft leftUnused, ihRight rightUnused]

/-- In the implication order, quantification is right adjoint to viewing
    a face in a context extended by a fresh dimension. -/
theorem faceForall_adjunction (name : Nat) (constant target : Formula)
    (fresh : constant.avoids name = true) :
    faceImplies constant (faceForall name target) = true ↔ faceImplies constant target = true := by
  rw [faceImplies_iff, faceImplies_iff]
  constructor
  · intro entails profile consistent premise
    have restricted := (faceForall_iff name target profile).mp (entails profile consistent premise)
    obtain ⟨clause, hc, included⟩ := (holds_iff_clause _ _).mp restricted
    exact (holds_iff_clause _ _).mpr ⟨clause, hc, fun l hl => (List.mem_filter.mp (included l hl)).1⟩
  · intro entails profile consistent premise
    apply (faceForall_iff name target profile).mpr
    have smallerConsistent : Consistent (profile.filter (fun l => l.1 != name)) :=
      fun l hl ho => consistent l (List.mem_filter.mp hl).1 (List.mem_filter.mp ho).1
    exact entails _ smallerConsistent ((holds_without_unused_dimension name constant fresh profile).trans premise)

theorem endpoint_boundary_is_proper (name : Nat) :
    faceEqual (.join (.atom (name, false)) (.atom (name, true))) .top = false := by
  cases test : faceEqual (.join (.atom (name, false)) (.atom (name, true))) .top with
  | false => rfl
  | true =>
    have emptyProfile : Consistent [] := by simp [Consistent]
    have impossible := (faceEqual_iff _ _).mp test [] emptyProfile
    cases impossible

theorem neg_neg (formula : Formula) : formula.neg.neg = formula := by
  induction formula <;> simp [Formula.neg, *]

theorem subst_subst (formula : Formula) (first second : Literal → Formula) :
    (formula.subst first).subst second = formula.subst (fun l => (first l).subst second) := by
  induction formula <;> simp [Formula.subst, *]

theorem subst_neg (formula : Formula) (image : Literal → Formula)
    (complements : ∀ l, image (opposite l) = (image l).neg) :
    formula.neg.subst image = (formula.subst image).neg := by
  induction formula <;> simp [Formula.subst, Formula.neg, *]

/-- The normal lattice expression assigned to each signed dimension by a
    dimension substitution. The same signed expression gives the face test. -/
def dimensionImage (image : Nat → Formula) (literal : Literal) : Formula :=
  endpoint (image literal.1) literal.2

theorem dimensionImage_complements (image : Nat → Formula) (literal : Literal) :
    dimensionImage image (opposite literal) = (dimensionImage image literal).neg := by
  rcases literal with ⟨name, value⟩
  cases value <;> simp [dimensionImage, opposite, endpoint, neg_neg]

theorem dimensionImage_comp (first second : Nat → Formula) (literal : Literal) :
    (dimensionImage first literal).subst (dimensionImage second) =
      dimensionImage (fun i => (first i).subst (dimensionImage second)) literal := by
  rcases literal with ⟨name, value⟩
  cases value
  · exact subst_neg _ _ (dimensionImage_complements second)
  · rfl

theorem faceEqual_subst (image : Nat → Formula) {left right : Formula}
    (equal : faceEqual left right = true) :
    faceEqual (left.subst (dimensionImage image)) (right.subst (dimensionImage image)) = true := by
  apply (faceEqual_iff _ _).mpr
  intro profile complete
  let test : Literal → Bool := fun l => (dimensionImage image l).holds profile
  have disjoint (literal : Literal) :
      booleanLattice.{0}.meet ⟨test literal⟩ ⟨test (opposite literal)⟩ = booleanLattice.{0}.bottom := by
    change ULift.up (test literal && test (opposite literal)) = ULift.up false
    apply congrArg ULift.up
    cases here : test literal
    · rfl
    cases there : test (opposite literal)
    · rfl
    rcases literal with ⟨name, value⟩
    cases value
    · exact (endpoints_disjoint profile complete (image name) here there).elim
    · exact (endpoints_disjoint profile complete (image name) there here).elim
  obtain ⟨forward, reverse⟩ : faceImplies left right = true ∧ faceImplies right left = true := by
    simpa only [faceEqual, Bool.and_eq_true] using equal
  have equality := booleanLattice.{0}.antisymm
    (booleanLattice.{0}.faceImplies_sound (fun l => ⟨test l⟩) left right disjoint forward)
    (booleanLattice.{0}.faceImplies_sound (fun l => ⟨test l⟩) right left disjoint reverse)
  have comparison : left.eval test = right.eval test := by
    simpa only [eval_boolean] using congrArg ULift.down equality
  simpa [Formula.holds, eval_subst, test] using comparison

theorem faceImplies_subst (image : Nat → Formula) {source target : Formula}
    (included : faceImplies source target = true) :
    faceImplies (source.subst (dimensionImage image)) (target.subst (dimensionImage image)) = true := by
  have meetEq : faceEqual (.meet source target) source = true := by
    apply (faceEqual_iff _ _).mpr
    intro profile consistent
    change (source.holds profile && target.holds profile) = source.holds profile
    cases holds : source.holds profile with
    | false => simp
    | true => simp [(faceImplies_iff _ _).mp included profile consistent holds]
  have substituted := faceEqual_subst image meetEq
  apply (faceImplies_iff _ _).mpr
  intro profile consistent inSource
  have agreement := (faceEqual_iff _ _).mp substituted profile consistent
  change (((source.subst (dimensionImage image)).holds profile) &&
    ((target.subst (dimensionImage image)).holds profile)) =
      (source.subst (dimensionImage image)).holds profile at agreement
  rw [inSource, Bool.true_and] at agreement
  exact agreement

end CCHMGeometry
