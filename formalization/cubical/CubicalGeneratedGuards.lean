import CubicalPresheafKan

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension Profile signed)
open CCHMGeometry (Consistent Formula consistentB)

inductive GeneratedGuard : Nat → Type
  | face : Dimension d → GeneratedGuard d
  | equal : Dimension d → Dimension d → GeneratedGuard d
  | meet : GeneratedGuard d → GeneratedGuard d → GeneratedGuard d
  | join : GeneratedGuard d → GeneratedGuard d → GeneratedGuard d
  | implies : Dimension d → GeneratedGuard d → GeneratedGuard d
  | all : GeneratedGuard (d+1) → GeneratedGuard d

namespace GeneratedGuard

private def equalityExtent (left right : Dimension d) : Extent d where
  holds sub := ∀ valuation, (left.subst sub).erase.eval valuation =
    (right.subst sub).erase.eval valuation
  stable := by
    intro e f sub same next valuation
    rw [← left.subst_compose, ← right.subst_compose,
      Dimension.erase_subst (left.subst sub) next, Dimension.erase_subst (right.subst sub) next]
    simp only [CCHMGeometry.eval_subst]
    exact same _
  congruent := by
    intro e first next same
    let probe (term : Dimension d) : CubeSub 1 d := fun _ => term
    have compare (term : Dimension d) (valuation : CCHMGeometry.Literal → Bool) :=
      (same.before (probe term)) 0 valuation
    exact ⟨fun equals valuation => (compare left valuation).symm.trans
      ((equals valuation).trans (compare right valuation)),
      fun equals valuation => (compare left valuation).trans
        ((equals valuation).trans (compare right valuation).symm)⟩

private def implicationExtent (antecedent : Dimension d) (body : Extent d) : Extent d where
  holds sub := ∀ {f} (next : CubeSub _ f),
    (Extent.formula (antecedent.subst sub)).holds next → body.holds (sub.thenDo next)
  stable := by
    intro e f sub active next g last forced
    rw [cube_compose]
    apply active (next.thenDo last)
    rw [Extent.formula_holds, Dimension.subst_compose] at forced
    rw [Extent.formula_holds, Dimension.subst_compose, ← cube_compose]
    exact forced
  congruent := by
    intro e first next same
    have active {f : Nat} (last : CubeSub e f) :
        (Extent.formula (antecedent.subst first)).holds last ↔
          (Extent.formula (antecedent.subst next)).holds last := by
      rw [← Extent.formula_pull, ← Extent.formula_pull]
      exact (Extent.formula antecedent).congruent (same.after last)
    exact ⟨fun h _ last forced => (body.congruent (same.after last)).mp
        (h last ((active last).mpr forced)),
      fun h _ last forced => (body.congruent (same.after last)).mpr
        (h last ((active last).mp forced))⟩

/-- A generated guard denotes a De Morgan sieve on its free cube. -/
def extent : GeneratedGuard d → Extent d
  | .face guard => Extent.formula guard
  | .equal left right => equalityExtent left right
  | .meet left right => {
      holds := fun sub => left.extent.holds sub ∧ right.extent.holds sub
      stable := fun active next => ⟨left.extent.stable active.1 next, right.extent.stable active.2 next⟩
      congruent := fun same => and_congr (left.extent.congruent same) (right.extent.congruent same) }
  | .join left right => left.extent.union right.extent
  | .implies antecedent body => implicationExtent antecedent body.extent
  | .all body => {
      holds := fun sub => body.extent.holds sub.lift
      stable := fun {_ _ sub} active next => by
        rw [← sub.lift_compose]
        exact body.extent.stable active next.lift
      congruent := fun same => body.extent.congruent same.lift }

private def clauseColor (clause : Profile d) (name : Fin d) : Fin 3 :=
  if (name, true) ∈ clause then 0 else if (name, false) ∈ clause then 1 else 2

private def colorDimension (color : Fin 3) (name : Fin d) : Dimension d :=
  if color = 0 then .top else if color = 1 then .bottom else .literal name true

/-- Specialize the coordinates prescribed by a clause and leave the other
coordinates generic. The fixed coordinates may remain as unused names. -/
def clampClause (clause : Profile d) : CubeSub d d :=
  fun name => colorDimension (clauseColor clause name) name

theorem clampClause_endpoint {clause : Profile d} (valid : Consistent (signed clause))
    {name : Fin d} {side : Bool} (member : (name, side) ∈ clause) :
    clampClause clause name = if side then Dimension.top else Dimension.bottom := by
  cases side with
  | true => simp [clampClause, clauseColor, colorDimension, member]
  | false =>
    have noPositive : (name, true) ∉ clause := by
      intro positive
      exact valid (name.val, false) (List.mem_map.mpr ⟨(name,false), member, rfl⟩)
        (List.mem_map.mpr ⟨(name,true), positive, rfl⟩)
    simp [clampClause, clauseColor, colorDimension, noPositive, member]

theorem clampClause_generic (clause : Profile d) (name : Fin d)
    (noOne : (name, true) ∉ clause) (noZero : (name, false) ∉ clause) :
    clampClause clause name = .literal name true := by
  simp [clampClause, clauseColor, colorDimension, noOne, noZero]

theorem clampClause_forces (face : Dimension d) (clause : Profile d)
    (member : clause ∈ face.clauses) (valid : Consistent (signed clause)) :
    (Extent.formula face).holds (clampClause clause) := by
  rw [Extent.formula_holds, Dimension.erase_subst, CCHMGeometry.Formula.holds,
    CCHMGeometry.eval_subst, CCHMGeometry.eval_iff_clause, Dimension.erase_clauses]
  refine ⟨signed clause, List.mem_map.mpr ⟨clause, member, rfl⟩, ?_⟩
  intro literal selected
  obtain ⟨⟨name, side⟩, boundMember, rfl⟩ := List.mem_map.mp selected
  change (CCHMGeometry.dimensionImage (clampClause clause).erase (name.val, side)).eval _ = true
  rw [CCHMGeometry.dimensionImage]
  simp only [CubeSub.erase, name.isLt, dite_true, clampClause_endpoint valid boundMember]
  cases side <;> rfl

theorem selectClause (face : Dimension d) (sub : CubeSub d e)
    (active : (Extent.formula face).holds sub) :
    ∃ clause ∈ face.clauses, Consistent (signed clause) ∧
      CubeEquivalent (clampClause clause |>.thenDo sub) sub := by
  have full := (Extent.formula_holds face sub).mp active
  rw [Dimension.erase_subst] at full
  obtain ⟨raw, selected, valid, forced⟩ := CCHMGeometry.select_target_clause sub.erase
    face.erase [] (by simp [Consistent]) full
  rw [Dimension.erase_clauses] at selected
  obtain ⟨clause, member, rfl⟩ := List.mem_map.mp selected
  refine ⟨clause, member, valid, ?_⟩
  intro name valuation
  have evaluate (side : Bool) (present : (name, side) ∈ clause) :
      (sub name).erase.eval valuation = side := by
    have eq := forced (name.val, side) (List.mem_map.mpr ⟨(name, side), present, rfl⟩) valuation
    have unclamped : CCHMGeometry.clamp [] valuation = valuation := funext fun _ => rfl
    simpa [CubeSub.erase, name.isLt, CCHMGeometry.eval_specialize, unclamped] using eq
  change ((clampClause clause name).subst sub).erase.eval valuation = _
  by_cases positive : (name, true) ∈ clause
  · rw [clampClause_endpoint valid positive]
    exact (evaluate true positive).symm
  by_cases negative : (name, false) ∈ clause
  · rw [clampClause_endpoint valid negative]
    exact (evaluate false negative).symm
  simp [clampClause, clauseColor, colorDimension, positive, negative, Dimension.subst, Dimension.signed]

theorem clampClause_absorbs {outer inner : Profile d} (cover : BoundSides.Covers outer inner)
    (valid : Consistent (signed outer)) :
    (clampClause inner).thenDo (clampClause outer) = clampClause outer := by
  funext name
  change (clampClause inner name).subst (clampClause outer) = _
  by_cases positive : (name, true) ∈ inner
  · have assigned := clampClause_endpoint valid (cover _ positive)
    rw [assigned]
    simp [clampClause, clauseColor, colorDimension, positive, Dimension.subst]
  by_cases negative : (name, false) ∈ inner
  · have assigned := clampClause_endpoint valid (cover _ negative)
    rw [assigned]
    simp [clampClause, clauseColor, colorDimension, positive, negative, Dimension.subst]
  simp [clampClause, clauseColor, colorDimension, positive, negative,
    Dimension.subst, Dimension.signed]

theorem implication_iff_clauses (antecedent : Dimension d) (body : Extent d)
    (sub : CubeSub d e) :
    (implicationExtent antecedent body).holds sub ↔
      ∀ clause ∈ (antecedent.subst sub).clauses, Consistent (signed clause) →
        body.holds (sub.thenDo (clampClause clause)) := by
  constructor
  · intro active clause member valid
    exact active (clampClause clause) (clampClause_forces _ clause member valid)
  · intro known f next active
    obtain ⟨clause, member, valid, factors⟩ := selectClause (antecedent.subst sub) next active
    have result := body.stable (known clause member valid) next
    rw [cube_compose] at result
    exact (body.congruent (factors.before sub)).mp result

/-- Finite membership evaluation, including all future substitutions at an implication. -/
def check : GeneratedGuard d → CubeSub d e → Bool
  | .face guard, sub => (guard.subst sub).erase.holds []
  | .equal left right, sub => CCHMGeometry.dimEqual (left.subst sub).erase (right.subst sub).erase
  | .meet left right, sub => left.check sub && right.check sub
  | .join left right, sub => left.check sub || right.check sub
  | .implies antecedent body, sub => (antecedent.subst sub).clauses.all fun clause =>
      !(consistentB (signed clause)) || body.check (sub.thenDo (clampClause clause))
  | .all body, sub => body.check sub.lift

theorem check_iff (guard : GeneratedGuard d) (sub : CubeSub d e) :
    guard.check sub = true ↔ guard.extent.holds sub := by
  induction guard generalizing e with
  | face guard => rfl
  | equal left right => exact CCHMGeometry.dimEqual_iff _ _
  | meet left right ihLeft ihRight =>
    exact (iff_of_eq (Bool.and_eq_true _ _)).trans (and_congr (ihLeft sub) (ihRight sub))
  | join left right ihLeft ihRight =>
    exact (iff_of_eq (Bool.or_eq_true _ _)).trans (or_congr (ihLeft sub) (ihRight sub))
  | all body ih => exact ih sub.lift
  | implies antecedent body ih =>
    rw [extent, implication_iff_clauses]
    simp only [check, List.all_eq_true, Bool.or_eq_true, ih]
    constructor
    · intro evaluated clause member valid
      rcases evaluated clause member with inconsistent | holds
      · rw [(CCHMGeometry.consistentB_iff _).mpr valid] at inconsistent
        contradiction
      · exact holds
    · intro holds clause member
      cases valid : consistentB (signed clause) with
      | false => exact Or.inl rfl
      | true => exact Or.inr (holds clause member ((CCHMGeometry.consistentB_iff _).mp valid))

def reindex (guard : GeneratedGuard d) (sub : CubeSub d e) : GeneratedGuard e :=
  match guard with
  | .face formula => .face (formula.subst sub)
  | .equal left right => .equal (left.subst sub) (right.subst sub)
  | .meet left right => .meet (left.reindex sub) (right.reindex sub)
  | .join left right => .join (left.reindex sub) (right.reindex sub)
  | .implies antecedent body => .implies (antecedent.subst sub) (body.reindex sub)
  | .all body => .all (body.reindex sub.lift)

theorem extent_reindex (guard : GeneratedGuard d) (first : CubeSub d e) :
    (guard.reindex first).extent = guard.extent.pull first := by
  apply Extent.ext_holds
  intro f next
  induction guard generalizing e f with
  | face formula =>
    change (Extent.formula (formula.subst first)).holds next ↔
      (Extent.formula formula).holds (first.thenDo next)
    rw [Extent.formula_holds, Extent.formula_holds, formula.subst_compose]
  | equal left right =>
    change (∀ valuation, ((left.subst first).subst next).erase.eval valuation =
      ((right.subst first).subst next).erase.eval valuation) ↔ _
    rw [left.subst_compose, right.subst_compose]
    rfl
  | meet left right ihLeft ihRight => exact and_congr (ihLeft first next) (ihRight first next)
  | join left right ihLeft ihRight => exact or_congr (ihLeft first next) (ihRight first next)
  | all body ih =>
    change (body.reindex first.lift).extent.holds next.lift ↔ body.extent.holds (first.thenDo next).lift
    rw [← first.lift_compose]
    exact ih first.lift next.lift
  | implies antecedent body ih =>
    change (∀ {g} (last : CubeSub f g),
      (Extent.formula ((antecedent.subst first).subst next)).holds last →
      (body.reindex first).extent.holds (next.thenDo last)) ↔
      (∀ {g} (last : CubeSub f g),
        (Extent.formula (antecedent.subst (first.thenDo next))).holds last →
        body.extent.holds ((first.thenDo next).thenDo last))
    rw [antecedent.subst_compose]
    constructor
    · intro known g last active
      rw [cube_compose]
      exact (ih first (next.thenDo last)).mp (known last active)
    · intro known g last active
      apply (ih first (next.thenDo last)).mpr
      change body.extent.holds (first.thenDo (next.thenDo last))
      rw [← cube_compose]
      exact known last active

theorem check_reindex (guard : GeneratedGuard d) (first : CubeSub d e) (next : CubeSub e f) :
    (guard.reindex first).check next = guard.check (first.thenDo next) := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, check_iff, extent_reindex]

theorem check_stable (guard : GeneratedGuard d) {sub : CubeSub d e}
    (active : guard.check sub = true) (next : CubeSub e f) :
    guard.check (sub.thenDo next) = true :=
  (guard.check_iff _).mpr (guard.extent.stable ((guard.check_iff sub).mp active) next)

private def renameCube (rename : Fin e → Fin f) : CubeSub e f :=
  fun name => .literal (rename name) true

private theorem renameCube_lift (rename : Fin e → Fin f) :
    (renameCube rename).lift = renameCube (Fin.cases 0 (fun name => (rename name).succ)) := by
  funext name
  exact Fin.cases rfl (fun _ => rfl) name

private theorem rename_evaluate (term : Dimension e) (rename : Fin e → Fin f)
    (old new : CCHMGeometry.Literal → Bool)
    (agrees : ∀ name : Fin e, ∀ side, new ((rename name).val, side) = old (name.val, side)) :
    (term.subst (renameCube rename)).erase.eval new = term.erase.eval old := by
  induction term with
  | bottom => rfl
  | top => rfl
  | literal name side =>
    cases side <;> exact agrees name _
  | meet left right ihLeft ihRight =>
    simp only [Dimension.subst, Dimension.erase, Formula.eval, ihLeft, ihRight]
  | join left right ihLeft ihRight =>
    simp only [Dimension.subst, Dimension.erase, Formula.eval, ihLeft, ihRight]

private noncomputable def extendColors (rename : Fin e → Fin f) (colors : Fin e → α)
    (fallback : α) (name : Fin f) : α := by
  classical
  exact if present : ∃ old, rename old = name then colors present.choose else fallback

private theorem extendColors_at (rename : Fin e → Fin f) (colors : Fin e → α)
    (fallback : α) (separates : ∀ i j, rename i = rename j → colors i = colors j)
    (name : Fin e) : extendColors rename colors fallback (rename name) = colors name := by
  classical
  unfold extendColors
  rw [dite_eq_left ⟨name, rfl⟩]
  exact separates _ _ (Exists.choose_spec (p := fun old => rename old = rename name) _)

private def packColor (first : Fin m) (next : Fin n) : Fin (m * n) :=
  ⟨first.val + m * next.val, by
    have bound := Nat.mul_le_mul_left m (Nat.succ_le_of_lt next.isLt)
    rw [Nat.mul_succ] at bound
    have firstBound := first.isLt
    omega⟩

private theorem packColor_equal {first otherFirst : Fin m} {next otherNext : Fin n}
    (same : packColor first next = packColor otherFirst otherNext) :
    first = otherFirst ∧ next = otherNext := by
  have values := congrArg Fin.val same
  change first.val + m * next.val = otherFirst.val + m * otherNext.val at values
  have remainders := congrArg (· % m) values
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt first.isLt,
    Nat.mod_eq_of_lt otherFirst.isLt] at remainders
  have firstEqual : first = otherFirst := Fin.ext remainders
  subst otherFirst
  have productEqual := Nat.add_left_cancel values
  exact ⟨rfl, Fin.ext (Nat.eq_of_mul_eq_mul_left first.pos productEqual)⟩

private def boolColor (value : Bool) : Fin 2 := if value then 1 else 0

private theorem boolColor_injective {first next : Bool} (same : boolColor first = boolColor next) :
    first = next := by
  cases first <;> cases next <;> first | rfl | contradiction

/-- Number of possible coordinate patterns for a falsity certificate. A face
uses no observations, an equation uses two independent bits, and an implication
records an optional endpoint assignment. Quantification retains its own name. -/
def distinctionBound : GeneratedGuard d → Nat
  | .face _ => 1
  | .equal _ _ => 4
  | .meet left right | .join left right => left.distinctionBound * right.distinctionBound
  | .implies _ body => 3 * body.distinctionBound
  | .all body => body.distinctionBound

def observationCounts : GeneratedGuard d → Nat × Nat
  | .face _ => (0, 0)
  | .equal _ _ => (0, 1)
  | .meet left right | .join left right =>
    (left.observationCounts.1 + right.observationCounts.1,
      left.observationCounts.2 + right.observationCounts.2)
  | .implies _ body => (body.observationCounts.1 + 1, body.observationCounts.2)
  | .all body => body.observationCounts

theorem distinctionBound_exact (guard : GeneratedGuard d) :
    guard.distinctionBound = 3 ^ guard.observationCounts.1 * 4 ^ guard.observationCounts.2 := by
  induction guard with
  | face _ => rfl
  | equal _ _ => rfl
  | meet left right ihLeft ihRight | join left right ihLeft ihRight =>
    simp only [distinctionBound, observationCounts, ihLeft, ihRight, Nat.pow_add]
    ac_rfl
  | implies _ body ih =>
    simp only [distinctionBound, observationCounts, ih, Nat.pow_succ]
    ac_rfl
  | all body ih => exact ih

private theorem distinctionBound_pos (guard : GeneratedGuard d) : 0 < guard.distinctionBound := by
  induction guard <;> simp [distinctionBound, *]

private def defaultColor (guard : GeneratedGuard d) : Fin guard.distinctionBound :=
  ⟨0, distinctionBound_pos guard⟩

/-- A false guard remains false under every diagonal identifying only
coordinates with matching certificate colors. -/
theorem falsity_colors (guard : GeneratedGuard d) (sub : CubeSub d e)
    (fails : ¬guard.extent.holds sub) :
    ∃ colors : Fin e → Fin guard.distinctionBound,
      ∀ {f} (rename : Fin e → Fin f),
        (∀ i j, rename i = rename j → colors i = colors j) →
        ¬guard.extent.holds (sub.thenDo (renameCube rename)) := by
  classical
  induction guard generalizing e with
  | face formula =>
    refine ⟨fun _ => defaultColor (.face formula), fun rename _ active => fails ?_⟩
    rw [extent, Extent.formula_holds] at active ⊢
    rw [← formula.subst_compose] at active
    change ((formula.subst sub).subst (renameCube rename)).erase.eval (fun _ => false) = true at active
    rw [rename_evaluate (formula.subst sub) rename (fun _ => false) (fun _ => false)
      (fun _ _ => rfl)] at active
    exact active
  | equal left right =>
    change ¬ (∀ valuation, (left.subst sub).erase.eval valuation =
      (right.subst sub).erase.eval valuation) at fails
    obtain ⟨old, differs⟩ := Classical.not_forall.mp fails
    let bits (name : Fin e) := (old (name.val, false), old (name.val, true))
    let colors (name : Fin e) := packColor (boolColor (bits name).1) (boolColor (bits name).2)
    refine ⟨colors, ?_⟩
    intro f rename separates active
    have bitsSeparate (i j : Fin e) (same : rename i = rename j) : bits i = bits j :=
      let pair := packColor_equal (separates i j same)
      Prod.ext (boolColor_injective pair.1) (boolColor_injective pair.2)
    let new : CCHMGeometry.Literal → Bool := fun (name, side) =>
      if bound : name < f then
        let pair := extendColors rename bits (false, false) ⟨name, bound⟩
        if side then pair.2 else pair.1
      else false
    have agrees (name : Fin e) (side : Bool) :
        new ((rename name).val, side) = old (name.val, side) := by
      simp only [new, (rename name).isLt, dite_true, Fin.eta,
        extendColors_at rename bits (false, false) bitsSeparate]
      cases side <;> rfl
    change (∀ valuation, (left.subst (sub.thenDo (renameCube rename))).erase.eval valuation =
      (right.subst (sub.thenDo (renameCube rename))).erase.eval valuation) at active
    have same := active new
    rw [← left.subst_compose, ← right.subst_compose,
      rename_evaluate _ rename old new agrees, rename_evaluate _ rename old new agrees] at same
    exact differs same
  | meet left right ihLeft ihRight =>
    change ¬ (left.extent.holds sub ∧ right.extent.holds sub) at fails
    rcases Classical.not_and_iff_not_or_not.mp fails with bad | bad
    · obtain ⟨colors, forbid⟩ := ihLeft sub bad
      refine ⟨fun i => packColor (colors i) (defaultColor right), ?_⟩
      intro f rename separates active
      exact forbid rename (fun i j same => (packColor_equal (separates i j same)).1) active.1
    · obtain ⟨colors, forbid⟩ := ihRight sub bad
      refine ⟨fun i => packColor (defaultColor left) (colors i), ?_⟩
      intro f rename separates active
      exact forbid rename (fun i j same => (packColor_equal (separates i j same)).2) active.2
  | join left right ihLeft ihRight =>
    change ¬ (left.extent.holds sub ∨ right.extent.holds sub) at fails
    obtain ⟨leftColors, forbidLeft⟩ := ihLeft sub (fun active => fails (Or.inl active))
    obtain ⟨rightColors, forbidRight⟩ := ihRight sub (fun active => fails (Or.inr active))
    refine ⟨fun i => packColor (leftColors i) (rightColors i), ?_⟩
    intro f rename separates active
    rcases active with active | active
    · exact forbidLeft rename (fun i j same => (packColor_equal (separates i j same)).1) active
    · exact forbidRight rename (fun i j same => (packColor_equal (separates i j same)).2) active
  | all body ih =>
    obtain ⟨colors, forbid⟩ := ih sub.lift fails
    refine ⟨fun i => colors i.succ, ?_⟩
    intro f rename separates active
    let lifted : Fin (e+1) → Fin (f+1) := Fin.cases 0 (fun i => (rename i).succ)
    have separatesLifted (i j : Fin (e+1)) : lifted i = lifted j → colors i = colors j := by
      refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
      · exact Fin.cases (fun _ => rfl) (fun j impossible => (Fin.succ_ne_zero _ impossible.symm).elim) j
      · exact Fin.cases (fun impossible => (Fin.succ_ne_zero _ impossible).elim)
          (fun j same => separates i j (Fin.succ_inj.mp same)) j
    apply forbid lifted separatesLifted
    change body.extent.holds (sub.thenDo (renameCube rename)).lift at active
    rw [← sub.lift_compose, renameCube_lift] at active
    exact active
  | implies antecedent body ih =>
    rw [extent, implication_iff_clauses] at fails
    obtain ⟨clause, failure⟩ := Classical.not_forall.mp fails
    have member : clause ∈ (antecedent.subst sub).clauses :=
      Classical.byContradiction (fun absent => failure (fun found => (absent found).elim))
    have valid : Consistent (signed clause) :=
      Classical.byContradiction (fun inconsistent => failure (fun _ consistent => (inconsistent consistent).elim))
    have bad : ¬ body.extent.holds (sub.thenDo (clampClause clause)) :=
      fun active => failure (fun _ _ => active)
    obtain ⟨innerColors, forbid⟩ := ih _ bad
    refine ⟨fun i => packColor (clauseColor clause i) (innerColors i), ?_⟩
    intro f rename separates active
    let transferred : CubeSub f f := fun i =>
      colorDimension (extendColors rename (clauseColor clause) 2 i) i
    have square : (renameCube rename).thenDo transferred =
        (clampClause clause).thenDo (renameCube rename) := by
      funext name
      change transferred (rename name) = (colorDimension (clauseColor clause name) name).subst (renameCube rename)
      unfold transferred
      rw [extendColors_at rename (clauseColor clause) 2
        (fun i j same => (packColor_equal (separates i j same)).1)]
      unfold colorDimension
      split
      · rfl
      · split <;> rfl
    have full := (Extent.formula (antecedent.subst sub)).stable
      (clampClause_forces _ clause member valid) (renameCube rename)
    have transferredFull :
        (Extent.formula (antecedent.subst (sub.thenDo (renameCube rename)))).holds transferred := by
      rw [Extent.formula_holds, ← antecedent.subst_compose, Dimension.subst_compose _ _ _, square]
      exact (Extent.formula_holds _ _).mp full
    have yields := active transferred transferredFull
    rw [cube_compose, square, ← cube_compose] at yields
    exact forbid rename (fun i j same => (packColor_equal (separates i j same)).2) yields

theorem bounded_distinction (positive negative : GeneratedGuard d) (sub : CubeSub d e)
    (holds : positive.extent.holds sub) (fails : ¬negative.extent.holds sub) :
    ∃ small : CubeSub d negative.distinctionBound,
      positive.extent.holds small ∧ ¬negative.extent.holds small := by
  obtain ⟨colors, refutes⟩ := negative.falsity_colors sub fails
  exact ⟨sub.thenDo (renameCube colors), positive.extent.stable holds _, refutes colors (fun _ _ h => h)⟩

theorem check_congruent (guard : GeneratedGuard d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) : guard.check first = guard.check next := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, check_iff]
  exact guard.extent.congruent same

theorem inclusion_iff_bounded (positive negative : GeneratedGuard d) :
    (∀ {e} (sub : CubeSub d e), positive.extent.holds sub → negative.extent.holds sub) ↔
    (∀ sub : CubeSub d negative.distinctionBound, positive.extent.holds sub → negative.extent.holds sub) := by
  classical
  constructor
  · intro inclusion sub
    exact inclusion sub
  · intro bounded e sub active
    apply Classical.byContradiction
    intro fails
    obtain ⟨small, holds, no⟩ := bounded_distinction positive negative sub active fails
    exact no (bounded small holds)

end GeneratedGuard
end NatCubical.Glue.Sections
