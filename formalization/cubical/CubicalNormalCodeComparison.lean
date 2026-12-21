import CubicalTelescopeDimensions

namespace NatCubical.Glue.Sections.NormalCodeComparison

open BoundSides (CubeSub Dimension Profile)
open NeutralSpines (DimensionCode)

/-- Finite constructor codes. Binary nodes encode compound fields,
including their checked payloads after erasure of proof certificates. -/
inductive Template : Nat → Type
  | atom : Nat → Template d
  | dimension : Dimension d → Template d
  | face : Dimension d → Template d
  | pair : Template d → Template d → Template d
  | bind : Template (d+1) → Template d

/-- Actual finite codes use literal canonical dimension and face fields. -/
inductive View : Nat → Type
  | atom : Nat → View d
  | dimension : DimensionCode d → View d
  | face : List (Profile d) → View d
  | pair : View d → View d → View d
  | bind : View (d+1) → View d

namespace Template

def read : Template d → CubeSub d e → View e
  | .atom label, _ => .atom label
  | .dimension value, sub => .dimension (DimensionCode.ofExpression (value.subst sub))
  | .face guard, sub => .face (FaceCharts.canonical (guard.subst sub))
  | .pair left right, sub => .pair (left.read sub) (right.read sub)
  | .bind body, sub => .bind (body.read sub.lift)

private def compareFaces (first next : Dimension d) : GeneratedGuard d :=
  .meet (.implies first (.face next)) (.implies next (.face first))

def equalityGuard : Template d → Template d → GeneratedGuard d
  | .atom a, .atom b => .face (if a = b then .top else .bottom)
  | .dimension a, .dimension b => .equal a b
  | .face a, .face b => compareFaces a b
  | .pair a b, .pair c e => .meet (a.equalityGuard c) (b.equalityGuard e)
  | .bind a, .bind b => .all (a.equalityGuard b)
  | _, _ => .face .bottom

private theorem equalDim_iff (first next : Dimension d) (sub : CubeSub d e) :
    (.equal first next : GeneratedGuard d).extent.holds sub ↔
      DimensionCode.ofExpression (first.subst sub) = DimensionCode.ofExpression (next.subst sub) := by
  constructor
  · intro equal
    apply Subtype.ext
    apply DimensionDescent.normalize_congruent
    let a : CubeSub 1 e := fun _ => first.subst sub
    let b : CubeSub 1 e := fun _ => next.subst sub
    have same : CubeEquivalent a b := fun _ value => equal value
    intro f after _ valuation
    exact (same.after after) 0 valuation
  · intro same valuation
    exact (DimensionCode.ofExpression_eval _ valuation).symm.trans
      ((congrArg (fun code : DimensionCode e => code.val.erase.eval valuation) same).trans
        (DimensionCode.ofExpression_eval _ valuation))

private theorem compareFaces_iff (first next : Dimension d) (sub : CubeSub d e) :
    (compareFaces first next).extent.holds sub ↔
      FaceCharts.canonical (first.subst sub) = FaceCharts.canonical (next.subst sub) := by
  rw [FaceCharts.canonical_eq_iff]
  constructor
  · intro ⟨forward, backward⟩
    apply Extent.ext_holds
    intro f later
    exact ⟨fun active => (by rw [← Extent.formula_pull]; exact forward later active),
      fun active => (by rw [← Extent.formula_pull]; exact backward later active)⟩
  · intro same
    constructor
    · intro f later active
      change (Extent.formula next).holds (sub.thenDo later)
      rw [← show ((Extent.formula next).pull sub).holds later = _ from rfl, Extent.formula_pull, ← same]
      exact active
    · intro f later active
      change (Extent.formula first).holds (sub.thenDo later)
      rw [← show ((Extent.formula first).pull sub).holds later = _ from rfl, Extent.formula_pull, same]
      exact active

private theorem atomGuard_iff (a b : Nat) (sub : CubeSub d e) :
    (.face (if a = b then .top else .bottom) : GeneratedGuard d).extent.holds sub ↔ a = b := by
  by_cases same : a = b
  · rw [ite_eq_left same]
    exact ⟨fun _ => same, fun _ => rfl⟩
  · rw [ite_eq_right same]
    exact ⟨fun impossible => False.elim (Bool.noConfusion impossible), fun impossible => (same impossible).elim⟩

private theorem bottom_false (sub : CubeSub d e) :
    ¬(.face .bottom : GeneratedGuard d).extent.holds sub :=
  fun impossible => Bool.noConfusion impossible

/-- Whole readback trees agree exactly on the following generated
guard, including their fields at a generic fresh dimension. -/
theorem equalityGuard_iff (first next : Template d) (sub : CubeSub d e) :
    (first.equalityGuard next).extent.holds sub ↔ first.read sub = next.read sub := by
  induction first generalizing e with
  | atom a =>
    cases next <;>
      simp [equalityGuard, read, atomGuard_iff, bottom_false]
  | dimension a =>
    cases next <;>
      simp [equalityGuard, read, equalDim_iff, bottom_false]
  | face a =>
    cases next <;>
      simp [equalityGuard, read, compareFaces_iff, bottom_false]
  | pair left right ihLeft ihRight =>
    cases next with
    | pair otherLeft otherRight =>
      exact (and_congr (ihLeft otherLeft sub) (ihRight otherRight sub)).trans (iff_of_eq (View.pair.injEq _ _ _ _)).symm
    | _ => simp [equalityGuard, read, bottom_false]
  | bind body ih =>
    cases next with
    | bind other =>
      exact (ih other sub.lift).trans (iff_of_eq (View.bind.injEq _ _)).symm
    | _ => simp [equalityGuard, read, bottom_false]

def reindex (sub : CubeSub d e) : Template d → Template e
  | .atom label => .atom label
  | .dimension value => .dimension (value.subst sub)
  | .face guard => .face (guard.subst sub)
  | .pair left right => .pair (left.reindex sub) (right.reindex sub)
  | .bind body => .bind (body.reindex sub.lift)

theorem read_reindex (template : Template d) (sub : CubeSub d e) (next : CubeSub e f) :
    (template.reindex sub).read next = template.read (sub.thenDo next) := by
  induction template generalizing e f with
  | atom label => rfl
  | dimension value => simp only [reindex, read, value.subst_compose]
  | face guard => simp only [reindex, read, guard.subst_compose]
  | pair left right ihLeft ihRight =>
    simp only [reindex, read, ihLeft, ihRight]
  | bind body ih =>
    change View.bind ((body.reindex sub.lift).read next.lift) = View.bind (body.read (sub.thenDo next).lift)
    rw [ih sub.lift next.lift, sub.lift_compose]

end Template

structure Row (d : Nat) where
  guard : GeneratedGuard d
  output : Template d

namespace Row

def read (sub : CubeSub d e) : List (Row d) → Option (View e)
  | [] => none
  | row :: remaining => if row.guard.check sub then some (row.output.read sub) else read sub remaining

theorem read_append (sub : CubeSub d e) (first next : List (Row d)) :
    read sub (first ++ next) = (read sub first).or (read sub next) := by
  induction first with
  | nil => rfl
  | cons row rest ih =>
    cases active : row.guard.check sub <;> simp [read, active, ih]

def qualify (guard : GeneratedGuard d) (transform : Template d → Template d) (rows : List (Row d)) : List (Row d) :=
  rows.map (fun row => ⟨.meet guard row.guard, transform row.output⟩)

theorem read_qualify (sub : CubeSub d e) (guard : GeneratedGuard d)
    (transform : Template d → Template d) (render : View e → View e)
    (same : ∀ template, (transform template).read sub = render (template.read sub))
    (rows : List (Row d)) :
    read sub (qualify guard transform rows) =
      if guard.check sub then (read sub rows).map render else none := by
  induction rows with
  | nil => cases guard.check sub <;> rfl
  | cons head rest ih =>
    change read sub (⟨.meet guard head.guard, transform head.output⟩ :: qualify guard transform rest) =
      if guard.check sub then (read sub (head :: rest)).map render else none
    cases visible : guard.check sub <;> cases active : head.guard.check sub <;>
      simp [read, GeneratedGuard.check, visible, active, same, ih]

def paired (first next : List (Row d)) : List (Row d) :=
  first.flatMap (fun row => qualify row.guard (Template.pair row.output) next)

theorem read_paired (sub : CubeSub d e) (first next : List (Row d))
    (value : View e) (chosen : read sub next = some value) :
    read sub (paired first next) = (read sub first).map (fun left => .pair left value) := by
  induction first with
  | nil => rfl
  | cons head rest ih =>
    unfold paired
    rw [List.flatMap_cons, read_append, read_qualify _ _ _ (View.pair (head.output.read sub))]
    · change ((if head.guard.check sub then (read sub next).map _ else none).or (read sub (paired rest next))) = _
      rw [chosen, ih]
      cases visible : head.guard.check sub <;> simp [read, visible]
    · intro _
      rfl

def bound (rows : List (Row (d+1))) : List (Row d) :=
  rows.map (fun row => ⟨.all row.guard, .bind row.output⟩)

theorem read_bound (sub : CubeSub d e) (rows : List (Row (d+1))) :
    read sub (bound rows) = (read sub.lift rows).map View.bind := by
  induction rows with
  | nil => rfl
  | cons head rest ih =>
    change read sub (⟨.all head.guard, .bind head.output⟩ :: bound rest) =
      (read sub.lift (head :: rest)).map View.bind
    cases active : head.guard.check sub.lift <;>
      simp [read, GeneratedGuard.check, active, Template.read, ih]

end Row

/-- Recipes can branch in any field, including beneath a dimension
binder. Their results are finite normal-code observations. -/
inductive Recipe : Nat → Type
  | fixed : Template d → Recipe d
  | choose : GeneratedGuard d → Recipe d → Recipe d → Recipe d
  | pair : Recipe d → Recipe d → Recipe d
  | bind : Recipe (d+1) → Recipe d

namespace Recipe

def read : Recipe d → CubeSub d e → View e
  | .fixed template, sub => template.read sub
  | .choose guard whenTrue whenFalse, sub =>
    if guard.check sub then whenTrue.read sub else whenFalse.read sub
  | .pair left right, sub => .pair (left.read sub) (right.read sub)
  | .bind body, sub => .bind (body.read sub.lift)

def flatten : Recipe d → List (Row d)
  | .fixed template => [⟨.face .top, template⟩]
  | .choose guard whenTrue whenFalse => Row.qualify guard id whenTrue.flatten ++ whenFalse.flatten
  | .pair left right => Row.paired left.flatten right.flatten
  | .bind body => Row.bound body.flatten

theorem flatten_read (recipe : Recipe d) (sub : CubeSub d e) :
    Row.read sub recipe.flatten = some (recipe.read sub) := by
  induction recipe generalizing e with
  | fixed template => rfl
  | choose guard yes no yesIH noIH =>
    unfold flatten read
    rw [Row.read_append, Row.read_qualify sub guard id id, yesIH sub, noIH sub]
    · cases guard.check sub <;> rfl
    · intro _
      rfl
  | pair left right leftIH rightIH =>
    rw [flatten, Row.read_paired sub left.flatten right.flatten _ (rightIH sub), leftIH sub]
    rfl
  | bind body ih =>
    rw [flatten, Row.read_bound, ih sub.lift]
    rfl

private structure Entry (d : Nat) where
  prior : GeneratedGuard d
  row : Row d

private def annotate (prior : GeneratedGuard d) : List (Row d) → List (Entry d)
  | [] => []
  | head :: rest => ⟨prior, head⟩ :: annotate (.join prior head.guard) rest

private def Entry.Selected (entry : Entry d) (sub : CubeSub d e) : Prop :=
  entry.row.guard.extent.holds sub ∧ ¬entry.prior.extent.holds sub

private theorem prior_preserved {entry : Entry d} {prior : GeneratedGuard d} {rows : List (Row d)}
    {sub : CubeSub d e} (member : entry ∈ annotate prior rows) (active : prior.extent.holds sub) :
    entry.prior.extent.holds sub := by
  induction rows generalizing prior with
  | nil => cases member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact active
    · exact ih later (Or.inl active)

private theorem read_selected {entry : Entry d} {prior : GeneratedGuard d} {rows : List (Row d)}
    {sub : CubeSub d e} (member : entry ∈ annotate prior rows) (chosen : entry.Selected sub) :
    Row.read sub rows = some (entry.row.output.read sub) := by
  induction rows generalizing prior with
  | nil => cases member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · simp [Row.read, (head.guard.check_iff sub).mpr chosen.1]
    · have inactive : head.guard.check sub = false := by
        cases test : head.guard.check sub
        · rfl
        · exact (chosen.2 (prior_preserved later (Or.inr ((head.guard.check_iff sub).mp test)))).elim
      simp [Row.read, inactive, ih (prior := .join prior head.guard) later]

private theorem selected_exists (rows : List (Row d)) (prior : GeneratedGuard d) (sub : CubeSub d e)
    (inactive : ¬prior.extent.holds sub) (value : View e) (found : Row.read sub rows = some value) :
    ∃ entry ∈ annotate prior rows, entry.Selected sub := by
  induction rows generalizing prior with
  | nil => cases found
  | cons head rest ih =>
    cases tested : head.guard.check sub with
    | true => exact ⟨⟨prior, head⟩, List.mem_cons_self, (head.guard.check_iff sub).mp tested, inactive⟩
    | false =>
      have notYet : ¬(.join prior head.guard : GeneratedGuard d).extent.holds sub := by
        rintro (earlier | here)
        · exact inactive earlier
        · have impossible := (head.guard.check_iff sub).mpr here
          rw [tested] at impossible
          exact Bool.noConfusion impossible
      have restRead : Row.read sub rest = some value := by simpa [Row.read, tested] using found
      obtain ⟨entry, member, chosen⟩ := ih (.join prior head.guard) notYet restRead
      exact ⟨entry, List.mem_cons_of_mem _ member, chosen⟩

private def entries (recipe : Recipe d) : List (Entry d) :=
  annotate (.face .bottom) recipe.flatten

private theorem hasSelected (recipe : Recipe d) (sub : CubeSub d e) :
    ∃ entry ∈ recipe.entries, entry.Selected sub :=
  selected_exists recipe.flatten (.face .bottom) sub (fun impossible => Bool.noConfusion impossible) _
    (recipe.flatten_read sub)

private theorem selected_reads {recipe : Recipe d} {entry : Entry d} {sub : CubeSub d e}
    (member : entry ∈ recipe.entries) (chosen : entry.Selected sub) :
    recipe.read sub = entry.row.output.read sub :=
  Option.some.inj ((recipe.flatten_read sub).symm.trans
    (read_selected (prior := .face .bottom) member chosen))

private def antecedent (mask : Dimension d) (first next : Entry d) : GeneratedGuard d :=
  .meet (.face mask) (.meet first.row.guard next.row.guard)

private def consequent (first next : Entry d) : GeneratedGuard d :=
  .join first.prior (.join next.prior (first.row.output.equalityGuard next.row.output))

/-- Decide equality of all finite readings on every signed cube
allowed by the ambient face. Priority is part of the comparison. -/
def checkEquality (mask : Dimension d) (first next : Recipe d) : Bool :=
  first.entries.all fun row => next.entries.all fun other =>
    GeneratedGuard.checkInclusion (antecedent mask row other) (consequent row other)

theorem checkEquality_iff (mask : Dimension d) (first next : Recipe d) :
    checkEquality mask first next = true ↔
      ∀ {e} (sub : CubeSub d e), (Extent.formula mask).holds sub → first.read sub = next.read sub := by
  simp only [checkEquality, List.all_eq_true, GeneratedGuard.checkInclusion_iff]
  constructor
  · intro pairChecks e sub active
    obtain ⟨r, listed, picked⟩ := hasSelected first sub
    obtain ⟨s, listedNext, pickedNext⟩ := hasSelected next sub
    have compared := pairChecks r listed s listedNext sub ⟨active, picked.1, pickedNext.1⟩
    rcases compared with before | beforeNext | agrees
    · exact (picked.2 before).elim
    · exact (pickedNext.2 beforeNext).elim
    · exact (selected_reads listed picked).trans
        (((r.row.output.equalityGuard_iff s.row.output sub).mp agrees).trans
          (selected_reads listedNext pickedNext).symm)
  · intro equal r listed s listedNext e sub required
    obtain ⟨active, atFirst, atNext⟩ := required
    classical
    by_cases before : r.prior.extent.holds sub
    · exact Or.inl before
    by_cases beforeNext : s.prior.extent.holds sub
    · exact Or.inr (Or.inl beforeNext)
    exact Or.inr (Or.inr ((r.row.output.equalityGuard_iff s.row.output sub).mpr
      ((selected_reads listed ⟨atFirst, before⟩).symm.trans
        ((equal sub active).trans (selected_reads listedNext ⟨atNext, beforeNext⟩)))))

def reindex (sub : CubeSub d e) : Recipe d → Recipe e
  | .fixed template => .fixed (template.reindex sub)
  | .choose guard whenTrue whenFalse => .choose (guard.reindex sub) (whenTrue.reindex sub) (whenFalse.reindex sub)
  | .pair left right => .pair (left.reindex sub) (right.reindex sub)
  | .bind body => .bind (body.reindex sub.lift)

theorem read_reindex (recipe : Recipe d) (sub : CubeSub d e) (next : CubeSub e f) :
    (recipe.reindex sub).read next = recipe.read (sub.thenDo next) := by
  induction recipe generalizing e f with
  | fixed template => exact template.read_reindex sub next
  | choose guard yes no ihYes ihNo =>
    simp only [reindex, read, guard.check_reindex, ihYes, ihNo]
  | pair left right ihLeft ihRight =>
    simp only [reindex, read, ihLeft, ihRight]
  | bind body ih =>
    simp only [reindex, read, ih, sub.lift_compose]

theorem checkEquality_reindex {mask : Dimension d} {first next : Recipe d}
    (same : checkEquality mask first next = true) (sub : CubeSub d e) :
    checkEquality (mask.subst sub) (first.reindex sub) (next.reindex sub) = true := by
  apply (checkEquality_iff _ _ _).mpr
  intro f after active
  rw [read_reindex, read_reindex]
  rw [← Extent.formula_pull] at active
  exact (checkEquality_iff mask first next).mp same (sub.thenDo after) active

end Recipe

end NatCubical.Glue.Sections.NormalCodeComparison
