import CubicalSignatureGuardDiagramCompactness

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed.DiagramLimits.Compactness

universe m

namespace Enumeration

section Order

variable {A : Type m}

private noncomputable def chooseOutside (visited : A → Prop) : Option A := by
  classical
  exact if remaining : ∃ element, ¬ visited element then some (Classical.choose remaining) else none

private theorem outside_exists {visited : A → Prop} (left : ∃ element, ¬ visited element) :
    ∃ next, chooseOutside visited = some next ∧ ¬ visited next := by
  unfold chooseOutside
  rw [dite_eq_left left]
  exact ⟨Classical.choose left,rfl,Classical.choose_spec left⟩

/-- Each point is the fixed choice outside the set of its strict
    predecessors. This makes the choice of the next point canonical
    relative to the one chosen function `chooseOutside`. -/
private structure GoodOrder (A : Type m) where
  carrier : A → Prop
  earlier : A → A → Prop
  inside : ∀ {first next}, earlier first next → carrier first ∧ carrier next
  trans : ∀ {first middle last}, earlier first middle → earlier middle last → earlier first last
  compare : ∀ {first next}, carrier first → carrier next →
    first = next ∨ earlier first next ∨ earlier next first
  founded : WellFounded earlier
  chooses : ∀ point, carrier point → chooseOutside (fun x => earlier x point) = some point

private theorem has_minimum {earlier : A → A → Prop} (founded : WellFounded earlier) (property : A → Prop)
    (inhabited : ∃ point, property point) :
    ∃ point, property point ∧ ∀ previous, earlier previous point → ¬ property previous := by
  classical
  obtain ⟨start,valid⟩ := inhabited
  have search (point : A) : property point →
      ∃ chosen, property chosen ∧ ∀ previous, earlier previous chosen → ¬ property previous := by
    induction point using founded.induction with
    | h point ih =>
      intro validPoint
      by_cases finds : ∃ previous, earlier previous point ∧ property previous
      · obtain ⟨previous,less,validPrevious⟩ := finds
        exact ih previous less validPrevious
      · exact ⟨point,validPoint,fun previous less validPrevious => finds ⟨previous,less,validPrevious⟩⟩
  exact search start valid

private def SameAt (first next : GoodOrder A) (point : A) : Prop :=
  first.carrier point ∧ next.carrier point ∧ ∀ previous, first.earlier previous point ↔ next.earlier previous point

private theorem SameAt.symm {first next : GoodOrder A} {point : A}
    (same : SameAt first next point) : SameAt next first point :=
  ⟨same.2.1,same.1,fun previous => (same.2.2 previous).symm⟩

private def IsPrefix (first next : GoodOrder A) : Prop :=
  ∀ point, first.carrier point → SameAt first next point

private theorem first_disagreement (first next : GoodOrder A) (notPrefix : ¬ IsPrefix first next) :
    ∃ point, first.carrier point ∧ ¬ SameAt first next point ∧
      ∀ previous, first.earlier previous point → SameAt first next previous := by
  have disagreement : ∃ point, first.carrier point ∧ ¬ SameAt first next point := by
    apply Classical.byContradiction
    intro none
    apply notPrefix
    intro point valid
    exact Classical.byContradiction (fun differs => none ⟨point,valid,differs⟩)
  obtain ⟨point,⟨valid,differs⟩,minimal⟩ :=
    has_minimum first.founded (fun point => first.carrier point ∧ ¬ SameAt first next point) disagreement
  exact ⟨point,valid,differs,fun previous earlier =>
    Classical.byContradiction (fun bad => minimal previous earlier ⟨(first.inside earlier).1,bad⟩)⟩

private theorem predecessors_subset {first next : GoodOrder A} {left right : A}
    (atRight : next.carrier right) (rightDiffers : ¬ SameAt next first right)
    (beforeLeft : ∀ point, first.earlier point left → SameAt first next point) :
    ∀ point, first.earlier point left → next.earlier point right := by
  intro point earlier
  have agrees := beforeLeft point earlier
  rcases next.compare agrees.2.1 atRight with same | direct | reverse
  · subst point
    exact (rightDiffers agrees.symm).elim
  · exact direct
  · have alsoEarlier := first.trans ((agrees.2.2 right).mpr reverse) earlier
    exact (rightDiffers (beforeLeft right alsoEarlier).symm).elim

private theorem prefix_comparable (first next : GoodOrder A) :
    IsPrefix first next ∨ IsPrefix next first := by
  classical
  by_cases forward : IsPrefix first next
  · exact .inl forward
  by_cases backward : IsPrefix next first
  · exact .inr backward
  obtain ⟨left,atLeft,leftDiffers,beforeLeft⟩ := first_disagreement first next forward
  obtain ⟨right,atRight,rightDiffers,beforeRight⟩ := first_disagreement next first backward
  have leftToRight := predecessors_subset atRight rightDiffers beforeLeft
  have rightToLeft := predecessors_subset atLeft leftDiffers beforeRight
  have predecessorEq : (fun point => first.earlier point left) = (fun point => next.earlier point right) :=
    funext fun point => propext ⟨leftToRight point,rightToLeft point⟩
  have equalOptions := (first.chooses left atLeft).symm.trans
    ((congrArg chooseOutside predecessorEq).trans (next.chooses right atRight))
  have same := Option.some.inj equalOptions
  subst right
  exact (leftDiffers ⟨atLeft,atRight,fun point => ⟨leftToRight point,rightToLeft point⟩⟩).elim

private def InUnion (point : A) : Prop :=
  ∃ segment : GoodOrder A, segment.carrier point

private def UnionEarlier (first next : A) : Prop :=
  ∃ segment : GoodOrder A, segment.earlier first next

private theorem union_inside {first next : A} (edge : UnionEarlier first next) :
    InUnion first ∧ InUnion next := by
  obtain ⟨segment,before⟩ := edge
  exact ⟨⟨segment,(segment.inside before).1⟩,⟨segment,(segment.inside before).2⟩⟩

/-- At a point already in a good order, taking the union cannot
    add a new predecessor or alter any existing predecessor. -/
private theorem union_predecessors (segment : GoodOrder A) {next : A}
    (present : segment.carrier next) (first : A) :
    UnionEarlier first next ↔ segment.earlier first next := by
  constructor
  · rintro ⟨other,before⟩
    rcases prefix_comparable other segment with within | outside
    · exact ((within next (other.inside before).2).2.2 first).mp before
    · exact ((outside next present).2.2 first).mpr before
  · exact fun earlier => ⟨segment,earlier⟩

private theorem union_trans {first middle last : A}
    (earlier : UnionEarlier first middle) (later : UnionEarlier middle last) : UnionEarlier first last := by
  obtain ⟨segment,beforeLast⟩ := later
  have beforeMiddle := (union_predecessors segment (segment.inside beforeLast).1 first).mp earlier
  exact ⟨segment,segment.trans beforeMiddle beforeLast⟩

private theorem union_compare {first next : A} (hasFirst : InUnion first) (hasNext : InUnion next) :
    first = next ∨ UnionEarlier first next ∨ UnionEarlier next first := by
  have compare_in (segment : GoodOrder A) (left : segment.carrier first) (right : segment.carrier next) :
      first = next ∨ UnionEarlier first next ∨ UnionEarlier next first := by
    rcases segment.compare left right with same | earlier | later
    · exact .inl same
    · exact .inr (.inl ⟨segment,earlier⟩)
    · exact .inr (.inr ⟨segment,later⟩)
  obtain ⟨segment,left⟩ := hasFirst
  obtain ⟨other,right⟩ := hasNext
  rcases prefix_comparable segment other with within | outside
  · exact compare_in other (within first left).2.1 right
  · exact compare_in segment left (outside next right).2.1

private theorem union_founded : WellFounded (UnionEarlier (A := A)) := by
  classical
  constructor
  intro point
  by_cases present : InUnion point
  · obtain ⟨segment,valid⟩ := present
    have accessible (point : A) (acc : Acc segment.earlier point) :
        segment.carrier point → Acc UnionEarlier point := by
      induction acc with
      | intro point _ ih =>
        intro inPrefix
        refine Acc.intro point ?_
        intro previous before
        have actual := (union_predecessors segment inPrefix previous).mp before
        exact ih previous actual (segment.inside actual).1
    exact accessible point (segment.founded.apply point) valid
  · exact Acc.intro point (fun previous edge => (present (union_inside edge).2).elim)

private def unionOrder (A : Type m) : GoodOrder A where
  carrier := InUnion
  earlier := UnionEarlier
  inside := union_inside
  trans := union_trans
  compare := union_compare
  founded := union_founded
  chooses point present := by
    obtain ⟨segment,inPrefix⟩ := present
    have same : (fun x => UnionEarlier x point) = (fun x => segment.earlier x point) :=
      funext fun x => propext (union_predecessors segment inPrefix x)
    exact (congrArg chooseOutside same).trans (segment.chooses point inPrefix)

private def AddEarlier (prior : GoodOrder A) (fresh : A) (first next : A) : Prop :=
  prior.earlier first next ∨ (prior.carrier first ∧ next = fresh)

private theorem add_founded (prior : GoodOrder A) (fresh : A) (missing : ¬ prior.carrier fresh) :
    WellFounded (AddEarlier prior fresh) := by
  classical
  have old_accessible (point : A) (accessible : Acc prior.earlier point) :
      point ≠ fresh → Acc (AddEarlier prior fresh) point := by
    induction accessible with
    | intro point _ ih =>
      intro different
      refine Acc.intro point ?_
      intro previous edge
      rcases edge with old | ⟨_,equal⟩
      · exact ih previous old (fun same => missing (same ▸ (prior.inside old).1))
      · exact (different equal).elim
  constructor
  intro point
  by_cases same : point = fresh
  · subst point
    refine Acc.intro fresh ?_
    intro previous edge
    rcases edge with old | ⟨present,_⟩
    · exact (missing (prior.inside old).2).elim
    · exact old_accessible previous (prior.founded.apply previous) (fun equal => missing (equal ▸ present))
  · exact old_accessible point (prior.founded.apply point) same

private def append (prior : GoodOrder A) (fresh : A) (missing : ¬ prior.carrier fresh)
    (picked : chooseOutside prior.carrier = some fresh) : GoodOrder A where
  carrier point := prior.carrier point ∨ point = fresh
  earlier := AddEarlier prior fresh
  inside := by
    intro first next arrow
    rcases arrow with old | ⟨present,same⟩
    · exact ⟨.inl (prior.inside old).1,.inl (prior.inside old).2⟩
    · exact ⟨.inl present,.inr same⟩
  trans := by
    intro first middle last before after
    rcases before with old | ⟨present,middleNew⟩
    · rcases after with later | ⟨_,lastNew⟩
      · exact .inl (prior.trans old later)
      · exact .inr ⟨(prior.inside old).1,lastNew⟩
    · rcases after with later | ⟨middleOld,_⟩
      · exact (missing (middleNew ▸ (prior.inside later).1)).elim
      · exact (missing (middleNew ▸ middleOld)).elim
  compare := by
    intro first next left right
    rcases left with oldLeft | newLeft
    · rcases right with oldRight | newRight
      · rcases prior.compare oldLeft oldRight with same | before | after
        · exact .inl same
        · exact .inr (.inl (.inl before))
        · exact .inr (.inr (.inl after))
      · exact .inr (.inl (.inr ⟨oldLeft,newRight⟩))
    · rcases right with oldRight | newRight
      · exact .inr (.inr (.inr ⟨oldRight,newLeft⟩))
      · exact .inl (newLeft.trans newRight.symm)
  founded := add_founded prior fresh missing
  chooses point present := by
    rcases present with old | new
    · have same : (fun x => AddEarlier prior fresh x point) = (fun x => prior.earlier x point) := by
        funext previous
        apply propext
        constructor
        · rintro (during | ⟨_,equal⟩)
          · exact during
          · exact (missing (equal ▸ old)).elim
        · exact Or.inl
      exact (congrArg chooseOutside same).trans (prior.chooses point old)
    · subst point
      have same : (fun x => AddEarlier prior fresh x fresh) = prior.carrier := by
        funext previous
        apply propext
        constructor
        · rintro (edge | ⟨already,_⟩)
          · exact (missing (prior.inside edge).2).elim
          · exact already
        · exact fun already => .inr ⟨already,rfl⟩
      exact (congrArg chooseOutside same).trans picked

private theorem union_covers (point : A) : InUnion point := by
  apply Classical.byContradiction
  intro omitted
  let prior := unionOrder A
  obtain ⟨fresh,picked,missing⟩ := outside_exists (visited := prior.carrier) ⟨point,omitted⟩
  exact missing ⟨append prior fresh missing picked,.inr rfl⟩

/-- Classical well-ordering for any small index type. The relation
    is the union of the comparable chosen initial segments. -/
def classicalOrder (A : Type m) : Enumeration A where
  earlier := UnionEarlier
  founded := union_founded
  trans := union_trans
  compare first next := union_compare (union_covers first) (union_covers next)

end Order

end Enumeration

/-- Arbitrary small, finite-domain compactness, without giving a
    coordinate order as input. -/
theorem compact_small {I : Type m} (Value : I → Type m)
    (collection : Constraint Value → Prop) (available : FiniteSatisfiable Value collection)
    (catalogue : ∀ i, List (Value i)) (complete : ∀ i value, value ∈ catalogue i) :
    ∃ values : ∀ i, Value i, ∀ test, collection test → test.holds values :=
  compact (Enumeration.classicalOrder I) Value collection available catalogue complete

section AllDiagrams

variable {X : Presheaf.{m}} {I : Type m} (diagram : DiagramLimits.Diagram X I)

theorem coherent_iff_finite_edges_small (point : X.At 0)
    (catalogue : ∀ i, List (Fibre diagram point i))
    (complete : ∀ i value, value ∈ catalogue i) :
    Nonempty {values : diagram.Tuple 0 // values.parameter = point} ↔ FiniteEdgeLifts diagram point :=
  coherent_iff_finite_edges diagram (Enumeration.classicalOrder I) point catalogue complete

theorem coherent_iff_finite_subdiagrams_small (point : X.At 0)
    (catalogue : ∀ i, List (Fibre diagram point i))
    (complete : ∀ i value, value ∈ catalogue i) :
    Nonempty {values : diagram.Tuple 0 // values.parameter = point} ↔ FiniteSubdiagramLifts diagram point :=
  coherent_iff_finite_subdiagrams diagram (Enumeration.classicalOrder I) point catalogue complete

/-- Actual original CCHM fillers for the limit exist exactly when
    the finite sets of signed arrow equations can be solved at
    each zero parameter in the stated finite coordinate fibres. -/
theorem fillers_iff_finite_edges_small
    (presentations : ∀ i, VertexPresentation (diagram.projection i))
    (catalogues : ∀ point : X.At 0, ∀ i, List (Fibre diagram point i))
    (complete : ∀ point i value, value ∈ catalogues point i) :
    Nonempty (CubeLifting.HasFillers diagram.limitProjection Cofibrations.original) ↔
      ∀ point : X.At 0, FiniteEdgeLifts diagram point :=
  fillers_iff_finite_edges diagram (Enumeration.classicalOrder I) presentations catalogues complete

theorem fillers_iff_finite_subdiagrams_small
    (presentations : ∀ i, VertexPresentation (diagram.projection i))
    (catalogues : ∀ point : X.At 0, ∀ i, List (Fibre diagram point i))
    (complete : ∀ point i value, value ∈ catalogues point i) :
    Nonempty (CubeLifting.HasFillers diagram.limitProjection Cofibrations.original) ↔
      ∀ point : X.At 0, FiniteSubdiagramLifts diagram point :=
  fillers_iff_finite_subdiagrams diagram (Enumeration.classicalOrder I) presentations catalogues complete

end AllDiagrams

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed.DiagramLimits.Compactness
