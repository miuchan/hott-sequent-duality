import CubicalLexicalSeedMergeNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames.LabelGraph

open SimpleFunctions (ReductionPath)

abbrev Edge := Nat × Nat

def Step (edges : List Edge) (first next : Nat) : Prop := (first, next) ∈ edges
abbrev Walk (edges : List Edge) := ReductionPath (Step edges)
abbrev Reached (edges : List Edge) (start : Nat) := {target : Nat // Walk edges start target}

private def Has {edges : List Edge} {start : Nat} (rows : List (Reached edges start)) (key : Nat) : Prop :=
  ∃ row ∈ rows, row.val = key

private def Closed {edges : List Edge} {start : Nat} (rows : List (Reached edges start)) : Prop :=
  ∀ {first next}, Step edges first next → Has rows first → Has rows next

private def chooseAt {edges : List Edge} {start : Nat} (seen : List (Reached edges start))
    (pending : List Nat) (edge : {pair : Edge // pair ∈ edges}) :
    Option {found : Reached edges start // found.val ∈ pending} :=
  if openTarget : edge.val.2 ∈ pending then
    seen.findSome? fun previous =>
      if atSource : previous.val = edge.val.1 then
        some ⟨⟨edge.val.2, (atSource ▸ previous.property).trans (.single edge.property)⟩, openTarget⟩
      else none
  else none

private def choose {edges : List Edge} {start : Nat} (seen : List (Reached edges start))
    (pending : List Nat) : Option {found : Reached edges start // found.val ∈ pending} :=
  edges.attach.findSome? (chooseAt seen pending)

private theorem choose_empty {edges : List Edge} {start : Nat} {seen : List (Reached edges start)}
    {pending : List Nat} (missing : choose seen pending = none)
    {first next : Nat} (edge : Step edges first next) (found : Has seen first) :
    next ∉ pending := by
  intro openTarget
  obtain ⟨previous, listed, atSource⟩ := found
  have absent := List.findSome?_eq_none_iff.mp missing ⟨(first, next), edge⟩ (List.mem_attach _ _)
  simp only [chooseAt, dite_eq_left openTarget] at absent
  have failed := List.findSome?_eq_none_iff.mp absent previous listed
  simp only [dite_eq_left atSource, reduceCtorEq] at failed

private structure SearchResult {edges : List Edge} {start : Nat} (seen : List (Reached edges start)) where
  rows : List (Reached edges start)
  closed : Closed rows
  retains : ∀ row ∈ seen, row ∈ rows

/-- Every recursion consumes a pending label. The invariant needs
only that the targets are either pending or already witnessed. -/
private def search {edges : List Edge} {start : Nat} (seen : List (Reached edges start))
    (pending : List Nat)
    (covers : ∀ edge ∈ edges, edge.2 ∈ pending ∨ Has seen edge.2) : SearchResult seen :=
  match selected : choose seen pending with
  | none => ⟨seen, fun edge available => (covers _ edge).resolve_left (choose_empty selected edge available), fun _ h => h⟩
  | some added =>
    let seen' := added.val :: seen
    let pending' := pending.filter (fun label => label != added.val.val)
    have covers' : ∀ edge ∈ edges, edge.2 ∈ pending' ∨ Has seen' edge.2 := by
      intro edge listed
      rcases covers edge listed with within | ⟨row, earlier, matched⟩
      · by_cases atNew : edge.2 = added.val.val
        · exact .inr ⟨added.val, List.mem_cons_self, atNew.symm⟩
        · exact .inl (List.mem_filter.mpr ⟨within, by simp [atNew]⟩)
      · exact .inr ⟨row, List.mem_cons_of_mem _ earlier, matched⟩
    let rest := search seen' pending' covers'
    ⟨rest.rows, rest.closed, fun row h => rest.retains row (List.mem_cons_of_mem _ h)⟩
termination_by pending.length
decreasing_by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨added.val.val, added.property, by simp⟩

private def fromStart (edges : List Edge) (start : Nat) :
    SearchResult (edges := edges) ([⟨start, .refl start⟩] : List (Reached edges start)) :=
  search [⟨start, .refl start⟩] ((edges.map Prod.snd).eraseDups)
    (fun edge present => .inl (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨edge, present, rfl⟩)))

def reachable (edges : List Edge) (start : Nat) : List (Reached edges start) :=
  (fromStart edges start).rows

private theorem Closed.follows {edges : List Edge} {start : Nat} {rows : List (Reached edges start)}
    (closed : Closed rows) {a b : Nat} (walk : Walk edges a b) (first : Has rows a) : Has rows b := by
  induction walk with
  | refl => exact first
  | more edge _ tail => exact tail (closed edge first)

theorem reachable_exact (edges : List Edge) (start finish : Nat) :
    (∃ row ∈ reachable edges start, row.val = finish) ↔ Walk edges start finish := by
  constructor
  · rintro ⟨row, _, rfl⟩
    exact row.property
  · intro walk
    let run := fromStart edges start
    exact Closed.follows run.closed walk ⟨⟨start, .refl start⟩, run.retains _ List.mem_cons_self, rfl⟩

private theorem nonempty (edges : List Edge) (start : Nat) : reachable edges start ≠ [] := by
  intro no
  obtain ⟨row, listed, _⟩ := (reachable_exact edges start start).mpr (.refl start)
  rw [no] at listed
  exact List.not_mem_nil listed

def least (edges : List Edge) (start : Nat) : Reached edges start :=
  (reachable edges start).minOn Subtype.val (nonempty edges start)

theorem least_le {edges : List Edge} {start finish : Nat} (walk : Walk edges start finish) :
    (least edges start).val ≤ finish := by
  obtain ⟨row, listed, rfl⟩ := (reachable_exact edges start finish).mpr walk
  exact List.apply_minOn_le_of_mem listed

theorem walk_reverse {edges : List Edge}
    (symmetric : ∀ {first next : Nat}, Step edges first next → Step edges next first)
    {first next : Nat} (walk : Walk edges first next) : Walk edges next first := by
  induction walk with
  | refl => exact .refl _
  | more edge _ tail => exact tail.trans (.single (symmetric edge))

theorem least_connected {edges : List Edge}
    (symmetric : ∀ {first next : Nat}, Step edges first next → Step edges next first)
    {first next : Nat} (walk : Walk edges first next) :
    (least edges first).val = (least edges next).val :=
  Nat.le_antisymm (least_le (walk.trans (least edges next).property))
    (least_le ((walk_reverse symmetric walk).trans (least edges first).property))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames.LabelGraph
