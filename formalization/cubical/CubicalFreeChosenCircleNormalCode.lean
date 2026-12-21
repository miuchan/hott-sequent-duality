import CubicalFreeChosenCircleOuterForm

namespace NatCubical.Glue.Sections.FreeChosenCircleNormalCode

open BoundSides (CubeSub Dimension Profile)
open NatCubical.DependentVectors (CircleAtom)
open FreeCircleInterpretation (forget)
open FreeChosenCircle (Cube)
open FreeChosenCircleAtoms (atom atomCheck)
open FreeChosenCircleOuterForm (proper_compose_eq_iff_charts proper_compose_ne_atom)
open GeneratedGuard (clampClause)

mutual
/-- Finite normal observations for the free chosen Circle. The row
order is the canonical chart order of an unforced extent. -/
inductive Code : Nat → Type
  | atom (written : CircleAtom d) : Code d
  | box (charts : List (Profile d)) (cap : Code d) (sides : SideCodes d) : Code d

inductive SideCodes : Nat → Type
  | nil : SideCodes d
  | cons (line : Code (d+1)) (rest : SideCodes d) : SideCodes d
end

mutual
def Code.compare (first next : Code d) : Bool :=
  match first, next with
  | .atom left, .atom right => atomCheck left right
  | .box firstGuard left firstSides, .box nextGuard right nextSides =>
    decide (firstGuard = nextGuard) && left.compare right && firstSides.compare nextSides
  | _, _ => false
termination_by structural first

def SideCodes.compare (first next : SideCodes d) : Bool :=
  match first, next with
  | .nil, .nil => true
  | .cons left firstTail, .cons right nextTail => left.compare right && firstTail.compare nextTail
  | _, _ => false
termination_by structural first
end

private abbrev NativeBox (d : Nat) := Box (forget.{0,0} FreeChosenCircle.space) d

/-- The semantic lines observed at the whole canonical chart cubes. -/
def chartLines (box : NativeBox d) (guard : Dimension d) (named : Extent.formula guard = box.extent) :
    List (Cube (d+1)) :=
  (FaceCharts.canonical guard).attach.map
    (fun chart => box.side.value (clampClause chart.val) (FreeChosenCircle.activeOfChart box named chart.property))

mutual
inductive Code.Reads : {d : Nat} → Code d → Cube d → Prop
  | atom (written : CircleAtom d) : Code.Reads (.atom written) (FreeChosenCircleAtoms.atom written)
  | box (box : NativeBox d) (guard : Dimension d) (named : Extent.formula guard = box.extent)
      (off : ¬ box.extent.holds CubeSub.identity)
      {cap : Code d} {sides : SideCodes d}
      (capReads : Code.Reads cap box.cap)
      (wallReads : sides.Reads (chartLines box guard named)) :
      Code.Reads (.box (FaceCharts.canonical guard) cap sides) (FreeChosenCircle.compose box ⟨guard, named⟩)

inductive SideCodes.Reads : {d : Nat} → SideCodes d → List (Cube (d+1)) → Prop
  | nil : SideCodes.Reads (.nil : SideCodes d) []
  | cons {line : Code (d+1)} {tail : SideCodes d} {value : Cube (d+1)} {values : List (Cube (d+1))}
      (head : line.Reads value) (rest : SideCodes.Reads tail values) : SideCodes.Reads (.cons line tail) (value :: values)
end

private theorem map_attach_ext {α β : Type} {left right : List α} (same : left = right)
    (first : {a // a ∈ left} → β) (next : {a // a ∈ right} → β)
    (agrees : ∀ (a : α) (listed : a ∈ left), first ⟨a, listed⟩ = next ⟨a, same ▸ listed⟩) :
    left.attach.map first = right.attach.map next := by
  subst right
  apply List.map_congr_left
  intro item _
  exact agrees item.val item.property

private theorem entry_eq_of_map_attach_eq {α β : Type} {charts : List α}
    (first next : {a // a ∈ charts} → β)
    (same : charts.attach.map first = charts.attach.map next) (a : α) (listed : a ∈ charts) :
    first ⟨a, listed⟩ = next ⟨a, listed⟩ := by
  obtain ⟨index, found⟩ := List.get_of_mem (List.mem_attach charts ⟨a, listed⟩)
  have position := congrArg (fun (table : List β) => table[index.val]?) same
  have getAt : charts.attach[index.val] = ⟨a, listed⟩ := found
  simpa only [List.getElem?_map, List.getElem?_eq_getElem index.isLt, getAt,
    Option.map_some, Option.some.injEq] using position

private theorem entry_eq_of_map_attach_eq' {α β : Type} {left right : List α} (same : left = right)
    (first : {a // a ∈ left} → β) (next : {a // a ∈ right} → β)
    (values : left.attach.map first = right.attach.map next) (a : α) (listed : a ∈ left) :
    first ⟨a, listed⟩ = next ⟨a, same ▸ listed⟩ := by
  subst right
  exact entry_eq_of_map_attach_eq first next values a listed

private theorem chartLines_eq_iff (first next : NativeBox d) {firstGuard nextGuard : Dimension d}
    (firstNamed : Extent.formula firstGuard = first.extent)
    (nextNamed : Extent.formula nextGuard = next.extent)
    (same : FaceCharts.canonical firstGuard = FaceCharts.canonical nextGuard) :
    chartLines first firstGuard firstNamed = chartLines next nextGuard nextNamed ↔
      ∀ chart (listed : chart ∈ FaceCharts.canonical firstGuard),
        first.side.value (clampClause chart) (FreeChosenCircle.activeOfChart first firstNamed listed) =
          next.side.value (clampClause chart) (FreeChosenCircle.activeOfChart next nextNamed (same ▸ listed)) := by
  unfold chartLines
  constructor
  · intro equal chart listed
    exact entry_eq_of_map_attach_eq' same _ _ equal chart listed
  · intro agree
    apply map_attach_ext same
    exact agree

mutual
/-- On realized codes, equality of the finite observations reflects and
preserves equality of the actual points of the freely chosen model. -/
theorem Code.compare_exact {first next : Code d} {left right : Cube d}
    (firstReads : first.Reads left) (nextReads : next.Reads right) :
    first.compare next = true ↔ left = right := by
  cases firstReads with
  | atom first =>
    cases nextReads with
    | atom next => exact (FreeChosenCircleAtoms.equality_iff first next).symm
    | box box guard named off cap side =>
      exact ⟨fun invalid => Bool.noConfusion invalid, fun same =>
        False.elim ((proper_compose_ne_atom box first ⟨guard, named⟩ off) same.symm)⟩
  | box firstBox firstGuard firstNamed firstOff firstCap firstSides =>
    cases nextReads with
    | atom next =>
      exact ⟨fun invalid => Bool.noConfusion invalid, fun same =>
        False.elim ((proper_compose_ne_atom firstBox next ⟨firstGuard, firstNamed⟩ firstOff) same)⟩
    | box nextBox nextGuard nextNamed nextOff nextCap nextSides =>
      simp only [Code.compare, Bool.and_eq_true, decide_eq_true_eq,
        Code.compare_exact firstCap nextCap, SideCodes.compare_exact firstSides nextSides]
      refine Iff.trans ?_ (proper_compose_eq_iff_charts firstBox nextBox firstNamed nextNamed firstOff nextOff).symm
      constructor
      · rintro ⟨⟨guard, cap⟩, lines⟩
        exact ⟨guard, cap, (chartLines_eq_iff firstBox nextBox firstNamed nextNamed guard).mp lines⟩
      · rintro ⟨guard, cap, lines⟩
        exact ⟨⟨guard, cap⟩, (chartLines_eq_iff firstBox nextBox firstNamed nextNamed guard).mpr lines⟩
termination_by sizeOf first
decreasing_by all_goals simp_wf; subst_vars; simp_wf; omega

theorem SideCodes.compare_exact {first next : SideCodes d} {left right : List (Cube (d+1))}
    (firstReads : first.Reads left) (nextReads : next.Reads right) :
    first.compare next = true ↔ left = right := by
  cases firstReads <;> cases nextReads
  · simp [SideCodes.compare]
  · simp [SideCodes.compare]
  · simp [SideCodes.compare]
  · rename_i a b c e fst tail fst' tail'
    simp only [SideCodes.compare, Bool.and_eq_true, List.cons.injEq, Code.compare_exact a fst',
      SideCodes.compare_exact b tail']
termination_by sizeOf first
decreasing_by all_goals simp_wf; subst_vars; simp_wf; omega
end

end NatCubical.Glue.Sections.FreeChosenCircleNormalCode
