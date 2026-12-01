import CubicalScheduledGlueRussell

namespace NatCubical.Glue.Sections.PresheafNat

open BoundSides (CubeSub)

universe u

/-- Natural numbers as an actual cubical presheaf. Geometric
    restriction preserves a numeral on every signed cube map. -/
abbrev naturals : Presheaf.{0} where
  At _ := Nat
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

abbrev terminal := Russell.terminalContext

def projection : Map naturals terminal := ⟨fun _ => (), fun _ _ => rfl⟩

def zero : Map terminal naturals := ⟨fun _ => 0, fun _ _ => rfl⟩

def successor : Map naturals naturals := ⟨Nat.succ, fun _ _ => rfl⟩

/-- The chosen Nat composition returns the actual cap. The checked
    lower edge of each side already identifies its upper value with
    that cap, since all restrictions are literal on naturals. -/
def natKan : Kan Cofibrations.original projection where
  compose box _ := box.cap
  atUpper _ _ := rfl
  natural _ _ _ := rfl
  full box _ active := (box.lower CubeSub.identity active).symm

def displayedNat : Displayed.{0,0} terminal where
  fibre _ := Nat
  restrict value _ := value
  identity _ := HEq.rfl
  compose _ _ _ := HEq.rfl
  congruent := by intros; exact HEq.rfl

def fibrantNat : Fibrant.{0,0} terminal where
  family := displayedNat
  kan := natKan.transfer
    ⟨fun value => value.2, fun _ _ => rfl⟩
    ⟨fun value => ⟨(), value⟩, fun _ _ => rfl⟩
    (fun _ => Unit.ext _ _) (fun _ => rfl) (fun _ => Sigma.ext (Unit.ext _ _) HEq.rfl)

theorem natKan_side (box : Box projection d) (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) (active : box.extent.holds sub) :
    natKan.compose box allowed = (box.side.endpoint true).value sub active :=
  natKan.onSide box allowed sub active

/-- Chosen zero and successor methods in a genuinely dependent
    fibrant motive over the Nat presheaf. -/
structure Methods (motive : Fibrant.{0,u} naturals) where
  zero : ∀ d : Nat, motive.family.fibre (d := d) 0
  step : ∀ {d : Nat} (n : Nat), motive.family.fibre (d := d) n → motive.family.fibre (d := d) (n+1)
  zero_natural : ∀ {d e : Nat} (sub : CubeSub d e), motive.family.restrict (zero d) sub = zero e
  step_natural : ∀ {d e : Nat} (n : Nat) (value : motive.family.fibre (d := d) n) (sub : CubeSub d e),
    motive.family.restrict (step n value) sub = step n (motive.family.restrict value sub)

variable {motive : Fibrant.{0,u} naturals}

def Methods.eliminate (methods : Methods motive) (d : Nat) : (n : Nat) → motive.family.fibre (d := d) n
  | 0 => methods.zero d
  | n+1 => methods.step n (methods.eliminate d n)

theorem Methods.eliminate_zero (methods : Methods motive) (d : Nat) :
    methods.eliminate d 0 = methods.zero d := rfl

theorem Methods.eliminate_successor (methods : Methods motive) (d n : Nat) :
    methods.eliminate d (n+1) = methods.step n (methods.eliminate d n) := rfl

theorem Methods.eliminate_natural (methods : Methods motive) (n : Nat) (sub : CubeSub d e) :
    motive.family.restrict (methods.eliminate d n) sub = methods.eliminate e n := by
  induction n with
  | zero => exact methods.zero_natural sub
  | succ n ih =>
    simp only [Methods.eliminate, methods.step_natural, ih]

/-- The dependent eliminator is a section of the total presheaf. -/
def Methods.section (methods : Methods motive) : Map naturals motive.family.total where
  apply {d} n := ⟨n, methods.eliminate d n⟩
  natural n sub := Sigma.ext rfl (heq_of_eq (methods.eliminate_natural n sub))

/-- Compile a known numeral to a finite chain. Each successor node
    consumes the checked value in the predecessor fibre. -/
def Methods.compile (methods : Methods motive) (d : Nat) : (n : Nat) →
    ReadyCuts.Rooted (motive.family.fibre (d := d) n)
  | 0 => .atom (methods.zero d)
  | n+1 => (methods.compile d n).map (methods.step n)

theorem Methods.compile_canonical (methods : Methods motive) (d n : Nat) :
    (methods.compile d n).canonical = methods.eliminate d n := by
  induction n with
  | zero => exact ReadyCuts.Rooted.canonical_atom _
  | succ n ih =>
    simp only [Methods.compile, Methods.eliminate, ReadyCuts.Rooted.canonical_map, ih]

theorem Methods.compile_terminal (methods : Methods motive) (d n : Nat)
    {state : ReadyCuts.State (methods.compile d n).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (methods.compile d n).program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values (methods.compile d n).root).map (cast (methods.compile d n).resultType) =
      some (methods.eliminate d n) :=
  ((methods.compile d n).terminal_value reached terminal).trans (congrArg some (methods.compile_canonical d n))

/-- The finite prefix stores the actual dependent value at each numeral. -/
private abbrev Prefix (motive : Fibrant.{0,u} naturals) (d bound : Nat) :=
  (n : Nat) → n ≤ bound → motive.family.fibre (d := d) n

private def extendPrefix (methods : Methods motive) {d bound : Nat}
    (previous : Prefix motive d bound) : Prefix motive d (bound+1) :=
  fun n atMost =>
    if highest : n = bound + 1 then
      highest.symm ▸ methods.step bound (previous bound (Nat.le_refl _))
    else
      previous n (by omega)

private def Methods.compilePrefix (methods : Methods motive) (d : Nat) : (bound : Nat) →
    ReadyCuts.Rooted (Prefix motive d bound)
  | 0 => .atom (fun _n atMost => (Nat.eq_zero_of_le_zero atMost).symm ▸ methods.zero d)
  | bound+1 => (methods.compilePrefix d bound).map (extendPrefix methods)

private theorem Methods.compilePrefix_correct (methods : Methods motive) (d bound : Nat)
    (n : Nat) (atMost : n ≤ bound) :
    (methods.compilePrefix d bound).canonical n atMost = methods.eliminate d n := by
  induction bound generalizing n with
  | zero =>
    have equal := Nat.eq_zero_of_le_zero atMost
    subst n
    simp only [Methods.compilePrefix, Methods.eliminate, ReadyCuts.Rooted.canonical_atom]
  | succ bound ih =>
    simp only [Methods.compilePrefix, ReadyCuts.Rooted.canonical_map, extendPrefix]
    split
    · next highest =>
      subst n
      simp only [Methods.eliminate, ih]
    · exact ih _ _

private def chosenNumeralGraph {box : Box projection d} (fields : ScheduledKanBox.Fields box)
    (allowed : Cofibrations.original.allows box.extent) :
    ReadyCuts.Rooted {n : Nat // n = box.cap} :=
  (ScheduledKanBox.compile fields natKan allowed).certified.map fun selected =>
    ⟨selected.val.val, (congrArg Subtype.val selected.property).trans
      (congrArg Subtype.val (ScheduledKanBox.compile_canonical fields natKan allowed))⟩

abbrev DependentValue (motive : Fibrant.{0,u} naturals) (d : Nat) :=
  (n : Nat) × motive.family.fibre (d := d) n

/-- The actual selected Nat member chooses the dependent entry. The
    known bound only determines how many recursive steps to compile. -/
def Methods.compileChosen (methods : Methods motive) {box : Box projection d}
    (fields : ScheduledKanBox.Fields box) (allowed : Cofibrations.original.allows box.extent) :
    ReadyCuts.Rooted (DependentValue motive d) :=
  let chosen : ReadyCuts.Rooted (ULift.{u} {n : Nat // n = box.cap}) :=
    (chosenNumeralGraph fields allowed).lift
  chosen.map₂ (methods.compilePrefix d box.cap) fun selected entries =>
    let n := selected.down.val
    ⟨n, entries n (selected.down.property.symm ▸ Nat.le_refl box.cap)⟩

theorem Methods.compileChosen_canonical (methods : Methods motive) {box : Box projection d}
    (fields : ScheduledKanBox.Fields box) (allowed : Cofibrations.original.allows box.extent) :
    (methods.compileChosen fields allowed).canonical =
      ⟨natKan.compose box allowed, methods.eliminate d (natKan.compose box allowed)⟩ := by
  unfold Methods.compileChosen
  rw [ReadyCuts.Rooted.canonical_map₂, ReadyCuts.Rooted.canonical_lift]
  rcases (chosenNumeralGraph fields allowed).canonical with ⟨_, rfl⟩
  exact Sigma.ext rfl (heq_of_eq (methods.compilePrefix_correct d box.cap box.cap _))

theorem Methods.compileChosen_terminal (methods : Methods motive) {box : Box projection d}
    (fields : ScheduledKanBox.Fields box) (allowed : Cofibrations.original.allows box.extent)
    {state : ReadyCuts.State (methods.compileChosen fields allowed).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (methods.compileChosen fields allowed).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := methods.compileChosen fields allowed
    (state.values graph.root).map (cast graph.resultType) =
      some ⟨natKan.compose box allowed, methods.eliminate d (natKan.compose box allowed)⟩ :=
  ((methods.compileChosen fields allowed).terminal_value reached terminal).trans
    (congrArg some (methods.compileChosen_canonical fields allowed))

def DependentValue.restrict (value : DependentValue motive d) (sub : CubeSub d e) :
    DependentValue motive e :=
  ⟨value.1, motive.family.restrict value.2 sub⟩

theorem Methods.compileChosen_natural (methods : Methods motive) {box : Box projection d}
    (fields : ScheduledKanBox.Fields box) (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) (next : ScheduledKanBox.Fields (box.pull sub)) :
    DependentValue.restrict (methods.compileChosen fields allowed).canonical sub =
      (methods.compileChosen next (Cofibrations.original.pull allowed sub)).canonical := by
  rw [methods.compileChosen_canonical]
  erw [methods.compileChosen_canonical]
  exact Sigma.ext rfl (heq_of_eq (methods.eliminate_natural _ sub))

/-- A typed continuation takes the whole dependent value at the selected
    numeral, with the fibre index retained as part of its input. -/
def Methods.cutChosen {result : Type u} (methods : Methods motive) {box : Box projection d}
    (fields : ScheduledKanBox.Fields box) (allowed : Cofibrations.original.allows box.extent)
    (continuation : ReadyCuts.Rooted (DependentValue motive d → result)) : ReadyCuts.Rooted result :=
  (methods.compileChosen fields allowed).map₂ continuation fun value run => run value

theorem Methods.cutChosen_terminal {result : Type u} (methods : Methods motive) {box : Box projection d}
    (fields : ScheduledKanBox.Fields box) (allowed : Cofibrations.original.allows box.extent)
    (continuation : ReadyCuts.Rooted (DependentValue motive d → result))
    {state : ReadyCuts.State (methods.cutChosen fields allowed continuation).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (methods.cutChosen fields allowed continuation).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := methods.cutChosen fields allowed continuation
    (state.values graph.root).map (cast graph.resultType) =
      some (continuation.canonical ⟨natKan.compose box allowed, methods.eliminate d (natKan.compose box allowed)⟩) := by
  exact ((methods.cutChosen fields allowed continuation).terminal_value reached terminal).trans
    (congrArg some (by
      rw [Methods.cutChosen, ReadyCuts.Rooted.canonical_map₂, Methods.compileChosen_canonical]))

/-- Discrete fibres may vary with the numeral. All cube maps act
    identically on a fixed fibre, so chosen composition keeps its cap. -/
def discreteMotive (fibres : Nat → Type u) : Fibrant.{0,u} naturals where
  family := {
    fibre := fibres
    restrict value _ := value
    identity _ := HEq.rfl
    compose _ _ _ := HEq.rfl
    congruent := by intros; exact HEq.rfl
  }
  kan := {
    compose box _ := box.cap
    atUpper box _ := box.capAt
    natural _ _ _ := rfl
    full box _ active := (box.lower CubeSub.identity active).symm
  }

namespace Examples

private def marks : Methods (discreteMotive (fun n => Fin (n+1))) where
  zero _ := ⟨0, Nat.zero_lt_succ _⟩
  step _ value := value.succ
  zero_natural _ := rfl
  step_natural _ _ _ := rfl

private theorem mark_value (d n : Nat) : (marks.eliminate d n).val = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg Nat.succ ih

private def tube : Box projection 1 where
  parameter := ()
  extent := Extent.newest 0 false
  cap := 3
  side := {
    value := fun _ _ => 3
    natural := by intros; rfl
    congruent := by intros; rfl
  }
  capAt := rfl
  sideAt _ _ := rfl
  lower _ _ := rfl

private theorem tube_allowed : Cofibrations.original.allows tube.extent :=
  Extent.newest_allowed 0 false

theorem tube_proper :
    tube.extent.holds (CubeSub.close (d := 0) false) ∧ ¬ tube.extent.holds CubeSub.identity :=
  ⟨Extent.newest_close_active 0 false, fun h => Bool.noConfusion ((Extent.newest_holds _ _).mp h)⟩

private def chosen := marks.compileChosen (ScheduledKanBox.Fields.ofBox tube) tube_allowed

theorem chosen_mark : chosen.canonical.1 = 3 ∧ chosen.canonical.2.val = 3 := by
  unfold chosen
  rw [Methods.compileChosen_canonical]
  exact ⟨rfl, mark_value 1 3⟩

private def markedCut :=
  marks.cutChosen (ScheduledKanBox.Fields.ofBox tube) tube_allowed
    (.atom fun value => (value.1 + 1, value.2.val))

/-- The closed graph computes both the selected fibre cardinality and
    the actual member supplied to its continuation. -/
theorem markedCut_terminal {state : ReadyCuts.State markedCut.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial markedCut.program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values markedCut.root).map (cast markedCut.resultType) = some (4, 3) := by
  exact (marks.cutChosen_terminal (ScheduledKanBox.Fields.ofBox tube) tube_allowed _ reached terminal).trans
    (congrArg some (by rw [ReadyCuts.Rooted.canonical_atom]; rfl))

#guard markedCut.canonical == (4, 3)

end Examples

end NatCubical.Glue.Sections.PresheafNat
