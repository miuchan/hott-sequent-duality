import CubicalRussellUniverse
import CubicalGlueFibreExtension

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

def Extent.asFace (extent : Extent d) : Face (representable d) where
  holds := Quot.lift (fun sub => extent.holds sub)
    (fun _ _ same => propext (extent.congruent same))
  stable := by
    intro e f parameter active sub
    induction parameter using Quot.ind with
    | mk old => exact extent.stable active sub

theorem Extent.asFace_formula (guard : Dimension d) :
    (Extent.formula guard).asFace = representableFace guard := by
  have equal : @Face.holds _ (Extent.formula guard).asFace = @Face.holds _ (representableFace guard) := by
    funext e parameter
    induction parameter using Quot.ind with
    | mk sub => rfl
  generalize hLeft : (Extent.formula guard).asFace = left at *
  generalize hRight : representableFace guard = right at *
  cases left
  cases right
  rw [Face.mk.injEq]
  exact equal

namespace Partial

variable {family : Presheaf.{u}} {extent : Extent d} (sectionData : Partial family extent)
variable (truth : ∀ {e} (sub : CubeSub d e), Decidable (extent.holds sub))

private def onRepresentatives (sub : CubeSub d e) : Option (family.At e) :=
  @dite _ _ (truth sub) (fun h => some (sectionData.value sub h)) (fun _ => none)

private theorem onRepresentatives_congr {first next : CubeSub d e} (same : CubeEquivalent first next) :
    sectionData.onRepresentatives truth first = sectionData.onRepresentatives truth next := by
  unfold onRepresentatives
  by_cases active : extent.holds first
  · have also := (extent.congruent same).mp active
    rw [dite_eq_left active, dite_eq_left also, sectionData.congruent same active also]
  · rw [dite_eq_right active, dite_eq_right (fun new => active ((extent.congruent same).mpr new))]

private def onCubes (parameter : (representable d).At e) : Option (family.At e) :=
  Quot.lift (sectionData.onRepresentatives truth) (fun _ _ same => sectionData.onRepresentatives_congr truth same) parameter

private theorem onCubes_exposed (parameter : (representable d).At e) (active : extent.asFace.holds parameter) :
    (sectionData.onCubes truth parameter).isSome = true := by
  induction parameter using Quot.ind with
  | mk sub =>
    change (sectionData.onRepresentatives truth sub).isSome = true
    change extent.holds sub at active
    unfold onRepresentatives
    rw [dite_eq_left active]
    rfl

private def atExposed (parameter : (representable d).At e) (active : extent.asFace.holds parameter) : family.At e :=
  (sectionData.onCubes truth parameter).get (sectionData.onCubes_exposed truth parameter active)

private theorem atExposed_mk (sub : CubeSub d e) (active : extent.holds sub) :
    sectionData.atExposed truth (Quot.mk _ sub) active = sectionData.value sub active := by
  have computed : sectionData.onCubes truth (Quot.mk _ sub) = some (sectionData.value sub active) := by
    change sectionData.onRepresentatives truth sub = _
    unfold onRepresentatives
    rw [dite_eq_left active]
  exact Option.get_of_eq_some _ computed

/-- A section on an extent is an actual presheaf map out of its
    representable truth locus. -/
def asMap : Map extent.asFace.context family where
  apply value := sectionData.atExposed truth value.val value.property
  natural value sub := by
    rcases value with ⟨parameter, active⟩
    induction parameter using Quot.ind with
    | mk old =>
      change family.restrict (sectionData.atExposed truth (Quot.mk _ old) active) sub =
        sectionData.atExposed truth (Quot.mk _ (old.thenDo sub)) (extent.stable active sub)
      rw [sectionData.atExposed_mk truth old active,
        sectionData.atExposed_mk truth (old.thenDo sub) (extent.stable active sub)]
      exact sectionData.natural old sub active (extent.stable active sub)

theorem asMap_mk (sub : CubeSub d e) (active : extent.holds sub) :
    (sectionData.asMap truth).apply ⟨Quot.mk _ sub, active⟩ = sectionData.value sub active :=
  sectionData.atExposed_mk truth sub active

end Partial

namespace Russell

structure Row (d : Nat) where
  guard : Dimension d
  code : Partial russellUniverse.{u} (Extent.formula guard)

namespace Row

def test (row : Row.{u} d) (sub : CubeSub d e) : Bool :=
  (row.guard.subst sub).erase.holds []

theorem test_iff (row : Row.{u} d) (sub : CubeSub d e) :
    row.test sub = true ↔ (Extent.formula row.guard).holds sub :=
  (Extent.formula_holds row.guard sub).symm

def pull (row : Row.{u} d) (sub : CubeSub d e) : Row.{u} e where
  guard := row.guard.subst sub
  code := Extent.formula_pull row.guard sub ▸ row.code.pull sub

private theorem value_after_extent_eq {family : Presheaf.{u}} {first next : Extent d}
    (eq : first = next) (values : Partial family first) (sub : CubeSub d e)
    (before : first.holds sub) (after : next.holds sub) :
    (eq ▸ values : Partial family next).value sub after = values.value sub before := by
  subst next
  rfl

theorem pull_value (row : Row.{u} d) (sub : CubeSub d e) (next : CubeSub e f)
    (before : (Extent.formula row.guard).holds (sub.thenDo next))
    (after : (Extent.formula (row.guard.subst sub)).holds next) :
    (row.pull sub).code.value next after = row.code.value (sub.thenDo next) before :=
  value_after_extent_eq (Extent.formula_pull row.guard sub) (row.code.pull sub) next before after

theorem pull_visible (row : Row.{u} d) (sub : CubeSub d e) (next : CubeSub e f) :
    (Extent.formula (row.pull sub).guard).holds next ↔ (Extent.formula row.guard).holds (sub.thenDo next) := by
  change (Extent.formula (row.guard.subst sub)).holds next ↔ (Extent.formula row.guard).holds (sub.thenDo next)
  rw [← Extent.formula_pull]

end Row

/-- Compatibility compares entire Russell codes, including their
    chosen composition, on all actual maps that force both guards. -/
structure System (d : Nat) where
  rows : List (Row.{u} d)
  agrees : ∀ {e} (sub : CubeSub d e) (first next : Row.{u} d),
    first ∈ rows → next ∈ rows →
    ∀ (left : (Extent.formula first.guard).holds sub) (right : (Extent.formula next.guard).holds sub),
      first.code.value sub left = next.code.value sub right

namespace System

variable (system : System.{u} d)

def extent : Extent d where
  holds sub := ∃ row ∈ system.rows, (Extent.formula row.guard).holds sub
  stable active next := by
    obtain ⟨row, listed, active⟩ := active
    exact ⟨row, listed, (Extent.formula row.guard).stable active next⟩
  congruent same := by
    constructor
    · rintro ⟨row, listed, active⟩
      exact ⟨row, listed, ((Extent.formula row.guard).congruent same).mp active⟩
    · rintro ⟨row, listed, active⟩
      exact ⟨row, listed, ((Extent.formula row.guard).congruent same).mpr active⟩

def choose (sub : CubeSub d e) : Option (Row.{u} d) :=
  system.rows.find? fun row => row.test sub

theorem choose_iff (sub : CubeSub d e) : (system.choose sub).isSome = true ↔ system.extent.holds sub := by
  change (system.rows.find? (fun row => row.test sub)).isSome = true ↔
    ∃ row ∈ system.rows, (Extent.formula row.guard).holds sub
  simp only [List.find?_isSome, Row.test_iff]

private def selected (sub : CubeSub d e) (active : system.extent.holds sub) : Row.{u} d :=
  (system.choose sub).get ((system.choose_iff sub).mpr active)

private theorem selected_eq (sub : CubeSub d e) (active : system.extent.holds sub) :
    system.choose sub = some (system.selected sub active) :=
  (Option.some_get _).symm

private theorem selected_mem (sub : CubeSub d e) (active : system.extent.holds sub) :
    system.selected sub active ∈ system.rows :=
  List.mem_of_find?_eq_some (system.selected_eq sub active)

private theorem selected_visible (sub : CubeSub d e) (active : system.extent.holds sub) :
    (Extent.formula (system.selected sub active).guard).holds sub :=
  ((system.selected sub active).test_iff sub).mp (List.find?_some (p := fun row : Row.{u} d => row.test sub)
    (system.selected_eq sub active))

def read (sub : CubeSub d e) (active : system.extent.holds sub) : RussellCode.{u} e :=
  (system.selected sub active).code.value sub (system.selected_visible sub active)

theorem read_row (sub : CubeSub d e) (active : system.extent.holds sub)
    (row : Row.{u} d) (listed : row ∈ system.rows) (visible : (Extent.formula row.guard).holds sub) :
    system.read sub active = row.code.value sub visible :=
  system.agrees sub _ row (system.selected_mem sub active) listed (system.selected_visible sub active) visible

def assembled : Partial russellUniverse.{u} system.extent where
  value := system.read
  natural sub next active after := by
    let row := system.selected sub active
    have seen := system.selected_visible sub active
    have later := (Extent.formula row.guard).stable seen next
    exact (row.code.natural sub next seen later).trans
      (system.read_row (sub.thenDo next) after row (system.selected_mem sub active) later).symm
  congruent same active after := by
    rename_i e first next
    let row := system.selected first active
    have seen := system.selected_visible first active
    have later := ((Extent.formula row.guard).congruent same).mp seen
    exact (row.code.congruent same seen later).trans
      (system.read_row next after row (system.selected_mem first active) later).symm

/-- The finite join is a literal original face for the assembly. -/
def unionFormula (rows : List (Row.{u} d)) : Dimension d :=
  rows.foldr (fun row rest => .join row.guard rest) .bottom

theorem unionFormula_iff (rows : List (Row.{u} d)) (sub : CubeSub d e) :
    (Extent.formula (unionFormula rows)).holds sub ↔ ∃ row ∈ rows, (Extent.formula row.guard).holds sub := by
  induction rows with
  | nil =>
    constructor
    · intro impossible
      exact (Bool.noConfusion ((Extent.formula_holds _ _).mp impossible))
    · rintro ⟨row, listed, _⟩
      cases listed
  | cons first rest ih =>
    change (Extent.formula (.join first.guard (unionFormula rest))).holds sub ↔ _
    rw [← Extent.formula_union]
    change ((Extent.formula first.guard).holds sub ∨ (Extent.formula (unionFormula rest)).holds sub) ↔ _
    rw [ih]
    constructor
    · rintro (visible | ⟨row, listed, visible⟩)
      · exact ⟨first, List.mem_cons_self, visible⟩
      · exact ⟨row, List.mem_cons_of_mem _ listed, visible⟩
    · rintro ⟨row, listed, visible⟩
      rcases List.mem_cons.mp listed with rfl | listed
      · exact Or.inl visible
      · exact Or.inr ⟨row, listed, visible⟩

theorem extent_formula : system.extent = Extent.formula (unionFormula system.rows) :=
  Extent.ext_holds fun sub => (unionFormula_iff system.rows sub).symm

def extentDecidable (sub : CubeSub d e) : Decidable (system.extent.holds sub) :=
  decidable_of_iff ((system.choose sub).isSome = true) (system.choose_iff sub)

def codeMap : Map system.extent.asFace.context russellUniverse.{u} :=
  system.assembled.asMap system.extentDecidable

theorem originalFace :
    system.extent.asFace = representableFace (unionFormula system.rows) :=
  (congrArg Extent.asFace system.extent_formula).trans (Extent.asFace_formula _)

def originalFaceCodeMap : Map (representableFace (unionFormula system.rows)).context russellUniverse.{u} :=
  system.originalFace ▸ system.codeMap

theorem codeMap_row (sub : CubeSub d e) (row : Row.{u} d) (listed : row ∈ system.rows)
    (active : (Extent.formula row.guard).holds sub) :
    system.codeMap.apply ⟨Quot.mk _ sub, ⟨row, listed, active⟩⟩ = row.code.value sub active :=
  (system.assembled.asMap_mk system.extentDecidable sub ⟨row, listed, active⟩).trans
    (system.read_row sub ⟨row, listed, active⟩ row listed active)

theorem assembly_unique (candidate : Partial russellUniverse.{u} system.extent)
    (isOnRow : ∀ {e} (sub : CubeSub d e) (row : Row.{u} d) (listed : row ∈ system.rows)
      (seen : (Extent.formula row.guard).holds sub), candidate.value sub ⟨row, listed, seen⟩ = row.code.value sub seen) :
    candidate = system.assembled := by
  apply eq_of_heq
  apply Partial.values_heq rfl
  intro e sub active after
  let row := system.selected sub after
  exact (isOnRow sub row (system.selected_mem sub after) (system.selected_visible sub after)).trans
    (system.read_row sub after row (system.selected_mem sub after) (system.selected_visible sub after)).symm

def pull (sub : CubeSub d e) : System.{u} e where
  rows := system.rows.map (Row.pull · sub)
  agrees := by
    intro f next first last inFirst inLast activeFirst activeLast
    obtain ⟨left, listedLeft, rfl⟩ := List.mem_map.mp inFirst
    obtain ⟨right, listedRight, rfl⟩ := List.mem_map.mp inLast
    have beforeLeft := (left.pull_visible sub next).mp activeFirst
    have beforeRight := (right.pull_visible sub next).mp activeLast
    exact (left.pull_value sub next beforeLeft activeFirst).trans
      ((system.agrees (sub.thenDo next) left right listedLeft listedRight beforeLeft beforeRight).trans
        (right.pull_value sub next beforeRight activeLast).symm)

theorem pull_extent (sub : CubeSub d e) : (system.pull sub).extent = system.extent.pull sub := by
  apply Extent.ext_holds
  intro f next
  change (∃ row ∈ system.rows.map (Row.pull · sub), (Extent.formula row.guard).holds next) ↔
    (∃ row ∈ system.rows, (Extent.formula row.guard).holds (sub.thenDo next))
  constructor
  · rintro ⟨image, listed, active⟩
    obtain ⟨row, oldListed, rfl⟩ := List.mem_map.mp listed
    exact ⟨row, oldListed, (row.pull_visible sub next).mp active⟩
  · rintro ⟨row, listed, active⟩
    exact ⟨row.pull sub, List.mem_map.mpr ⟨row, listed, rfl⟩, (row.pull_visible sub next).mpr active⟩

theorem pull_assembled (sub : CubeSub d e) :
    HEq (system.assembled.pull sub) (system.pull sub).assembled := by
  apply Partial.values_heq (system.pull_extent sub).symm
  intro f next active after
  obtain ⟨row, listed, visible⟩ := active
  have imageListed : row.pull sub ∈ (system.pull sub).rows := List.mem_map.mpr ⟨row, listed, rfl⟩
  have imageVisible := (row.pull_visible sub next).mpr visible
  exact (system.read_row _ _ row listed visible).trans
    ((row.pull_value sub next visible imageVisible).symm.trans
      ((system.pull sub).read_row next after (row.pull sub) imageListed imageVisible).symm)

end System

namespace Examples

private def pointFamily (context : Presheaf.{0}) : Displayed.{0,0} context where
  fibre _ := Unit
  restrict _ _ := ()
  identity value := by cases value; rfl
  compose _ _ _ := HEq.rfl
  congruent := by intros; rfl

private def pointCode (root : Nat) : RussellCode.{0} root where
  family := pointFamily (representable root)
  kan :=
    { compose := fun box _ => ⟨box.upper, ()⟩
      atUpper := fun _ _ => rfl
      natural := fun box _ sub => Sigma.ext (Box.end_restrict box.parameter sub true) HEq.rfl
      full := by
        intro d box _ active
        refine Sigma.ext ?_ (by cases ((box.side.endpoint true).value CubeSub.identity active).2; rfl)
        have equation : (box.side.value CubeSub.identity active).1 =
            (representable root).restrict box.parameter (CubeSub.identity : CubeSub d d).lift :=
          box.sideAt CubeSub.identity active
        change box.upper = (representable root).restrict (box.side.value CubeSub.identity active).1 (CubeSub.close true)
        rw [equation, cube_lift_identity, (representable root).identity]
        rfl }

private def pointRow (guard : Dimension d) : Row.{0} d where
  guard := guard
  code :=
    { value := fun sub _ => russellUniverse.restrict (pointCode d) sub
      natural := fun sub next _ _ => russellUniverse.compose (pointCode d) sub next
      congruent := fun same _ _ => russellUniverse.congruent (pointCode d) same }

private def endpoints : System.{0} 1 where
  rows := [pointRow (.literal 0 false), pointRow (.literal 0 true)]
  agrees := by
    intro e sub left right leftIn rightIn holdLeft holdRight
    simp only [List.mem_cons, List.not_mem_nil, or_false] at leftIn rightIn
    rcases leftIn with rfl | rfl <;> rcases rightIn with rfl | rfl <;> rfl

#guard !(endpoints.choose CubeSub.identity).isSome
#guard (endpoints.choose (CubeSub.close false : CubeSub 1 0)).isSome
#guard (endpoints.choose (CubeSub.close true : CubeSub 1 0)).isSome

private def pointwiseJoin : CubeSub 1 2 := fun _ => .join (.literal 0 true) (.literal 1 true)

#guard !((endpoints.pull pointwiseJoin).choose CubeSub.identity).isSome
#guard ((endpoints.pull pointwiseJoin).choose (fun index : Fin 2 =>
  if index.val == 0 then Dimension.top else Dimension.bottom : CubeSub 2 0)).isSome

end Examples

end Russell
end NatCubical.Glue.Sections
