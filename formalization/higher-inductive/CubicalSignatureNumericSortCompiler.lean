import CubicalSignaturePrintedRawCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.NumericSortCompiler

open LedgerIteration
open OrdinalRawCompiler (Position)

universe m

/-- A numeric sorting table contains no range proofs for identity
    or composition entries. Arrow numbers are local to each
    ordered pair of written sorts. -/
structure Table (Label : Type m) where
  count : Nat
  labels : Position.{m} count → Label
  homCount : Position.{m} count → Position.{m} count → Nat
  identity : Position.{m} count → Nat
  compose : Position.{m} count → Position.{m} count → Position.{m} count → Nat → Nat → Nat

namespace Table

variable {Label : Type m} (raw : Table Label)

abbrev Obj := Position.{m} raw.count
abbrev Arrow (i j : raw.Obj) := Position.{m} (raw.homCount i j)

def InBounds : Prop :=
  (∀ i : raw.Obj, raw.identity i < raw.homCount i i) ∧
  (∀ (i j k : raw.Obj) (f : raw.Arrow i j) (g : raw.Arrow j k),
    raw.compose i j k f.down.val g.down.val < raw.homCount i k)

private instance finiteUniversal {n : Nat} {P : Position.{m} n → Prop}
    [each : ∀ point, Decidable (P point)] : Decidable (∀ point, P point) :=
  (ConstructorOperands.Layout.ordinal n).all P each

def rangeDecision : Decidable raw.InBounds := by
  unfold InBounds
  infer_instance

def rangeCheck : Option (PLift raw.InBounds) :=
  match raw.rangeDecision with
  | .isTrue good => some ⟨good⟩
  | .isFalse _ => none

theorem rangeCheck_iff : raw.rangeCheck.isSome ↔ raw.InBounds := by
  unfold rangeCheck
  split <;> simp_all

theorem rangeCheck_exact (bounded : raw.InBounds) : raw.rangeCheck = some ⟨bounded⟩ := by
  cases verified : raw.rangeDecision with
  | isTrue good => rw [rangeCheck, verified]
  | isFalse bad => exact (bad bounded).elim

/-- Restore a bounded arrow only after the numeric range checks. -/
def restore (bounded : raw.InBounds) : SortTable Label where
  count := raw.count
  labels := raw.labels
  homCount := raw.homCount
  identity i := ULift.up ⟨raw.identity i, bounded.1 i⟩
  compose {i j k} first next :=
    ULift.up ⟨raw.compose i j k first.down.val next.down.val, bounded.2 i j k first next⟩

/-- Literal unit and associativity equations on the supplied natural
    numbers, independent of the category obtained by restoration. -/
def NumericLaws : Prop :=
  (∀ (i j : raw.Obj) (f : raw.Arrow i j),
    raw.compose i i j (raw.identity i) f.down.val = f.down.val) ∧
  (∀ (i j : raw.Obj) (f : raw.Arrow i j),
    raw.compose i j j f.down.val (raw.identity j) = f.down.val) ∧
  (∀ (i j k l : raw.Obj) (f : raw.Arrow i j) (g : raw.Arrow j k) (h : raw.Arrow k l),
    raw.compose i k l (raw.compose i j k f.down.val g.down.val) h.down.val =
      raw.compose i j l f.down.val (raw.compose j k l g.down.val h.down.val))

private theorem position_ext {n : Nat} {first next : Position.{m} n}
    (same : first.down.val = next.down.val) : first = next :=
  congrArg ULift.up (Fin.ext same)

theorem restore_laws_iff (bounded : raw.InBounds) :
    (raw.restore bounded).Laws ↔ raw.NumericLaws := by
  constructor
  · intro laws
    exact ⟨fun i j f => congrArg (fun a : raw.Arrow i j => a.down.val) (laws.1 i j f),
      fun i j f => congrArg (fun a : raw.Arrow i j => a.down.val) (laws.2.1 i j f),
      fun i j k l f g h => congrArg (fun a : raw.Arrow i l => a.down.val) (laws.2.2 i j k l f g h)⟩
  · intro laws
    exact ⟨fun i j f => position_ext (laws.1 i j f),
      fun i j f => position_ext (laws.2.1 i j f),
      fun i j k l f g h => position_ext (laws.2.2 i j k l f g h)⟩

/-- Checking the numeric data alone constructs a sorting category
    precisely when the bounds and the numeric categorical equations hold. -/
def form : Option ((bounded : PLift raw.InBounds) × PLift (raw.restore bounded.down).Laws) :=
  raw.rangeCheck.bind fun bounded =>
    ((raw.restore bounded.down).check).map fun laws => ⟨bounded, laws⟩

theorem form_iff : raw.form.isSome ↔ raw.InBounds ∧ raw.NumericLaws := by
  constructor
  · intro valid
    let found := raw.form.get valid
    exact ⟨found.1.down, (raw.restore_laws_iff found.1.down).mp found.2.down⟩
  · rintro ⟨bounded, laws⟩
    unfold form
    rw [raw.rangeCheck_exact bounded, Option.bind_some, Option.isSome_map]
    exact ((raw.restore bounded).check_iff).mpr ((raw.restore_laws_iff bounded).mpr laws)

section Compile

variable {S : DirectedStages.{m}} {Var Token Root : Type m} {count : Nat}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]
  {header : Header Label Var Token Root count}

variable (written : ∀ bounded formed, Source (J := (raw.restore bounded).category formed) header)
  (chain : ∀ bounded formed, DiagramChain.{m,m,m,m} S ((raw.restore bounded).category formed))

abbrev Output :=
  (bounded : PLift raw.InBounds) × SortTable.Output (raw.restore bounded.down) (written bounded.down) (chain bounded.down)

def compile : Option (Output raw written chain) :=
  raw.rangeCheck.bind fun bounded =>
    ((raw.restore bounded.down).compile (written bounded.down) (chain bounded.down)).map fun checked =>
      ⟨bounded, checked⟩

/-- The complete returned body, including original indexed addresses
    and both cell endpoints, comes from the ordinary adaptive checker. -/
theorem compile_exact (bounded : raw.InBounds) (laws : raw.NumericLaws) :
    let table := raw.restore bounded
    let formed := (raw.restore_laws_iff bounded).mpr laws
    raw.compile written chain =
      (AppendConstruction.AdaptiveSequential.check (written bounded formed).lower.body (chain bounded formed)
        table.sortReader table.sortEquality).map (fun checked => ⟨⟨bounded⟩, ⟨⟨formed⟩, checked⟩⟩) := by
  let table := raw.restore bounded
  let formed := (raw.restore_laws_iff bounded).mpr laws
  unfold compile
  rw [raw.rangeCheck_exact bounded, Option.bind_some]
  refine (congrArg (Option.map (fun checked => (⟨⟨bounded⟩, checked⟩ : Output raw written chain)))
    (table.compile_exact (written bounded) (chain bounded) formed)).trans ?_
  rw [Option.map_map]
  rfl

theorem rejects_out_of_bounds (invalid : ¬ raw.InBounds) : raw.compile written chain = none := by
  unfold compile
  cases checked : raw.rangeCheck with
  | none => rfl
  | some bounded => exact (invalid bounded.down).elim

theorem rejects_bad_laws (bounded : raw.InBounds) (invalid : ¬ raw.NumericLaws) :
    raw.compile written chain = none := by
  unfold compile
  rw [raw.rangeCheck_exact bounded, Option.bind_some]
  have bad : ¬ (raw.restore bounded).Laws :=
    fun laws => invalid ((raw.restore_laws_iff bounded).mp laws)
  have stopped := (raw.restore bounded).compile_rejects_invalid (written bounded) (chain bounded) bad
  exact congrArg (Option.map (fun checked => (⟨⟨bounded⟩, checked⟩ : Output raw written chain))) stopped

end Compile

/-- A projection can be printed before typed source/target
    codes or an arrow in their hom set have been chosen. -/
structure ArrowName (Label : Type m) where
  origin : Label
  target : Label
  number : Nat

structure ReadArrow where
  origin : raw.Obj
  target : raw.Obj
  arrow : raw.Arrow origin target

section Names

variable [DecidableEq Label]

def sortNames : DeclarativeRaw.Named.Names Label raw.Obj :=
  (Bindings.numbered raw.labels id).reader

def readArrow (name : ArrowName Label) : Option raw.ReadArrow := do
  let i ← raw.sortNames.lookup name.origin
  let k ← raw.sortNames.lookup name.target
  if fits : name.number < raw.homCount i k then
    some ⟨i, k, ULift.up ⟨name.number, fits⟩⟩
  else none

/-- Reading certifies the exact visible origin and target and retains
    the written hom-set index. Its range witness belongs to that fibre. -/
theorem readArrow_iff (name : ArrowName Label) (result : raw.ReadArrow) :
    raw.readArrow name = some result ↔
      raw.sortNames.denotes name.origin result.origin ∧ raw.sortNames.denotes name.target result.target ∧
        name.number = result.arrow.down.val := by
  constructor
  · intro found
    unfold readArrow at found
    obtain ⟨origin, first, next⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨target, second, arrow⟩ := Option.bind_eq_some_iff.mp next
    split at arrow
    · cases Option.some.inj arrow
      exact ⟨(raw.sortNames.exact _ _).mp first, (raw.sortNames.exact _ _).mp second, rfl⟩
    · cases arrow
  · rintro ⟨first, second, index⟩
    change (raw.sortNames.lookup name.origin).bind (fun i =>
      (raw.sortNames.lookup name.target).bind (fun k =>
        if fits : name.number < raw.homCount i k then some (⟨i, k, ULift.up ⟨name.number, fits⟩⟩ : raw.ReadArrow) else none)) = some result
    rw [(raw.sortNames.exact _ _).mpr first, Option.bind_some,
      (raw.sortNames.exact _ _).mpr second, Option.bind_some]
    have fits : name.number < raw.homCount result.origin result.target := index.symm ▸ result.arrow.down.isLt
    rw [dite_eq_left fits]
    have arrow : ULift.up (⟨name.number, fits⟩ : Fin (raw.homCount result.origin result.target)) = result.arrow :=
      position_ext index
    exact congrArg some (congrArg (ReadArrow.mk result.origin result.target) arrow)

end Names

section Resolve

variable {S : DirectedStages.{m}} {Var Token Root : Type m} {count : Nat}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]
  {header : Header Label Var Token Root count}

variable (attempt : ∀ bounded formed, Option (Source (J := (raw.restore bounded).category formed) header))
  (chain : ∀ bounded formed, DiagramChain.{m,m,m,m} S ((raw.restore bounded).category formed))

structure Resolved where
  bounded : raw.InBounds
  law : (raw.restore bounded).Laws
  source : Source (J := (raw.restore bounded).category law) header
  parsed : attempt bounded law = some source
  compiled : AppendConstruction.AdaptiveSequential.Compiled (chain bounded law)
    (raw.restore bounded).sortReader (raw.restore bounded).sortEquality source.lower.body

/-- Optional resolution of printed body annotations can stop before
    the whole source is checked. Success retains the actual parsed body. -/
def compileResolved : Option (Resolved raw attempt chain) :=
  raw.form.bind fun selected =>
    (attempt selected.1.down selected.2.down).attach.bind fun parsed =>
      let table := raw.restore selected.1.down
      (parsed.val.compile (chain selected.1.down selected.2.down)
        table.sortReader table.sortEquality table.arrowEquality).map
        fun checked => ⟨selected.1.down, selected.2.down, parsed.val, parsed.property, checked⟩

theorem compileResolved_exact (bounds : raw.InBounds) (law : (raw.restore bounds).Laws)
    (source : Source (J := (raw.restore bounds).category law) header)
    (parsed : attempt bounds law = some source) :
    let table := raw.restore bounds
    raw.compileResolved attempt chain =
      (AppendConstruction.AdaptiveSequential.check source.lower.body (chain bounds law)
        table.sortReader table.sortEquality).map (fun checked => ⟨bounds, law, source, parsed, checked⟩) := by
  let table := raw.restore bounds
  have formed : raw.form = some ⟨⟨bounds⟩, ⟨law⟩⟩ := by
    unfold form
    rw [raw.rangeCheck_exact bounds, Option.bind_some]
    have laws : table.check = some ⟨law⟩ := by
      cases received : table.validate with
      | isTrue good => rw [SortTable.check, received]
      | isFalse bad => exact (bad law).elim
    change table.check.map _ = _
    rw [laws]
    rfl
  unfold compileResolved
  rw [formed, Option.bind_some]
  change (attempt bounds law).attach.bind _ = _
  rw [Option.attach_eq_some _ ⟨source, parsed⟩, Option.bind_some]
  exact congrArg (Option.map (fun checked => (⟨bounds, law, source, parsed, checked⟩ : Resolved raw attempt chain)))
    (source.compile_exact (chain bounds law) table.sortReader table.sortEquality table.arrowEquality)

theorem compileResolved_iff :
    (raw.compileResolved attempt chain).isSome ↔
      ∃ bounds : raw.InBounds, ∃ law : (raw.restore bounds).Laws,
        ∃ source, attempt bounds law = some source ∧
          (AppendConstruction.AdaptiveSequential.check source.lower.body (chain bounds law)
            (raw.restore bounds).sortReader (raw.restore bounds).sortEquality).isSome := by
  constructor
  · intro found
    let out := (raw.compileResolved attempt chain).get found
    exact ⟨out.bounded, out.law, out.source, out.parsed,
      Option.isSome_of_eq_some (AppendConstruction.AdaptiveSequential.check_replay _ out.compiled)⟩
  · rintro ⟨bounds, law, source, parsed, checked⟩
    rw [raw.compileResolved_exact attempt chain bounds law source parsed, Option.isSome_map]
    exact checked

end Resolve

end Table

namespace Example

open ConstructorCharts

private def categoryText (variant : Nat) : Table String where
  count := 2
  labels i := if i.down.val = 0 then "base" else "fibre"
  homCount _ _ := 2
  identity _ := if variant = 1 then 2 else 0
  compose _ _ _ f g := if variant = 2 then 0 else (f + g) % 2

private def unitDiagram (J : SortCategory.{0,0}) : Diagram.{0,0,0} J where
  carrier _ := {
    At _ := Unit
    restrict value _ := value
    identity _ := rfl
    compose _ _ _ := rfl
    congruent := by intros; rfl }
  arrow _ := ⟨fun value => value, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def unitChain (J : SortCategory.{0,0}) : DiagramChain DirectedStages.natural J where
  stage _ := unitDiagram J
  advance _ := ⟨fun _ => ⟨fun value => value, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def header : Header String String String String 2 where
  labels root := if root.down.val = 0 then "point" else "path"
  declarations root := .result (.literal
    (if root.down.val = 0 then "base" else "fibre") root.down.val)

private def bodyRead (variant number : Nat) (bounds : (categoryText variant).InBounds)
    (law : ((categoryText variant).restore bounds).Laws) :
    Option (Source (J := ((categoryText variant).restore bounds).category law) header) :=
  ((categoryText variant).readArrow ⟨"base", "fibre", number⟩).map fun parsed =>
    let applied : Term (J := ((categoryText variant).restore bounds).category law) header.lower.table :=
      .project parsed.origin parsed.target parsed.arrow (.call ("point", []) (fun _ _ => .var "unused"))
    { arguments := fun _ => .empty
      indexCount := 1
      indexed := fun _ => ⟨parsed.target, 0, {
        subject := ("point", [])
        observe := ⟨parsed.origin, 0, parsed.arrow, Fin.elim0⟩
        bindings := fun _ => []
        rhs := fun _ => applied }⟩
      cellCount := 1
      cells := fun _ => {
        subject := ("path", [])
        dimension := 0
        bindings := fun _ => []
        endpoint := fun _ _ => applied } }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- The full compiler checks an indexed law and both path endpoints
    using the arrow specified only by two sort names and the number 1. -/
theorem accepts_printed_nonidentity_projection :
    ((categoryText 0).compileResolved (bodyRead 0 1) (fun bounds law =>
      unitChain (((categoryText 0).restore bounds).category law))).isSome := by decide

set_option maxRecDepth 4096 in
theorem rejects_out_of_range_projection :
    (categoryText 0).compileResolved (bodyRead 0 2) (fun bounds law =>
      unitChain (((categoryText 0).restore bounds).category law)) = none := by rfl

set_option maxRecDepth 4096 in
theorem rejects_out_of_range_identity :
    (categoryText 1).compileResolved (bodyRead 1 1) (fun bounds law =>
      unitChain (((categoryText 1).restore bounds).category law)) = none := by rfl

set_option maxRecDepth 4096 in
theorem rejects_well_ranged_wrong_composition :
    (categoryText 2).rangeCheck.isSome ∧
      (categoryText 2).compileResolved (bodyRead 2 1) (fun bounds law =>
        unitChain (((categoryText 2).restore bounds).category law)) = none := by
  constructor
  · decide
  · rfl

end Example

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.NumericSortCompiler
