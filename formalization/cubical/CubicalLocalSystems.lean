import CubicalDependentPaths

namespace NatCubical.DependentVectors

open BoundSides (Covers CubeSub Dimension Profile coversB coversB_iff pullCube signed)
open CCHMGeometry (Consistent consistentB consistentB_iff)
open SimpleFunctions (ChartImage Environment SymbolicValuation Ty)

structure LocalSystemRow (ctx : LocalContext Γ d) (family : Family Γ d) where
  face : Profile d
  term : LocalTerm Γ d ctx family

/-- A stronger, decidable coherence certificate for partial systems:
    each consistent overlap has a directed equation of the actual terms. -/
def LocalSystemCoherent (rows : List (LocalSystemRow ctx family)) : Prop :=
  ∀ left ∈ rows, ∀ right ∈ rows,
    Consistent (signed (left.face ++ right.face)) → LocalDirectedConversion left.term right.term

structure LocalPartialSystem (ctx : LocalContext Γ d) (family : Family Γ d) where
  rows : List (LocalSystemRow ctx family)
  coherent : LocalSystemCoherent rows

section SystemOperations

variable {Γ : List Ty} {d e : Nat} {ctx : LocalContext Γ d} {family : Family Γ d}

def checkLocalSystemRows (rows : List (LocalSystemRow ctx family)) : Bool :=
  rows.all fun left => rows.all fun right =>
    !consistentB (signed (left.face ++ right.face)) || checkLocalDirectedConversion left.term right.term

theorem checkLocalSystemRows_iff (rows : List (LocalSystemRow ctx family)) :
    checkLocalSystemRows rows = true ↔ LocalSystemCoherent rows := by
  simp only [checkLocalSystemRows, List.all_eq_true, LocalSystemCoherent]
  constructor
  · intro checked left inLeft right inRight valid
    have passed := checked left inLeft right inRight
    rw [(consistentB_iff _).mpr valid, Bool.not_true, Bool.false_or] at passed
    exact (checkLocalDirectedConversion_iff _ _).mp passed
  · intro coherent left inLeft right inRight
    cases test : consistentB (signed (left.face ++ right.face)) with
    | false => rfl
    | true =>
      rw [Bool.not_true, Bool.false_or]
      exact (checkLocalDirectedConversion_iff _ _).mpr (coherent left inLeft right inRight ((consistentB_iff _).mp test))

/-- Check only the consistency and conversion obligations of row overlaps.
    The rows already carry their common intrinsic type. -/
def checkLocalPartialSystem (rows : List (LocalSystemRow ctx family)) : Option (LocalPartialSystem ctx family) :=
  if accepted : checkLocalSystemRows rows = true then
    some ⟨rows, (checkLocalSystemRows_iff rows).mp accepted⟩
  else none

theorem checkLocalPartialSystem_isSome_iff (rows : List (LocalSystemRow ctx family)) :
    (checkLocalPartialSystem rows).isSome = true ↔ LocalSystemCoherent rows := by
  unfold checkLocalPartialSystem
  split
  · rename_i accepted
    exact ⟨fun _ => (checkLocalSystemRows_iff rows).mp accepted, fun _ => rfl⟩
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro coherent
      exact (rejected ((checkLocalSystemRows_iff rows).mpr coherent)).elim

/-- Select the first row whose whole face is forced on this chart. -/
def LocalPartialSystem.choose (system : LocalPartialSystem ctx family) (chart : Profile d) :
    Option (LocalSystemRow ctx family) :=
  system.rows.find? (fun row => coversB chart row.face)

theorem LocalPartialSystem.choose_sound {system : LocalPartialSystem ctx family} {chart : Profile d}
    {row : LocalSystemRow ctx family} (found : system.choose chart = some row) :
    row ∈ system.rows ∧ Covers chart row.face :=
  ⟨List.mem_of_find?_eq_some found, (coversB_iff _ _).mp
    (List.find?_some (p := fun selected : LocalSystemRow ctx family => coversB chart selected.face) found)⟩

theorem LocalPartialSystem.choose_isSome_iff (system : LocalPartialSystem ctx family) (chart : Profile d) :
    (system.choose chart).isSome = true ↔ ∃ row ∈ system.rows, Covers chart row.face := by
  simp only [LocalPartialSystem.choose, ← coversB_iff, ← List.find?_isSome]

private theorem coversBoth {chart first next : Profile d} (coversFirst : Covers chart first)
    (coversNext : Covers chart next) : Covers chart (first ++ next) := by
  intro clause member
  rcases List.mem_append.mp member with left | right
  · exact coversFirst clause left
  · exact coversNext clause right

theorem LocalPartialSystem.enabled_agree {system : LocalPartialSystem ctx family} {chart : Profile d}
    (valid : Consistent (signed chart)) {first next : LocalSystemRow ctx family}
    (withinFirst : first ∈ system.rows) (withinNext : next ∈ system.rows)
    (firstEnabled : Covers chart first.face) (nextEnabled : Covers chart next.face) :
    LocalDirectedConversion first.term next.term :=
  system.coherent first withinFirst next withinNext ((coversBoth firstEnabled nextEnabled).consistent valid)

theorem LocalPartialSystem.choose_refine_agree {system : LocalPartialSystem ctx family}
    {oldChart newChart : Profile d} {old next : LocalSystemRow ctx family}
    (oldChosen : system.choose oldChart = some old) (newChosen : system.choose newChart = some next)
    (refinement : Covers newChart oldChart) (valid : Consistent (signed newChart)) :
    LocalDirectedConversion old.term next.term :=
  system.enabled_agree valid (choose_sound oldChosen).1 (choose_sound newChosen).1
    (refinement.trans (choose_sound oldChosen).2) (choose_sound newChosen).2

def LocalSystemRow.image (row : LocalSystemRow ctx family) (sub : CubeSub d e) (clause : Profile e) :
    LocalSystemRow (ctx.reindex sub) (family.reindex sub) :=
  ⟨clause, row.term.reindex sub⟩

def pullLocalSystemRows (rows : List (LocalSystemRow ctx family)) (sub : CubeSub d e) :
    List (LocalSystemRow (ctx.reindex sub) (family.reindex sub)) :=
  rows.flatMap fun row => (pullCube sub row.face).map (row.image sub)

theorem pullLocalSystemRows_member_iff {rows : List (LocalSystemRow ctx family)} {sub : CubeSub d e}
    {row : LocalSystemRow (ctx.reindex sub) (family.reindex sub)} :
    row ∈ pullLocalSystemRows rows sub ↔ ∃ old ∈ rows, ∃ clause ∈ pullCube sub old.face, old.image sub clause = row := by
  simp only [pullLocalSystemRows, List.mem_flatMap, List.mem_map]

private theorem append_image {sub : CubeSub d e} {first next : Profile d}
    {left right : Profile e} (inFirst : left ∈ pullCube sub first) (inNext : right ∈ pullCube sub next) :
    left ++ right ∈ pullCube sub (first ++ next) := by
  rw [BoundSides.pullCube_append]
  exact List.mem_flatMap.mpr ⟨left, inFirst, List.mem_map.mpr ⟨right, inNext, rfl⟩⟩

/-- Pull back the entire system. One row is retained for each clause in
    the pulled guard, with its original value reindexed only once. -/
def LocalPartialSystem.reindex (system : LocalPartialSystem ctx family) (sub : CubeSub d e) :
    LocalPartialSystem (ctx.reindex sub) (family.reindex sub) where
  rows := pullLocalSystemRows system.rows sub
  coherent := by
    intro left inLeft right inRight valid
    obtain ⟨leftOrigin, leftMember, leftClause, leftHit, rfl⟩ := pullLocalSystemRows_member_iff.mp inLeft
    obtain ⟨rightOrigin, rightMember, rightClause, rightHit, rfl⟩ := pullLocalSystemRows_member_iff.mp inRight
    exact (system.coherent leftOrigin leftMember rightOrigin rightMember
      (BoundSides.pullCube_consistent_origin sub (append_image leftHit rightHit) valid)).reindex sub

private theorem chosen_image_enabled {system : LocalPartialSystem ctx family} {source : Profile d}
    {old : LocalSystemRow ctx family} (found : system.choose source = some old)
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
    ∃ image ∈ (system.reindex sub).rows, Covers target image.face ∧ image.term = old.term.reindex sub := by
  obtain ⟨clause, pulled, covers⟩ := BoundSides.pullCube_restrict sub (LocalPartialSystem.choose_sound found).2 forced
  exact ⟨old.image sub clause, pullLocalSystemRows_member_iff.mpr
    ⟨old, (LocalPartialSystem.choose_sound found).1, clause, pulled, rfl⟩, covers, rfl⟩

theorem LocalPartialSystem.choose_reindex_isSome {system : LocalPartialSystem ctx family} {source : Profile d}
    {old : LocalSystemRow ctx family} (found : system.choose source = some old)
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
    ((system.reindex sub).choose target).isSome = true := by
  obtain ⟨image, member, covers, _⟩ := chosen_image_enabled found sub forced
  exact (choose_isSome_iff _ _).mpr ⟨image, member, covers⟩

/-- The chosen row can change after pulling back or refining a guard.
    Its value agrees with the transported old choice on the target chart. -/
theorem LocalPartialSystem.choose_reindex_agree {system : LocalPartialSystem ctx family} {source : Profile d}
    {old : LocalSystemRow ctx family} (found : system.choose source = some old)
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target)
    (valid : Consistent (signed target)) {image : LocalSystemRow (ctx.reindex sub) (family.reindex sub)}
    (chosen : (system.reindex sub).choose target = some image) :
    LocalDirectedConversion (old.term.reindex sub) image.term := by
  obtain ⟨expected, member, covers, term⟩ := chosen_image_enabled found sub forced
  rw [← term]
  exact (system.reindex sub).enabled_agree valid member (choose_sound chosen).1 covers (choose_sound chosen).2

theorem LocalPartialSystem.choose_reindex_normalForms_eq {system : LocalPartialSystem ctx family}
    {source : Profile d} {old : LocalSystemRow ctx family} (found : system.choose source = some old)
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target)
    (valid : Consistent (signed target)) {image : LocalSystemRow (ctx.reindex sub) (family.reindex sub)}
    (chosen : (system.reindex sub).choose target = some image) :
    (normalizeLocalContext (old.term.reindex sub)).result = (normalizeLocalContext image.term).result :=
  (localDirectedConversion_iff_normalForms_eq _ _).mp (choose_reindex_agree found sub forced valid chosen)

theorem LocalPartialSystem.choose_reindexed_iff (system : LocalPartialSystem ctx family) (sub : CubeSub d e)
    (chart : Profile e) :
    ((system.reindex sub).choose chart).isSome = true ↔ ∃ row ∈ system.rows, ChartImage sub row.face chart := by
  rw [choose_isSome_iff]
  constructor
  · rintro ⟨image, member, covers⟩
    obtain ⟨old, oldMember, clause, pulled, rfl⟩ := pullLocalSystemRows_member_iff.mp member
    exact ⟨old, oldMember, clause, pulled, covers⟩
  · rintro ⟨old, oldMember, clause, pulled, covers⟩
    exact ⟨old.image sub clause, pullLocalSystemRows_member_iff.mpr ⟨old, oldMember, clause, pulled, rfl⟩, covers⟩

theorem LocalPartialSystem.choose_reindex_eval_eq {system : LocalPartialSystem ctx family}
    {source : Profile d} {old : LocalSystemRow ctx family} (found : system.choose source = some old)
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target)
    (valid : Consistent (signed target)) {image : LocalSystemRow (ctx.reindex sub) (family.reindex sub)}
    (chosen : (system.reindex sub).choose target = some image)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v e Γ)
    (locals : LocalValuation numbers ordinary (ctx.reindex sub)) :
    (old.term.reindex sub).eval numbers ordinary locals = image.term.eval numbers ordinary locals := by
  obtain ⟨_, fromOld, fromImage⟩ := (localDirectedConversion_iff_join _ _).mp
    (choose_reindex_agree found sub forced valid chosen)
  exact (localContextSteps_eval_eq fromOld numbers ordinary locals).trans
    (localContextSteps_eval_eq fromImage numbers ordinary locals).symm

/-- Read the chosen field with the typed ready scheduler. An inactive
    system has no supplied term at the requested chart. -/
def LocalPartialSystem.runSelected (system : LocalPartialSystem ctx family) (chart : Profile d)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    Option (family.eval numbers ordinary) :=
  (system.choose chart).bind (fun row => runLocalFields numbers row.term ordinary locals)

theorem LocalPartialSystem.runSelected_eq {system : LocalPartialSystem ctx family} {chart : Profile d}
    {row : LocalSystemRow ctx family} (found : system.choose chart = some row)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    system.runSelected chart numbers ordinary locals = some (row.term.eval numbers ordinary locals) := by
  rw [LocalPartialSystem.runSelected, found]
  exact runLocalFields_correct numbers row.term ordinary locals

/-- Ordinary and local substitution preserve the guards and act only on
    the typed row values. -/
def LocalPartialSystem.mapTerms (system : LocalPartialSystem ctx family)
    {targetContext : LocalContext Δ d} {targetFamily : Family Δ d}
    (map : LocalTerm Γ d ctx family → LocalTerm Δ d targetContext targetFamily)
    (preserves : ∀ {first next}, LocalDirectedConversion first next → LocalDirectedConversion (map first) (map next)) :
    LocalPartialSystem targetContext targetFamily where
  rows := system.rows.map (fun row => ⟨row.face, map row.term⟩)
  coherent := by
    intro left inLeft right inRight valid
    obtain ⟨first, firstMember, rfl⟩ := List.mem_map.mp inLeft
    obtain ⟨next, nextMember, rfl⟩ := List.mem_map.mp inRight
    exact preserves (system.coherent first firstMember next nextMember valid)

theorem LocalPartialSystem.choose_mapTerms (system : LocalPartialSystem ctx family)
    {targetContext : LocalContext Δ d} {targetFamily : Family Δ d}
    (map : LocalTerm Γ d ctx family → LocalTerm Δ d targetContext targetFamily)
    (preserves : ∀ {first next}, LocalDirectedConversion first next → LocalDirectedConversion (map first) (map next))
    (chart : Profile d) :
    (system.mapTerms map preserves).choose chart = (system.choose chart).map (fun row => ⟨row.face, map row.term⟩) := by
  simp only [choose, mapTerms, List.find?_map]
  rfl

def LocalPartialSystem.substOrdinary (system : LocalPartialSystem ctx family) (env : Environment Γ Δ d) :
    LocalPartialSystem (ctx.subst env) (family.subst env) :=
  system.mapTerms (fun term => term.substOrdinary env) (fun same => same.substOrdinary env)

def LocalPartialSystem.substLocals (system : LocalPartialSystem ctx family) {target : LocalContext Γ d}
    (values : LocalAssignment ctx target) : LocalPartialSystem target family :=
  system.mapTerms (fun term => term.substLocals values) (fun same => same.substLocals values)

theorem LocalPartialSystem.choose_substOrdinary (system : LocalPartialSystem ctx family) (env : Environment Γ Δ d)
    (chart : Profile d) :
    (system.substOrdinary env).choose chart =
      (system.choose chart).map (fun row => ⟨row.face, row.term.substOrdinary env⟩) :=
  system.choose_mapTerms (fun term => term.substOrdinary env) (fun same => same.substOrdinary env) chart

theorem LocalPartialSystem.choose_substLocals (system : LocalPartialSystem ctx family) {target : LocalContext Γ d}
    (values : LocalAssignment ctx target) (chart : Profile d) :
    (system.substLocals values).choose chart =
      (system.choose chart).map (fun row => ⟨row.face, row.term.substLocals values⟩) :=
  system.choose_mapTerms (fun term => term.substLocals values) (fun same => same.substLocals values) chart

end SystemOperations

/-- Apply all the lines of a partial system at the same signed dimension. -/
def LocalPartialSystem.applyPathArgument {ctx : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    (system : LocalPartialSystem ctx family) (argument : Dimension d) :
    LocalPartialSystem (ctx.reindex (pathArgument argument)) (family.reindex (pathArgument argument)) :=
  system.reindex (pathArgument argument)

namespace Examples

private def lineHypotheses : LocalContext [] 2 := [.base .nat, .base .nat]

private def signedRows : List (LocalSystemRow lineHypotheses (.base .nat)) :=
  [⟨[(0, false)], .var .here⟩, ⟨[(0, true)], .var (.there .here)⟩]

private def conflictingRows : List (LocalSystemRow lineHypotheses (.base .nat)) :=
  [⟨[(0, false)], .var .here⟩, ⟨[(0, false)], .var (.there .here)⟩]

private def identity : LocalTerm [] 2 lineHypotheses (.piNat (.base .nat)) :=
  .lam (.inherited (.base (.var .here)))

private def overlappingRows : List (LocalSystemRow lineHypotheses (.base .nat)) :=
  [⟨[(0, false)], identity.app natZero⟩, ⟨[], .inherited (.base natZero)⟩]

#guard (checkLocalPartialSystem overlappingRows).isSome

private def noOrdinary : SymbolicValuation 0 1 [] := fun {_} name => nomatch name

private def actualLocals : LocalValuation Fin.elim0 noOrdinary
    ([.base .nat, .base .nat] : LocalContext [] 1) := fun {_} name =>
  match name with
  | .here => ⟨.zero, .zero⟩
  | .there .here => ⟨.succ .zero, .succ .zero⟩
  | .there (.there old) => nomatch old

private def selectedValue (chart : Profile 1) : Option Nat := do
  let checked ← checkLocalPartialSystem signedRows
  let applied := checked.applyPathArgument (.literal 0 false)
  let value ← applied.runSelected chart Fin.elim0 noOrdinary actualLocals
  return BoundSides.readNat Fin.elim0 value.code

#guard (checkLocalPartialSystem signedRows).isSome
#guard !(checkLocalPartialSystem conflictingRows).isSome
#guard selectedValue [(0, true)] == some 0
#guard selectedValue [(0, false)] == some 1
#guard (selectedValue []).isNone

end Examples

end NatCubical.DependentVectors
