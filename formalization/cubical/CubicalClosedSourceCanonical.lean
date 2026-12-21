import CubicalOpenSourceReadbackPull
import CubicalVertexLabelPiKernel

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)

variable {Γ : List Family} {family : Family} {d e : Nat}

private theorem present_map (value : Option A) (f : A → B) (ready : value.isSome = true) :
    (value.map f).isSome = true := by
  rw [Option.isSome_map]
  exact ready

private theorem present_bind (value : Option A) (f : A → Option B) (ready : value.isSome = true)
    (continuation : ∀ a, (f a).isSome = true) : (value.bind f).isSome = true := by
  obtain ⟨a, exactValue⟩ := Option.isSome_iff_exists.mp ready
  rw [exactValue, Option.bind_some]
  exact continuation a

def PartialEnvironment.Total (available : PartialEnvironment Γ d) : Prop :=
  ∀ {family} (name : Variable Γ family), (available name).isSome = true

theorem PartialEnvironment.Total.extend {available : PartialEnvironment Γ d}
    (total : PartialEnvironment.Total available) (value : Expr family d) :
    PartialEnvironment.Total (available.extend value) := by
  intro family name
  cases name with
  | here => rfl
  | there previous => exact total previous

theorem PartialEnvironment.Total.reindex {available : PartialEnvironment Γ d}
    (total : PartialEnvironment.Total available) (sub : CubeSub d e) :
    PartialEnvironment.Total (available.reindex sub) :=
  fun {_} name => present_map _ _ (total name)

mutual

/-- Selection succeeds whenever every free ordinary slot is available.
A local cut extends the total partial environment by its selected argument. -/
theorem OpenExpr.selectClosed_total : {Γ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → {available : PartialEnvironment Γ d} →
    PartialEnvironment.Total available → (term.selectClosed available).isSome = true
  | _, _, _, .closed _, _, _ => rfl
  | _, _, _, .var name, _, total => total name
  | _, _, _, .unary _ child, _, total => present_map _ _ (child.selectClosed_total total)
  | _, _, _, .binary _ left right, _, total =>
    present_bind _ _ (left.selectClosed_total total) (fun _ => present_map _ _ (right.selectClosed_total total))
  | _, _, _, .compose _ cap sides, _, total =>
    present_bind _ _ (cap.selectClosed_total total) (fun _ => present_map _ _ (sides.selectClosed_total total))
  | _, _, _, .system _ branches, _, total => present_map _ _ (branches.selectClosed_total total)
  | _, _, _, .cut argument body, _, total =>
    present_bind _ _ (argument.selectClosed_total total)
      (fun selected => present_map _ _ (body.selectClosed_total (PartialEnvironment.Total.extend total selected)))

theorem OpenLines.selectClosed_total : {Γ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → {available : PartialEnvironment Γ d} →
    PartialEnvironment.Total available → (lines.selectClosed available).isSome = true
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons _ body rest, _, total =>
    present_bind _ _ (body.selectClosed_total (PartialEnvironment.Total.reindex total CubeSub.weaken))
      (fun _ => present_map _ _ (rest.selectClosed_total total))

theorem OpenPoints.selectClosed_total : {Γ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → {available : PartialEnvironment Γ d} →
    PartialEnvironment.Total available → (points.selectClosed available).isSome = true
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons _ body rest, _, total =>
    present_bind _ _ (body.selectClosed_total total) (fun _ => present_map _ _ (rest.selectClosed_total total))

end

def emptyEnvironment : Environment [] d := fun {_} name => nomatch name

private theorem emptyEnvironment_reindex (probe : CubeSub d e) :
    (Environment.reindex (emptyEnvironment (d := d)) probe : Environment [] e) =
      (emptyEnvironment : Environment [] e) := by
  funext source name
  nomatch name

/-- An empty ordinary context can still have arbitrary signed
dimensions. Selection retains the entire checked expression in that cube. -/
theorem OpenExpr.closedRead_empty (term : OpenExpr [] family d) :
    term.closedRead = term.inferAt emptyEnvironment CubeSub.identity := by
  have total : PartialEnvironment.Total (PartialEnvironment.empty (Γ := []) (d := d)) :=
    fun {_} name => nomatch name
  obtain ⟨selected, found⟩ := Option.isSome_iff_exists.mp (term.selectClosed_total total)
  unfold OpenExpr.closedRead OpenExpr.readUnder OpenExpr.inferAt
  rw [found, Option.bind_some, OpenExpr.selectClosed_exact found emptyEnvironment]

theorem OpenExpr.Same.acceptance {first next : OpenExpr Γ family d} (same : first.Same next)
    (env : Environment Γ d) (probe : CubeSub d e) :
    (first.inferAt env probe).isSome = (next.inferAt env probe).isSome := by
  simpa only [Option.isSome_map] using congrArg Option.isSome (same.observe env probe)

private theorem readSize_zero_atom (term : OpenExpr [] family d) (zero : term.readSize = 0) :
    ∃ code, term = .closed (.ordinary (.given code)) := by
  cases term with
  | var name => nomatch name
  | closed expression =>
    cases expression with
    | ordinary program =>
      cases program with
      | given code => exact ⟨code, rfl⟩
      | _ => simp [OpenExpr.readSize] at zero
    | _ => simp [OpenExpr.readSize] at zero
  | _ => simp [OpenExpr.readSize] at zero

theorem OpenExpr.computationTerminal_atom (term : OpenExpr [] family d)
    (terminal : term.computationTerminal)
    (accepted : (term.inferAt emptyEnvironment CubeSub.identity).isSome = true) :
    ∃ code, term = .closed (.ordinary (.given code)) := by
  have someCode : term.closedRead.isSome = true := term.closedRead_empty ▸ accepted
  obtain ⟨code, read⟩ := Option.isSome_iff_exists.mp someCode
  cases size : term.readSize with
  | zero => exact readSize_zero_atom term size
  | succ n =>
    have positive : 0 < term.readSize := size.symm ▸ Nat.zero_lt_succ n
    exact (terminal _ (.inr (.principal term positive read))).elim

private def atomCode : OpenExpr [] family d → Option (family.Code d)
  | .closed (.ordinary (.given code)) => some code
  | _ => none

private theorem normal_atom (term : OpenExpr [] family d)
    (accepted : (term.inferAt emptyEnvironment CubeSub.identity).isSome = true) :
    ∃ code, term.normalizeComputations.normal = .closed (.ordinary (.given code)) := by
  let result := term.normalizeComputations
  exact result.normal.computationTerminal_atom result.terminal
    ((result.sound.acceptance emptyEnvironment CubeSub.identity).symm.trans accepted)

private theorem normal_atom_present (term : OpenExpr [] family d)
    (accepted : (term.inferAt emptyEnvironment CubeSub.identity).isSome = true) :
    (atomCode term.normalizeComputations.normal).isSome = true := by
  obtain ⟨code, found⟩ := normal_atom term accepted
  rw [found]
  rfl

/-- Read the literal normal atom returned by the contextual normalizer
of an accepted dimension-only source. -/
def OpenExpr.normalCode (term : OpenExpr [] family d)
    (accepted : (term.inferAt emptyEnvironment CubeSub.identity).isSome = true) : family.Code d :=
  (atomCode term.normalizeComputations.normal).get (normal_atom_present term accepted)

theorem OpenExpr.normalCode_exact (term : OpenExpr [] family d)
    (accepted : (term.inferAt emptyEnvironment CubeSub.identity).isSome = true) :
    term.normalizeComputations.normal = .closed (.ordinary (.given (term.normalCode accepted))) := by
  obtain ⟨code, found⟩ := normal_atom term accepted
  have extracted : atomCode term.normalizeComputations.normal = some (term.normalCode accepted) :=
    (Option.some_get (normal_atom_present term accepted)).symm
  rw [found] at extracted
  have equality : code = term.normalCode accepted := Option.some.inj extracted
  rw [← equality]
  exact found

theorem OpenExpr.normalCode_sound (term : OpenExpr [] family d)
    (accepted : (term.inferAt emptyEnvironment CubeSub.identity).isSome = true) :
    term.Same (.closed (.ordinary (.given (term.normalCode accepted)))) := by
  have same := term.normalizeComputations.sound
  rwa [term.normalCode_exact accepted] at same

/-- A family's source codes are faithful at a cube when actual equality
of their members implies literal code equality there. -/
def FaithfulCodes (family : Family) (d : Nat) : Prop :=
  ∀ {a b : family.Code d}, family.codes.denote a = family.codes.denote b → a = b

private theorem atom_at_identity (code : family.Code d) :
    (((OpenExpr.closed (.ordinary (.given code)) : OpenExpr [] family d).inferAt
      emptyEnvironment CubeSub.identity).map family.codes.denote) = some (family.codes.denote code) := by
  change some (family.codes.denote (family.codes.rename code CubeSub.identity)) = some (family.codes.denote code)
  rw [family.codes.rename_denote, family.type.family.total.identity]

private theorem atom_denote_equal {a b : family.Code d}
    (same : OpenExpr.Same (.closed (Γ := []) (.ordinary (.given a)))
      (.closed (.ordinary (.given b)))) :
    family.codes.denote a = family.codes.denote b := by
  have compared := same.observe emptyEnvironment CubeSub.identity
  rw [atom_at_identity, atom_at_identity] at compared
  exact Option.some.inj compared

private theorem atoms_agree {a b : family.Code d} (same : family.codes.denote a = family.codes.denote b) :
    OpenExpr.Same (.closed (Γ := []) (.ordinary (.given a))) (.closed (.ordinary (.given b))) := by
  apply OpenExpr.Same.of_observe
  intro env e probe
  change some (family.codes.denote (family.codes.rename a probe)) =
    some (family.codes.denote (family.codes.rename b probe))
  rw [family.codes.rename_denote, family.codes.rename_denote, same]

theorem OpenExpr.normalCode_at_probe (term : OpenExpr [] family d)
    (accepted : (term.inferAt emptyEnvironment CubeSub.identity).isSome = true)
    (probe : CubeSub d e) (faithful : FaithfulCodes family e) :
    term.inferAt emptyEnvironment probe = some (family.codes.rename (term.normalCode accepted) probe) := by
  have same := (term.normalCode_sound accepted).observe emptyEnvironment probe
  change (term.inferAt emptyEnvironment probe).map family.codes.denote =
    some (family.codes.denote (family.codes.rename (term.normalCode accepted) probe)) at same
  obtain ⟨code, found, member⟩ := Option.map_eq_some_iff.mp same
  exact found.trans (congrArg some (faithful member))

/-- Faithful code readback computes the literal restriction of a
normal atom, irrespective of where the enclosing source was normalized. -/
theorem OpenExpr.normalCode_reindex (term : OpenExpr [] family d)
    (accepted : (term.inferAt emptyEnvironment CubeSub.identity).isSome = true)
    (probe : CubeSub d e) (faithful : FaithfulCodes family e)
    (pulled : ((term.reindex probe).inferAt emptyEnvironment CubeSub.identity).isSome = true) :
    (term.reindex probe).normalCode pulled = family.codes.rename (term.normalCode accepted) probe := by
  have staged := term.inferAt_after_reindex emptyEnvironment probe CubeSub.identity
  rw [emptyEnvironment_reindex probe, cube_right_identity] at staged
  have output := ((term.reindex probe).normalCode_sound pulled).observe emptyEnvironment CubeSub.identity
  rw [atom_at_identity, staged, term.normalCode_at_probe accepted probe faithful, Option.map_some] at output
  exact faithful (Option.some.inj output).symm

theorem OpenExpr.normalMember_eq_iff (first next : OpenExpr [] family d)
    (firstReady : (first.inferAt emptyEnvironment CubeSub.identity).isSome = true)
    (nextReady : (next.inferAt emptyEnvironment CubeSub.identity).isSome = true) :
    family.codes.denote (first.normalCode firstReady) = family.codes.denote (next.normalCode nextReady) ↔
      first.Same next := by
  constructor
  · intro same
    have literals := atoms_agree same
    apply OpenExpr.Same.of_observe
    intro env e probe
    have a := (first.normalCode_sound firstReady).observe env probe
    have b := (next.normalCode_sound nextReady).observe env probe
    exact a.trans ((literals.observe env probe).trans b.symm)
  · intro same
    apply atom_denote_equal
    apply OpenExpr.Same.of_observe
    intro env e probe
    exact ((first.normalCode_sound firstReady).observe env probe).symm.trans
      ((same.observe env probe).trans ((next.normalCode_sound nextReady).observe env probe))

theorem OpenExpr.normalCode_eq_iff (first next : OpenExpr [] family d)
    (faithful : FaithfulCodes family d)
    (firstReady : (first.inferAt emptyEnvironment CubeSub.identity).isSome = true)
    (nextReady : (next.inferAt emptyEnvironment CubeSub.identity).isSome = true) :
    first.normalCode firstReady = next.normalCode nextReady ↔ first.Same next :=
  ⟨fun equal => (first.normalMember_eq_iff next firstReady nextReady).mp (congrArg family.codes.denote equal),
    fun same => faithful ((first.normalMember_eq_iff next firstReady nextReady).mpr same)⟩

/-- The family's native code test decides all signed observations
of two generically accepted dimension-only expressions. -/
def OpenExpr.compareAccepted (first next : OpenExpr [] family d)
    (firstReady : (first.inferAt emptyEnvironment CubeSub.identity).isSome = true)
    (nextReady : (next.inferAt emptyEnvironment CubeSub.identity).isSome = true) : Bool :=
  family.codes.equal (first.normalCode firstReady) (next.normalCode nextReady)

theorem OpenExpr.compareAccepted_iff (first next : OpenExpr [] family d)
    (firstReady : (first.inferAt emptyEnvironment CubeSub.identity).isSome = true)
    (nextReady : (next.inferAt emptyEnvironment CubeSub.identity).isSome = true) :
    first.compareAccepted next firstReady nextReady = true ↔ first.Same next :=
  (family.codes.equal_iff _ _).trans (first.normalMember_eq_iff next firstReady nextReady)

theorem OpenExpr.Same.join_empty {first next : OpenExpr [] family d} (same : first.Same next)
    (faithful : FaithfulCodes family d)
    (accepted : (first.inferAt emptyEnvironment CubeSub.identity).isSome = true) :
    ∃ common, SourceComputationSteps first common ∧ SourceComputationSteps next common := by
  have nextReady := (same.acceptance emptyEnvironment CubeSub.identity).symm.trans accepted
  let firstNormal := first.normalizeComputations
  let nextNormal := next.normalizeComputations
  have literal := (first.normalCode_eq_iff next faithful accepted nextReady).mpr same
  have equal : firstNormal.normal = nextNormal.normal := by
    change first.normalizeComputations.normal = next.normalizeComputations.normal
    rw [first.normalCode_exact accepted, next.normalCode_exact nextReady, literal]
  exact ⟨firstNormal.normal, firstNormal.path, equal.symm ▸ nextNormal.path⟩

theorem sourceComputation_confluent_empty {term left right : OpenExpr [] family d}
    (faithful : FaithfulCodes family d)
    (ready : (term.inferAt emptyEnvironment CubeSub.identity).isSome = true)
    (toLeft : SourceComputationSteps term left) (toRight : SourceComputationSteps term right) :
    ∃ common, SourceComputationSteps left common ∧ SourceComputationSteps right common := by
  have first := sourceComputationSteps_sound toLeft
  have next := sourceComputationSteps_sound toRight
  have same : left.Same right := OpenExpr.Same.of_observe (fun env {_} probe =>
    (first.observe env probe).symm.trans (next.observe env probe))
  exact same.join_empty faithful ((first.acceptance emptyEnvironment CubeSub.identity).symm.trans ready)

/-- Reindex the endpoints of an arbitrary combined path. In an accepted
dimension-only source, the endpoints still reduce to a common literal
atom whenever the target codes are faithful. -/
theorem SourceComputationSteps.reindex_join_empty {first next : OpenExpr [] family d}
    (path : SourceComputationSteps first next)
    (accepted : (first.inferAt emptyEnvironment CubeSub.identity).isSome = true)
    (probe : CubeSub d e) (faithful : FaithfulCodes family e) :
    ∃ common, SourceComputationSteps (first.reindex probe) common ∧
      SourceComputationSteps (next.reindex probe) common := by
  have checked := first.normalCode_at_probe accepted probe faithful
  have staged := first.inferAt_after_reindex emptyEnvironment probe CubeSub.identity
  rw [emptyEnvironment_reindex probe, cube_right_identity, checked] at staged
  have pulled : ((first.reindex probe).inferAt emptyEnvironment CubeSub.identity).isSome = true := by
    simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome staged
  exact (SourceComputationSteps.reindex_readback_sound path probe).join_empty faithful pulled

namespace ClosedCanonicalExample

open ComposedKanInference.Example (discreteFamily)

private abbrev scalar := discreteFamily Nat

private def box : OpenExpr [] scalar 1 :=
  .compose () (.closed (.ordinary (.given 7))) (.cons (.literal 0 true) (.closed (.ordinary (.given 7))) .nil)

private def cut : OpenExpr [] scalar 1 := box.cut (.var .here)
private def atom : OpenExpr [] scalar 1 := .closed (.ordinary (.given 7))

theorem faithful (d : Nat) : FaithfulCodes scalar d := by
  intro a b same
  exact congrArg (fun value : scalar.At d => value.2) same

#guard (cut.normalCode (by decide) : Nat) == 7
#guard (box.normalCode (by decide) : Nat) == (atom.normalCode (by decide) : Nat)
#guard box.compareAccepted atom (by decide) (by decide)

theorem box_and_atom_normal_codes_agree : box.normalCode (by decide) = atom.normalCode (by decide) :=
  (box.normalCode_eq_iff atom (faithful 1) (by decide) (by decide)).mpr (box.closedRead_sound rfl)

end ClosedCanonicalExample

namespace VertexCanonicalExample

open VertexLabelKernel (Vertex)
open VertexLabelPiKernel (domainFamily)

/-- Literal confluence also applies to the dimension-dependent vertex
labels used as domains of the checked dependent product. -/
theorem faithful (d : Nat) : FaithfulCodes (domainFamily Bool) d := by
  intro a b equal
  exact congrArg (fun value : (domainFamily Bool).At d => value.2) equal

/-- Dependent function tables are faithful because the checked Pi
readback recovers every table from its actual section. -/
theorem faithfulProduct {a : Type} {b : a → Type} [DecidableEq a] [BEq a] [LawfulBEq a]
    [BEq (Sigma b)] [LawfulBEq (Sigma b)] [BEq ((x : a) → b x)] [LawfulBEq ((x : a) → b x)]
    (default : (x : a) → b x) (d : Nat) :
    FaithfulCodes (VertexLabelPiKernel.presentation default).functionFamily d := by
  intro first next equal
  change VertexLabelPiKernel.denote first = VertexLabelPiKernel.denote next at equal
  exact (VertexLabelPiKernel.read_denote first).symm.trans
    ((congrArg VertexLabelPiKernel.read equal).trans (VertexLabelPiKernel.read_denote next))

private noncomputable def axis : OpenExpr [] (domainFamily Bool) 1 :=
  .closed (.ordinary (.given (fun (v : Vertex 1) => v 0)))

private def reverse : CubeSub 1 1 := fun name => .literal name false

theorem reverse_axis_readback :
    (axis.reindex reverse).normalCode (by decide) =
      (domainFamily Bool).codes.rename (axis.normalCode (by decide)) reverse :=
  axis.normalCode_reindex (by decide) reverse (faithful 1) (by decide)

end VertexCanonicalExample

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
