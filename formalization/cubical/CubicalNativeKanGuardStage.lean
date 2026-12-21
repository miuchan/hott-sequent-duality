import CubicalNativeCoveringKanBaseChange

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.KanGuardStage

open BoundSides (Dimension)
open CutBoundary (FullWall)
open ExtendedHeadDecision (KanHead)
open Lexical (SubstitutionContext)
open NestedKanFull (Chain)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 1400000

section Geometry

variable {ctx : SubstitutionContext} {width : Nat}
  (guards : Fin width → Dimension ctx.source.dimensionCount)

abbrev Covered := ∀ {d} (point : ctx.new.At d), ∃ i, (CoveringKan.region ctx guards i).holds point

abbrev Full (index : Fin width) := FullWall (MixedKanFull.movedGuard ctx (guards index))

private def someActive {d : Nat} (point : ctx.new.At d) : Bool :=
  (List.ofFn fun i => (MixedKanFull.movedGuard ctx (guards i)).interpret.test.exposed point).any id

private theorem someActive_exact {d : Nat} (point : ctx.new.At d) :
    someActive guards point = true ↔ ∃ i, (CoveringKan.region ctx guards i).holds point := by
  rw [someActive, List.any_eq_true]
  constructor
  · rintro ⟨value, member, passed⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact ⟨i, ((MixedKanFull.movedGuard ctx (guards i)).interpret.test.exposed_iff point).mp passed⟩
  · rintro ⟨i, active⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩,
      ((MixedKanFull.movedGuard ctx (guards i)).interpret.test.exposed_iff point).mpr active⟩

/-- A negative result retains an actual generalized generator at which
each guard of this original written composition fails. -/
structure Uncovered (basis : FiniteGenerators ctx.new) where
  site : Sigma ctx.new.At
  listed : site ∈ basis.sites
  inactive : ∀ i, ¬ (CoveringKan.region ctx guards i).holds site.2

theorem Uncovered.noCover {basis : FiniteGenerators ctx.new} (missing : Uncovered guards basis) : ¬ Covered guards := by
  intro covered
  obtain ⟨i, on⟩ := covered missing.site.2
  exact missing.inactive i on

theorem Uncovered.noFull {basis : FiniteGenerators ctx.new} (missing : Uncovered guards basis) :
    ∀ i, ¬ Full guards i :=
  fun i total => missing.inactive i (total missing.site.2)

private theorem coverTest_is_all (basis : FiniteGenerators ctx.new) :
    SystemReceipts.coverTest basis ctx.target (fun i => (guards i).subst ctx.written.dimension) =
      basis.sites.all (fun site => someActive guards site.2) :=
  rfl

/-- If the finite union test fails, search that same finite list for the
first failing site and retain all its exact signed failures. -/
def firstUncovered (basis : FiniteGenerators ctx.new)
    (failed : SystemReceipts.coverTest basis ctx.target (fun i => (guards i).subst ctx.written.dimension) = false) :
    Uncovered guards basis :=
  match selected : basis.sites.find? (fun site => !(someActive guards site.2)) with
  | some site =>
    ⟨site, List.mem_of_find?_eq_some selected, fun i on => by
      have accepted := List.find?_some selected
      have active := (someActive_exact guards site.2).mpr ⟨i, on⟩
      rw [active] at accepted
      contradiction⟩
  | none => False.elim (by
      have all : basis.sites.all (fun site => someActive guards site.2) = true :=
        List.all_eq_true.mpr fun site member => by
          cases read : someActive guards site.2 with
          | true => rfl
          | false => exact ((List.find?_eq_none.mp selected) site member (by rw [read]; decide)).elim
      rw [coverTest_is_all, all] at failed
      contradiction)

inductive Decision (basis : FiniteGenerators ctx.new) where
  | full (index : Fin width) (checked : Full guards index)
  | cover (checked : CoveringKan.JointCover ctx guards)
  | uncovered (missing : Uncovered guards basis)

/-- Full walls take priority. If every wall is partial, the finite union
test certifies either a proper cover or an actual missing generator. -/
def decide (basis : FiniteGenerators ctx.new) : Decision guards basis :=
  match MixedKanFull.decide ctx guards (.finite basis) with
  | .full i full => .full i full
  | .none noFull =>
    if passed : SystemReceipts.coverTest basis ctx.target (fun i => (guards i).subst ctx.written.dimension) = true then
      .cover ⟨(SystemReceipts.coverTest_exact basis ctx.target _).mp passed, noFull⟩
    else .uncovered (firstUncovered guards basis (Bool.eq_false_iff.mpr passed))

end Geometry

section Contractions

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer} {width : Nat}
  {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
  {cap : Source .synth ctx.n ctx.source.dimensionCount}
  {guards : Fin width → Dimension ctx.source.dimensionCount}
  {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}

/-- The two contractions for this same checked source table. Their
source is its exact cut-pushed native proof. -/
inductive Contraction (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    NativeCutProof ctx.target → Prop
  | full (index : Fin width) (checked : Full guards index) :
      Contraction chain head (NestedKanFull.wallReduct chain head index checked)
  | cover (checked : Covered guards) :
      Contraction chain head (CoveringKan.assembled chain head checked)

namespace Contraction

variable {chain : Chain ctx} {head : KanHead host recognizer ctx.sourceDecls family cap guards walls}
  {target : NativeCutProof ctx.target}

theorem native (found : Contraction chain head target) :
    NestedKanFull.Root (NestedKanFull.pushed chain head) target ∨
      CoveringKan.Root (NestedKanFull.pushed chain head) target := by
  cases found with
  | full index full => exact .inl (.pushed chain head index full)
  | cover cover => exact .inr (.pushed chain head cover)

theorem reads (found : Contraction chain head target) :
    (NestedKanFull.pushed chain head).inferredMember = target.inferredMember :=
  found.native.elim NestedKanFull.Root.reads CoveringKan.Root.reads

theorem decreases (found : Contraction chain head target) :
    sizeOf target.proof.tree < sizeOf (NestedKanFull.pushed chain head).proof.tree := by
  rcases found.native with full | cover
  · exact (NestedKanFull.roots.compatible full full.reads).decreases_tree NestedKanFull.decreasesTree
  · exact (CoveringKan.roots.compatible cover cover.reads).decreases_tree CoveringKan.decreasesTree

theorem originalConversion (found : Contraction chain head target) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (NestedKanFull.pushed chain head) target :=
  found.native.elim NestedKanFull.Root.replays CoveringKan.Root.replays

theorem no_contraction {basis : FiniteGenerators ctx.new} (missing : Uncovered guards basis) :
    ∀ target, ¬ Contraction chain head target := by
  intro target found
  cases found with
  | full index full => exact Uncovered.noFull guards missing index full
  | cover cover => exact Uncovered.noCover guards missing cover

end Contraction

/-- The actual typed Kan source and a decision for its transformed table.
The index keeps the literal mixed-cut syntax and its original cap and walls. -/
inductive Packet (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1 where
  | checked {ctx : SubstitutionContext} (chain : Chain ctx) {width : Nat}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
      {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → Dimension ctx.source.dimensionCount}
      {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
      (basis : FiniteGenerators ctx.new) :
      Packet host recognizer (NestedKanFull.written chain family cap guards walls)

def prefer (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    {basis : FiniteGenerators ctx.new} (choice : Decision guards basis) :
    Option {next // Contraction chain head next} :=
  match choice with
  | .full index full => some ⟨_, .full index full⟩
  | .cover cover => some ⟨_, .cover cover.covers⟩
  | .uncovered _ => none

theorem prefer_iff (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    {basis : FiniteGenerators ctx.new} (choice : Decision guards basis) :
    (prefer chain head choice).isSome = true ↔ Covered guards := by
  cases choice with
  | full index full =>
    exact ⟨fun _ => by intro d point; exact ⟨index, full point⟩, fun _ => rfl⟩
  | cover cover => exact ⟨fun _ => cover.covers, fun _ => rfl⟩
  | uncovered missing => exact ⟨fun no => by contradiction, fun covers => (Uncovered.noCover guards missing covers).elim⟩

theorem prefer_none_iff (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    {basis : FiniteGenerators ctx.new} (choice : Decision guards basis) :
    prefer chain head choice = none ↔ ∀ target, ¬ Contraction chain head target := by
  cases choice with
  | full index full =>
    exact ⟨fun impossible => by contradiction, fun absent => (absent _ (.full index full)).elim⟩
  | cover cover =>
    exact ⟨fun impossible => by contradiction, fun absent => (absent _ (.cover cover.covers)).elim⟩
  | uncovered missing => exact ⟨fun _ => Contraction.no_contraction missing, fun _ => rfl⟩

end Contractions

section SourceReader

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode}

private noncomputable def checkCut (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {ctx : SubstitutionContext} (chain : Chain ctx) (term : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (Packet host recognizer (chain.applyWritten (.raw term))) :=
  match term with
  | .compose family cap guards walls =>
    match bases ctx.target with
    | none => none
    | some basis =>
      (KanHead.check host recognizer ctx.sourceDecls family cap guards walls).map (.checked chain · basis)
  | _ => none

/-- Recheck the original Kan head on the literal chain before inspecting
its signed guards. A returned negative packet is still a checked source. -/
noncomputable def readWritten (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    (source : Written scope decls goal) : Option (Packet host recognizer source) :=
  (WrittenCutSpine.read source).bind fun
  | .raw _ => none
  | .cuts chain body => checkCut host recognizer bases chain body

theorem readWritten_exact (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {ctx : SubstitutionContext} (chain : Chain ctx) {width : Nat}
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (basis : FiniteGenerators ctx.new) (available : bases ctx.target = some basis) :
    readWritten host recognizer bases (NestedKanFull.written chain family cap guards walls) =
      some (.checked chain head basis) := by
  unfold readWritten NestedKanFull.written
  rw [WrittenCutSpine.read_chain]
  simp only [Option.bind_some, checkCut, available, KanHead.check_complete head]
  rfl

end SourceReader

namespace Packet

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode} {host : Host} {recognizer : Recognizer}
  {source : Written scope decls goal}

def initial : Packet host recognizer source → NativeCutProof scope
  | .checked chain head _ => NestedKanFull.compiled chain head

def ready : Packet host recognizer source → NativeCutProof scope
  | .checked chain head _ => NestedKanFull.pushed chain head

def Move : Packet host recognizer source → NativeCutProof scope → Prop
  | .checked chain head _, target => Contraction chain head target

def Missing : Packet host recognizer source → Type
  | .checked (guards := guards) _ _ basis => Uncovered guards basis

def HasCover : Packet host recognizer source → Prop
  | .checked (guards := guards) _ _ _ => Covered guards

/-- The chosen three-way answer of the checked source table, including
the exact selected wall index in the full-wall case. -/
def GuardResult : Packet host recognizer source → Type
  | .checked (guards := guards) _ _ basis => Decision guards basis

def classify : (packet : Packet host recognizer source) → packet.GuardResult
  | .checked (guards := guards) _ _ basis => decide guards basis

def inspect : (packet : Packet host recognizer source) → Sum {next // packet.Move next} packet.Missing
  | .checked (guards := guards) chain head basis =>
    match decide guards basis with
    | .full index full => .inl ⟨_, Contraction.full index full⟩
    | .cover cover => .inl ⟨_, Contraction.cover cover.covers⟩
    | .uncovered missing => .inr missing

def reduce (packet : Packet host recognizer source) : Option {next // packet.Move next} :=
  match packet.inspect with
  | .inl witness => some witness
  | .inr _ => none

def missing (packet : Packet host recognizer source) : Option packet.Missing :=
  match packet.inspect with
  | .inl _ => none
  | .inr witness => some witness

private theorem reduce_prefer {ctx : SubstitutionContext} (chain : Chain ctx) {width : Nat}
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (basis : FiniteGenerators ctx.new) :
    (Packet.checked chain head basis).reduce = prefer chain head (decide guards basis) := by
  simp only [reduce, inspect]
  cases decide guards basis <;> rfl

theorem reduce_iff (packet : Packet host recognizer source) :
    packet.reduce.isSome = true ↔ packet.HasCover := by
  cases packet with
  | checked chain head basis =>
    rw [reduce_prefer]
    exact prefer_iff chain head (decide _ basis)

theorem reduce_none_iff (packet : Packet host recognizer source) :
    packet.reduce = none ↔ ∀ next, ¬ packet.Move next := by
  cases packet with
  | checked chain head basis =>
    rw [reduce_prefer]
    exact prefer_none_iff chain head (decide _ basis)

theorem missing_noMove (packet : Packet host recognizer source) (found : packet.Missing) :
    ∀ next, ¬ packet.Move next := by
  cases packet with | checked _ _ _ => exact Contraction.no_contraction found

theorem missing_iff (packet : Packet host recognizer source) :
    packet.missing.isSome = true ↔ ∀ next, ¬ packet.Move next := by
  unfold missing
  cases inspected : packet.inspect with
  | inl chosen =>
    exact ⟨fun impossible => by contradiction, fun denied => (denied chosen.val chosen.property).elim⟩
  | inr absent => exact ⟨fun _ => packet.missing_noMove absent, fun _ => rfl⟩

theorem missing_noCover (packet : Packet host recognizer source) (found : packet.Missing) :
    ¬ packet.HasCover := by
  cases packet with
  | @checked ctx chain width family cap guards walls head basis =>
    exact Uncovered.noCover guards found

theorem compiles (packet : Packet host recognizer source) :
    NativeTerms.compile host recognizer source = some packet.initial := by
  cases packet with | checked chain head _ => exact NestedKanFull.compiles chain head

theorem prepares (packet : Packet host recognizer source) :
    ReductionPath NativeCutProof.Step packet.initial packet.ready := by
  cases packet with | checked chain head _ => exact NestedKanFull.reaches_pushed chain head

theorem native (packet : Packet host recognizer source) {next : NativeCutProof scope} (move : packet.Move next) :
    NestedKanFull.Root packet.ready next ∨ CoveringKan.Root packet.ready next := by
  cases packet with | checked _ _ _ => exact move.native

private theorem structural_exact {first next : NativeCutProof scope}
    (trace : ReductionPath NativeCutProof.Step first next) : first.inferredMember = next.inferredMember := by
  induction trace with
  | refl => rfl
  | more step tail ih => exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl step)).trans ih

private theorem structural_tree {first next : NativeCutProof scope}
    (trace : ReductionPath NativeCutProof.Step first next) : first.proof.tree = next.proof.tree := by
  induction trace with
  | refl => rfl
  | more step tail ih =>
    cases step with | atProof move => exact move.tree_eq.trans ih

theorem reads (packet : Packet host recognizer source) {next : NativeCutProof scope} (move : packet.Move next) :
    next.inferredMember = packet.initial.inferredMember :=
  ((structural_exact packet.prepares).trans
    ((packet.native move).elim NestedKanFull.Root.reads CoveringKan.Root.reads)).symm

theorem decreases (packet : Packet host recognizer source) {next : NativeCutProof scope} (move : packet.Move next) :
    sizeOf next.proof.tree < sizeOf packet.initial.proof.tree := by
  rw [structural_tree packet.prepares]
  cases packet with | checked _ _ _ => exact move.decreases

theorem originalConversion (packet : Packet host recognizer source) {next : NativeCutProof scope} (move : packet.Move next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization packet.initial next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital (packet.reads move).symm)

/-- The directed replay uses just the original structural rules and
the selected original Kan root. -/
theorem trace (packet : Packet host recognizer source) {next : NativeCutProof scope} (move : packet.Move next) :
    ReductionPath (fun first next => NativeCutProof.Step first next ∨
      NestedKanFull.Root first next ∨ CoveringKan.Root first next) packet.initial next :=
  (packet.prepares.lift id (fun step => .single (.inl step))).trans (.single (.inr (packet.native move)))

end Packet


section BaseChange

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
  {width : Nat} {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
  {cap : Source .synth ctx.n ctx.source.dimensionCount}
  {guards : Fin width → Dimension ctx.source.dimensionCount}
  {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
  {final : Presheaf.{0}} {count : Nat} (target : Telescope final count) (decls : VariableDeclarations target)
  {subs : LexicalSubstitution ctx.m ctx.target.dimensionCount count target.dimensionCount}
  (geometry : LexicalSubstitution.Geometry ctx.target target subs)

private abbrev composite := ctx.thenDo target decls geometry

theorem coverage_image :
    Covered (ctx := composite target decls geometry) guards ↔
      ∀ {d} (site : final.At d), ∃ i, (CoveringKan.region ctx guards i).holds (geometry.map.apply site) := by
  have atSite {d} (site : final.At d) (i : Fin width) :
      (CoveringKan.region (composite target decls geometry) guards i).holds site ↔
        (CoveringKan.region ctx guards i).holds (geometry.map.apply site) := by
    change (MixedKanFull.movedGuard (composite target decls geometry) (guards i)).interpret.face.holds site ↔ _
    rw [CoveringKan.BaseChange.region_pull target decls geometry (guards i)]
    rfl
  constructor
  · intro covered d site
    obtain ⟨i, active⟩ := covered site
    exact ⟨i, (atSite site i).mp active⟩
  · intro covered d site
    obtain ⟨i, active⟩ := covered site
    exact ⟨i, (atSite site i).mpr active⟩

variable (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
  (basis : FiniteGenerators final)

abbrev appendPacket :=
  Packet.checked (ctx := composite target decls geometry) (.append chain target decls geometry) head basis

/-- Base change keeps an existing cover positive. A cut can make a
particular wall full, in which case the actual decision prefers it. -/
theorem append_can_reduce (before : Covered guards) :
    (appendPacket target decls geometry chain head basis).reduce.isSome = true :=
  (appendPacket target decls geometry chain head basis).reduce_iff.mpr
    (CoveringKan.BaseChange.covers_pull target decls geometry before)

/-- Both choices made after the new cut have the exact reading of
the old assembly pushed through that same additional literal cut. -/
theorem append_matches_assembly (before : Covered guards) {next : NativeCutProof target}
    (step : (appendPacket target decls geometry chain head basis).Move next) :
    next.inferredMember = ((CoveringKan.assembled chain head before).structuralSpecialization target geometry.map).inferredMember := by
  let packet := appendPacket target decls geometry chain head basis
  have original := packet.reads step
  have same := congrArg NativeCutProof.inferredMember
    (CoveringKan.BaseChange.assembly_specializes target decls geometry chain head before)
  have assembled := CoveringKan.assembled_reads (ctx := composite target decls geometry)
    (.append chain target decls geometry) head (CoveringKan.BaseChange.covers_pull target decls geometry before)
  exact original.trans (same.trans assembled).symm

/-- A previously missing site remains an obstruction if it is in
the image of the actual later cut. -/
theorem append_cannot_reduce_at_hole {priorBasis : FiniteGenerators ctx.new}
    (hole : Uncovered guards priorBasis) (site : final.At hole.site.1)
    (projects : geometry.map.apply site = hole.site.2) :
    (appendPacket target decls geometry chain head basis).reduce = none := by
  let packet := appendPacket target decls geometry chain head basis
  have absent : ¬ packet.HasCover := by
    intro covered
    obtain ⟨i, active⟩ := (coverage_image target decls geometry).mp covered site
    exact hole.inactive i (projects ▸ active)
  cases found : packet.reduce with
  | none => rfl
  | some reply =>
    have yes : packet.HasCover := packet.reduce_iff.mp (by rw [found]; rfl)
    exact (absent yes).elim

end BaseChange


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.KanGuardStage
