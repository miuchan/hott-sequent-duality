import CubicalNativeScopedKanSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.WrittenKanRegistrations

open BoundSides (Dimension)
open ExtendedHeadDecision (KanHead)
open GeneratedFormation (Names Resolver)
open Lexical (SubstitutionContext)
open NativeCutProof (ofReading)
open NativeCutProof.NatNormalization
open NativeJudgement.StepSearch (Inspection)
open NestedKanFull (Chain)
open ResidualReceiptCatalogue (ScopedProof)
open ScopedKanSelection (AtomReader Binding Head Hit Key Registry)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

noncomputable section

set_option maxHeartbeats 950000

/-- A registrar reads the actual source with its original checked cap and
ordered walls. A pushed entry remembers every literal mixed cut. -/
inductive Checked (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
      {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1 where
  | raw {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {family : Source (.russell .formation) n (scope.dimensionCount + 1)}
      {cap : Source .synth n scope.dimensionCount} {guards : Fin width → Dimension scope.dimensionCount}
      {walls : Fin width → Source .synth n (scope.dimensionCount + 1)}
      (head : KanHead host recognizer decls family cap guards walls) :
      Checked host recognizer (Written.raw (.compose family cap guards walls) : Written scope decls .synth)
  | pushed {ctx : SubstitutionContext} {width : Nat}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
      {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → Dimension ctx.source.dimensionCount}
      {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
      Checked host recognizer (NestedKanFull.written chain family cap guards walls)

section Read

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode}

private def checkRaw (host : Host) (recognizer : Recognizer) (term : Source .synth n scope.dimensionCount) :
    Option (Checked host recognizer (Written.raw term : Written scope decls .synth)) :=
  match term with
  | .compose family cap guards walls => (KanHead.check host recognizer decls family cap guards walls).map .raw
  | _ => none

private def checkCuts (host : Host) (recognizer : Recognizer) {ctx : SubstitutionContext}
    (chain : Chain ctx) (term : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (Checked host recognizer (chain.applyWritten (.raw term))) :=
  match term with
  | .compose family cap guards walls =>
    (KanHead.check host recognizer ctx.sourceDecls family cap guards walls).map (.pushed chain)
  | _ => none

def readWritten (host : Host) (recognizer : Recognizer) (source : Written scope decls goal) :
    Option (Checked host recognizer source) :=
  (WrittenCutSpine.read source).bind fun
  | .raw term => checkRaw host recognizer term
  | .cuts chain term => checkCuts host recognizer chain term

theorem readWritten_raw {host : Host} {recognizer : Recognizer} {width : Nat}
    {family : Source (.russell .formation) n (scope.dimensionCount + 1)}
    {cap : Source .synth n scope.dimensionCount} {guards : Fin width → Dimension scope.dimensionCount}
    {walls : Fin width → Source .synth n (scope.dimensionCount + 1)}
    (head : KanHead host recognizer decls family cap guards walls) :
    readWritten host recognizer (Written.raw (.compose family cap guards walls) : Written scope decls .synth) =
      some (.raw head) := by
  change ((KanHead.check host recognizer decls family cap guards walls).map Checked.raw) = _
  rw [KanHead.check_complete head]
  rfl

theorem readWritten_pushed {host : Host} {recognizer : Recognizer} {ctx : SubstitutionContext} {width : Nat}
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    readWritten host recognizer (NestedKanFull.written chain family cap guards walls) = some (.pushed chain head) := by
  unfold readWritten NestedKanFull.written
  rw [WrittenCutSpine.read_chain]
  simp only [Option.bind_some, checkCuts, KanHead.check_complete head]
  rfl

end Read

namespace Checked

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode} {host : Host} {recognizer : Recognizer}
  {source : Written scope decls goal}

def initial : Checked host recognizer source → NativeCutProof scope
  | .raw head => ofReading head.reading
  | .pushed chain head => NestedKanFull.compiled chain head

def native : Checked host recognizer source → NativeCutProof scope
  | .raw head => ofReading head.reading
  | .pushed chain head => NestedKanFull.pushed chain head

abbrev anchor (checked : Checked host recognizer source) : ScopedProof := ScopedProof.ofProof checked.native

def registeredHead : (checked : Checked host recognizer source) → Head checked.anchor
  | .raw head => .raw head
  | .pushed chain head => .pushed chain head

theorem compiles (packet : Checked host recognizer source) :
    NativeTerms.compile host recognizer source = some packet.initial := by
  cases packet with
  | raw head =>
    have accepted := (run_iff host recognizer _ _ _).mpr head.accepts
    simp only [NativeTerms.compile, accepted, Option.bind_some, NativeTerms.termReading, Option.map_some, initial]
  | pushed chain head => exact NestedKanFull.compiles chain head

theorem prepares (packet : Checked host recognizer source) :
    ReductionPath NativeCutProof.Step packet.initial packet.native := by
  cases packet with
  | raw _ => exact .refl _
  | pushed chain head => exact NestedKanFull.reaches_pushed chain head

theorem reads (packet : Checked host recognizer source) :
    packet.initial.inferredMember = packet.native.inferredMember := by
  have exactSteps {first next : NativeCutProof scope} (trace : ReductionPath NativeCutProof.Step first next) :
      first.inferredMember = next.inferredMember := by
    induction trace with
    | refl => rfl
    | more step tail ih =>
      exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl step)).trans ih
  exact exactSteps packet.prepares

/-- With a lexical source this prefix starts at its literal compile,
not at a fused or re-spelled program. -/
def prepared (packet : Checked host recognizer source) : NativeTerms.CompiledPrefix host recognizer source :=
  ⟨packet.initial, packet.native, packet.compiles,
    packet.prepares.lift id (fun step => .single (.inl (.inl (.inl step))))⟩

end Checked

section Binding

variable {names : Names} {atoms : ScopedKanSelection.Atoms} (forms : Resolver names) (read : AtomReader atoms)
  {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode} {host : Host} {recognizer : Recognizer}
  {source : Written scope decls goal}

structure SourceBinding (host : Host) (recognizer : Recognizer) (source : Written scope decls goal) where
  checked : Checked host recognizer source
  key : Key
  named : (ScopedKanSelection.view forms read).key checked.anchor = some key

def SourceBinding.binding (entry : SourceBinding forms read host recognizer source) : Binding forms read :=
  ⟨entry.checked.anchor, entry.checked.registeredHead, entry.key, entry.named⟩

theorem SourceBinding.reuses_register (entry : SourceBinding forms read host recognizer source) :
    ScopedKanSelection.register forms read entry.checked.registeredHead = some (entry.binding forms read) :=
  ScopedKanSelection.register_exact forms read entry.checked.registeredHead entry.named

/-- Reflect whole scoped equality only when ordered native fields and
the actual conversion envelope have produced a registered key. -/
def bind (checked : Checked host recognizer source) : Option (SourceBinding forms read host recognizer source) :=
  match observed : (ScopedKanSelection.view forms read).key checked.anchor with
  | none => none
  | some code => some ⟨checked, code, observed⟩

theorem bind_exact (checked : Checked host recognizer source) {code : Key}
    (known : (ScopedKanSelection.view forms read).key checked.anchor = some code) :
    bind forms read checked = some ⟨checked, code, known⟩ := by
  unfold bind
  split
  · rename_i absent
    rw [known] at absent
    contradiction
  · rename_i given observed
    have equal := Option.some.inj (observed.symm.trans known)
    subst given
    rfl

theorem bind_present (checked : Checked host recognizer source) :
    (bind forms read checked).isSome = true ↔
      ((ScopedKanSelection.view forms read).key checked.anchor).isSome = true := by
  unfold bind
  split
  · rename_i observed
    exact ⟨fun impossible => by contradiction, fun yes => by rw [observed] at yes; contradiction⟩
  · rename_i code observed
    exact ⟨fun _ => congrArg Option.isSome observed, fun _ => rfl⟩

theorem bind_none_iff (checked : Checked host recognizer source) :
    bind forms read checked = none ↔ (ScopedKanSelection.view forms read).key checked.anchor = none := by
  unfold bind
  split
  · rename_i observed
    exact ⟨fun _ => observed, fun _ => rfl⟩
  · rename_i code observed
    exact ⟨fun impossible => by contradiction, fun no => by rw [observed] at no; contradiction⟩

/-- Replace any earlier registration for the same exact structural key.
Other keys keep their order and the same finite generator lookup. -/
def add (table : Registry forms read) (entry : SourceBinding forms read host recognizer source) : Registry forms read :=
  {table with entries := entry.binding forms read :: table.entries.filter (fun other => decide (other.code ≠ entry.key))}

private theorem lookup_add_binding (table : Registry forms read) (entry : SourceBinding forms read host recognizer source)
    (found : ScopedKanSelection.Match forms read (add forms read table entry) entry.checked.anchor) :
    found.entry = entry.binding forms read := by
  have sameKey : found.entry.code = entry.key := Option.some.inj
    ((found.entry.named.symm.trans (congrArg (fun site => (ScopedKanSelection.view forms read).key site) found.anchor)).trans entry.named)
  rcases List.mem_cons.mp found.listed with same | later
  · exact same
  · have different := (List.mem_filter.mp later).2
    exact ((of_decide_eq_true different) sameKey).elim

theorem lookup_add (table : Registry forms read) (entry : SourceBinding forms read host recognizer source) :
    ScopedKanSelection.lookup forms read (add forms read table entry) entry.checked.anchor =
      some ⟨entry.binding forms read, List.mem_cons_self, rfl⟩ := by
  obtain ⟨found, seen⟩ := Option.isSome_iff_exists.mp (ScopedKanSelection.lookup_of_named forms read
    (add forms read table entry) entry.checked.anchor (entry.binding forms read) List.mem_cons_self entry.named)
  have exactEntry := lookup_add_binding forms read table entry found
  rw [seen]
  apply congrArg some
  cases found
  cases exactEntry
  rfl

theorem add_retains_other (table : Registry forms read) (entry : SourceBinding forms read host recognizer source)
    (other : Binding forms read) (different : other.code ≠ entry.key) :
    other ∈ (add forms read table entry).entries ↔ other ∈ table.entries := by
  constructor
  · intro listed
    rcases List.mem_cons.mp listed with same | previous
    · exact (different ((congrArg Binding.code same).trans rfl)).elim
    · exact (List.mem_filter.mp previous).1
  · intro listed
    exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨listed, decide_eq_true different⟩)

/-- Read and register the actual checked source using only its emitted
structural key. The richer attempt interface preserves failures. -/
def readBinding (host : Host) (recognizer : Recognizer) (source : Written scope decls goal) :
    Option (SourceBinding forms read host recognizer source) :=
  (readWritten host recognizer source).bind (bind forms read)

def install (table : Registry forms read) (host : Host) (recognizer : Recognizer)
    (source : Written scope decls goal) : Option (SourceBinding forms read host recognizer source × Registry forms read) :=
  (readBinding forms read host recognizer source).map fun entry => (entry, add forms read table entry)


end Binding
section Observations

variable {names : Names} {atoms : ScopedKanSelection.Atoms} (forms : Resolver names) (read : AtomReader atoms)
  {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode} {host : Host} {recognizer : Recognizer}
  {source : Written scope decls goal}

abbrev DirectCheck (checked : Checked host recognizer source) :=
  Inspection strategyRoots.moves checked.native.proof

abbrev Proper (checked : Checked host recognizer source) :=
  {next // CoveringKan.Root checked.native next}

/-- A raw negative is an exact strategy inspection. A pushed negative
rules out a full wall of its registered original table and retains any
proper-cover reply in its own relation. -/
inductive Observation (checked : Checked host recognizer source) where
  | raw (result : DirectCheck checked)
  | full (result : Hit checked.anchor)
  | noFull (denied : ¬ checked.registeredHead.MixedFull) (proper : Option (Proper checked))

def Checked.inspect (checked : Checked host recognizer source) (basis : FiniteGenerators c) : Observation checked :=
  match checked.registeredHead.strategyInspection basis with
  | some result => .raw result
  | none =>
    match selected : checked.registeredHead.selectMixed basis with
    | some result => .full result
    | none => .noFull ((checked.registeredHead.selectMixed_none_iff basis).mp selected)
      (checked.registeredHead.properCover basis)

/-- Missing key and missing generators are observable before any rule
test. Neither is reported as a negative contraction decision. -/
inductive Attempt (table : Registry forms read) (host : Host) (recognizer : Recognizer)
    (source : Written scope decls goal) where
  | unavailableSource (failed : readWritten host recognizer source = none)
  | unavailableKey (checked : Checked host recognizer source)
      (failed : (ScopedKanSelection.view forms read).key checked.anchor = none)
  | unavailableBasis (entry : SourceBinding forms read host recognizer source)
      (failed : table.generators scope = none)
  | inspected (entry : SourceBinding forms read host recognizer source)
      (basis : FiniteGenerators c) (offered : table.generators scope = some basis)
      (result : Observation entry.checked)

private def observe {A : Type u} {B : Type v} (query : Option A)
    (missing : query = none → B) (present : (value : A) → query = some value → B) : B :=
  match query with
  | none => missing rfl
  | some value => present value rfl

private theorem observe_none {A : Type u} {B : Type v} {query : Option A}
    {missing : query = none → B} {present : (value : A) → query = some value → B}
    (seen : query = none) : observe query missing present = missing seen := by
  cases seen
  rfl

private theorem observe_some {A : Type u} {B : Type v} {query : Option A}
    {missing : query = none → B} {present : (value : A) → query = some value → B}
    {value : A} (seen : query = some value) : observe query missing present = present value seen := by
  cases seen
  rfl

def attempt (table : Registry forms read) (host : Host) (recognizer : Recognizer)
    (source : Written scope decls goal) : Attempt forms read table host recognizer source :=
  observe (readWritten host recognizer source) .unavailableSource fun checked _ =>
    observe ((ScopedKanSelection.view forms read).key checked.anchor) (.unavailableKey checked) fun code keyRead =>
      let entry : SourceBinding forms read host recognizer source := ⟨checked, code, keyRead⟩
      observe (table.generators scope) (.unavailableBasis entry) fun basis offered =>
        .inspected entry basis offered (checked.inspect basis)

theorem attempt_key_unavailable (table : Registry forms read) {checked : Checked host recognizer source}
    (known : readWritten host recognizer source = some checked)
    (missing : (ScopedKanSelection.view forms read).key checked.anchor = none) :
    attempt forms read table host recognizer source = .unavailableKey checked missing := by
  rw [attempt, observe_some known, observe_none missing]

theorem attempt_basis_unavailable (table : Registry forms read) (entry : SourceBinding forms read host recognizer source)
    (known : readWritten host recognizer source = some entry.checked) (missing : table.generators scope = none) :
    attempt forms read table host recognizer source = .unavailableBasis entry missing := by
  cases entry with
  | mk checked code named =>
    rw [attempt, observe_some known, observe_some named, observe_none missing]

theorem attempt_inspected (table : Registry forms read) (entry : SourceBinding forms read host recognizer source)
    (known : readWritten host recognizer source = some entry.checked)
    (basis : FiniteGenerators c) (offered : table.generators scope = some basis) :
    attempt forms read table host recognizer source = .inspected entry basis offered (entry.checked.inspect basis) := by
  cases entry with
  | mk checked code named =>
    rw [attempt, observe_some known, observe_some named, observe_some offered]

/-- The fresh binding receives the exact query on its own original
native proof. No decision from an older entry shadows it. -/
theorem strategyInspection_add (table : Registry forms read) (entry : SourceBinding forms read host recognizer source)
    (basis : FiniteGenerators c) (available : table.generators scope = some basis) :
    ScopedKanSelection.strategyInspection forms read (add forms read table entry) entry.checked.native.proof =
      entry.checked.registeredHead.strategyInspection basis := by
  have matched : ScopedKanSelection.lookup forms read (add forms read table entry)
      (ScopedProof.ofProof (pack entry.checked.native.proof)) =
      some ⟨entry.binding forms read, List.mem_cons_self, rfl⟩ := lookup_add forms read table entry
  simp only [ScopedKanSelection.strategyInspection]
  rw [matched]
  simp only [Option.bind_some, add]
  have probes : table.generators (ScopedProof.ofProof (pack entry.checked.native.proof)).scope = some basis := available
  rw [probes]
  rfl

theorem findMixed_add (table : Registry forms read) (entry : SourceBinding forms read host recognizer source)
    (basis : FiniteGenerators c) (available : table.generators scope = some basis) :
    ScopedKanSelection.findMixed forms read (add forms read table entry) entry.checked.anchor =
      entry.checked.registeredHead.selectMixed basis := by
  rw [ScopedKanSelection.findMixed, lookup_add forms read table entry]
  simp only [Option.bind_some, add]
  have probes : table.generators entry.checked.anchor.scope = some basis := available
  rw [probes]
  rfl

theorem findProperCover_add (table : Registry forms read) (entry : SourceBinding forms read host recognizer source)
    (basis : FiniteGenerators c) (available : table.generators scope = some basis) :
    ScopedKanSelection.findProperCover forms read (add forms read table entry) entry.checked.anchor =
      entry.checked.registeredHead.properCover basis := by
  rw [ScopedKanSelection.findProperCover, lookup_add forms read table entry]
  simp only [Option.bind_some, add]
  have probes : table.generators entry.checked.anchor.scope = some basis := available
  rw [probes]
  rfl

end Observations


end

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.WrittenKanRegistrations
