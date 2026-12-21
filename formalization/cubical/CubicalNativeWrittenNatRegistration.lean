import CubicalNativeScopedMixedEvaluation
import CubicalNativeWrittenCutSpine
import CubicalNativeContextualNatReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.WrittenNatRegistration

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver)
open ResidualSigmaKeys (Atom Atoms AtomReader Named)
open ScopedNatElimination (Entry MethodsTable)
open ExtendedHeadDecision (RecursorHead)
open NatCutHeads (RecursorCut Selection)
open NativeCutProof (SymmetricConversion NativeWithCutSpecialization)
open NativeCutProof.NatNormalization
open NativeTerms (CompiledPrefix)
open Lexical (SubstitutionContext)
open WrittenNat (Recognizer chosenMethods)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer}

/-- An actual checked recursor before any surrounding mixed cuts. -/
structure Original (host : Host) (recognizer : Recognizer) (c : Presheaf.{0}) where
  count : Nat
  scope : Telescope c count
  decls : VariableDeclarations scope
  motive : Source (.russell .formation) (count + 1) scope.dimensionCount
  base : Source .check count scope.dimensionCount
  step : Source .check (count + 2) scope.dimensionCount
  operand : Source .synth count scope.dimensionCount
  checked : RecursorHead host recognizer decls motive base step operand

def Original.ofHead {motive : Source (.russell .formation) (n + 1) scope.dimensionCount}
    {base : Source .check n scope.dimensionCount} {step : Source .check (n + 2) scope.dimensionCount}
    {operand : Source .synth n scope.dimensionCount}
    (head : RecursorHead host recognizer decls motive base step operand) : Original host recognizer c :=
  ⟨n, scope, decls, motive, base, step, operand, head⟩

def Original.methods (original : Original host recognizer c) : Methods original.checked.family.expected.type :=
  chosenMethods original.checked.family.expected.form original.checked.atZero original.checked.atStep

def Original.atom (original : Original host recognizer c) : Atom :=
  .member original.methods.recursor

/-- Allocate names from these accepted occurrences. The occurrence
    index differentiates registrations even when two opaque sections
    have the same denotation. -/
def atoms (originals : List (Original host recognizer c)) : Atoms :=
  ⟨fun index => originals[index]?.map Original.atom⟩

def entry (originals : List (Original host recognizer c)) (index : Fin originals.length) :
    Entry (atoms originals) c :=
  Entry.ofChecked originals[index].checked ⟨index.val, by
    simp only [atoms, List.getElem?_eq_getElem index.isLt, Option.map_some]
    rfl⟩

def table (originals : List (Original host recognizer c)) : MethodsTable (atoms originals) c where
  entries := List.ofFn (entry originals)
  unique := by
    intro first next firstListed nextListed shared
    obtain ⟨left, rfl⟩ := List.mem_ofFn.mp firstListed
    obtain ⟨right, rfl⟩ := List.mem_ofFn.mp nextListed
    have same : left = right := Fin.ext shared
    rw [same]

theorem listed (originals : List (Original host recognizer c)) (index : Fin originals.length) :
    entry originals index ∈ (table originals).entries :=
  List.mem_ofFn.mpr ⟨index, rfl⟩

theorem entry_methods (originals : List (Original host recognizer c)) (index : Fin originals.length) :
    (entry originals index).methods = originals[index].methods := rfl

/-- Read actual positive or still pending occurrences without evaluating
    their constructor decision. A moved occurrence retains the literal
    chain, rather than using only its composite substitution. -/
inductive Occurrence (host : Host) (recognizer : Recognizer) :
    {ctx : Presheaf.{0}} → {depth : Nat} → {site : Telescope ctx depth} →
    {declarations : VariableDeclarations site} → Written site declarations .synth → Type 1 where
  | raw {ctx : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth}
      {declarations : VariableDeclarations site}
      {motive : Source (.russell .formation) (depth + 1) site.dimensionCount}
      {base : Source .check depth site.dimensionCount}
      {step : Source .check (depth + 2) site.dimensionCount} {operand : Source .synth depth site.dimensionCount}
      (head : RecursorHead host recognizer declarations motive base step operand) :
      Occurrence host recognizer (.raw (.recursor motive base step operand) : Written site declarations .synth)
  | moved {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx) :
      Occurrence host recognizer plan.written

def Occurrence.sourceContext {written : Written scope decls .synth} :
    Occurrence host recognizer written → Presheaf.{0}
  | .raw _ => c
  | .moved (ctx := ctx) _ => ctx.old

def Occurrence.original {written : Written scope decls .synth} (found : Occurrence host recognizer written) :
    Original host recognizer found.sourceContext :=
  match found with
  | .raw head => .ofHead head
  | .moved plan => .ofHead plan.recursor

/-- The generated local method table is available even before a
    particular target makes either Nat branch active. -/
def Occurrence.methodsTable {written : Written scope decls .synth} (found : Occurrence host recognizer written) :
    MethodsTable (atoms [found.original]) found.sourceContext :=
  table [found.original]

def Occurrence.methodEntry {written : Written scope decls .synth} (found : Occurrence host recognizer written) :
    Entry (atoms [found.original]) found.sourceContext :=
  entry [found.original] ⟨0, Nat.zero_lt_succ 0⟩

theorem Occurrence.method_listed {written : Written scope decls .synth} (found : Occurrence host recognizer written) :
    found.methodEntry ∈ found.methodsTable.entries :=
  listed [found.original] ⟨0, Nat.zero_lt_succ 0⟩

private noncomputable def readSpine (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {written : Written scope decls .synth} → WrittenCutSpine written → Option (Occurrence host recognizer written)
  | _, _, _, decls, _, .raw (.recursor motive base step operand) =>
    (RecursorHead.check host recognizer decls motive base step operand).map .raw
  | _, _, _, _, _, .cuts (ctx := ctx) chain (.recursor motive base step operand) =>
    (RecursorHead.check host recognizer ctx.sourceDecls motive base step operand).map fun head =>
      .moved ⟨chain, motive, base, step, operand, head⟩
  | _, _, _, _, _, _ => none

noncomputable def read (host : Host) (recognizer : Recognizer) (written : Written scope decls .synth) :
    Option (Occurrence host recognizer written) :=
  (WrittenCutSpine.read written).bind (readSpine host recognizer)

theorem read_raw {motive : Source (.russell .formation) (n + 1) scope.dimensionCount}
    {base : Source .check n scope.dimensionCount} {step : Source .check (n + 2) scope.dimensionCount}
    {operand : Source .synth n scope.dimensionCount}
    (head : RecursorHead host recognizer decls motive base step operand) :
    read host recognizer (.raw (.recursor motive base step operand) : Written scope decls .synth) = some (.raw head) := by
  simp only [read, readSpine, WrittenCutSpine.read, RecursorHead.check_complete head, Option.bind_some, Option.map_some]

theorem read_moved {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx) :
    read host recognizer plan.written = some (.moved plan) := by
  cases plan with
  | mk chain motive base step operand head =>
    simp only [RecursorCut.written, read, readSpine, WrittenCutSpine.read_chain, RecursorHead.check_complete head,
      Option.bind_some]
    rfl

/-- Keep the chosen branch, its exact final argument and the original
    accepted recursor and cut chain. -/
structure Active {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx) where
  selection : Selection ctx.target
  reads : plan.moved.value = selection.read.value
  active : selection.active = true

def choose {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx)
    (probes : FiniteGenerators ctx.new) : Option (Active plan) :=
  let decision := UniformNatHead.decideHead probes plan.moved
  if active : decision.selection.active = true then some ⟨decision.selection, decision.reads, active⟩ else none

theorem choose_iff {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx)
    (probes : FiniteGenerators ctx.new) :
    (choose plan probes).isSome = true ↔ UniformNatHead.ConstructorCase plan.moved := by
  let decision := UniformNatHead.decideHead probes plan.moved
  change (if active : decision.selection.active = true then some (⟨decision.selection, decision.reads, active⟩ : Active plan)
    else none).isSome = true ↔ _
  rw [← decision.active_exact]
  split
  · rename_i positive
    exact ⟨fun _ => positive, fun _ => rfl⟩
  · rename_i negative
    constructor
    · intro denied
      contradiction
    · intro positive
      exact (negative positive).elim

private theorem get_reads {X : Type u} (value : Option X) (present : value.isSome = true) :
    value = some (value.get present) := by
  cases value
  · contradiction
  · rfl

section Choice

variable {ctx : SubstitutionContext} {plan : RecursorCut host recognizer ctx} (picked : Active plan)

/-- The full original zero or successor method proof is transported
    through the original checked dependent substitution. -/
def Active.whole : {next : NativeCutProof ctx.target // next.inferredMember = plan.compiled.inferredMember} :=
  (plan.beta picked.selection picked.reads).get ((plan.beta_available picked.selection picked.reads).trans picked.active)

theorem Active.whole_selected : plan.beta picked.selection picked.reads = some picked.whole :=
  get_reads _ _

theorem Active.whole_reads : picked.whole.val.inferredMember = plan.compiled.inferredMember :=
  picked.whole.property

theorem Active.whole_replays :
    SymmetricConversion NativeWithCutSpecialization plan.compiled picked.whole.val :=
  plan.beta_replays picked.whole picked.whole_selected

/-- The same selected dependent method, with the supported decreasing
    native leaf presentation. -/
def Active.ranked : {next : NativeCutProof ctx.target // NatCutHeads.Root plan.compiled next} :=
  (plan.rankedReduct picked.selection picked.reads).get
    ((plan.rankedReduct_available picked.selection picked.reads).trans picked.active)

theorem Active.ranked_selected : plan.rankedReduct picked.selection picked.reads = some picked.ranked :=
  get_reads _ _

def Active.prefix : CompiledPrefix host recognizer plan.written :=
  ⟨plan.compiled, picked.ranked.val, plan.compiles, .single (Integrated.includes_movedNat picked.ranked.property)⟩

theorem Active.ranked_reads : picked.prefix.reduct.inferredMember = picked.whole.val.inferredMember :=
  picked.ranked.property.reads.symm.trans picked.whole_reads.symm

end Choice

inductive Ready (host : Host) (recognizer : Recognizer) :
    {ctx : Presheaf.{0}} → {depth : Nat} → {site : Telescope ctx depth} →
    {declarations : VariableDeclarations site} → Written site declarations .synth → Type 1 where
  | moved {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx) (chosen : Active plan) :
      Ready host recognizer plan.written

def Ready.occurrence {written : Written scope decls .synth} :
    Ready host recognizer written → Occurrence host recognizer written
  | .moved plan _ => .moved plan

def Ready.prefix {written : Written scope decls .synth} :
    Ready host recognizer written → CompiledPrefix host recognizer written
  | .moved _ chosen => chosen.prefix

def Ready.whole {written : Written scope decls .synth} :
    Ready host recognizer written → NativeCutProof scope
  | .moved _ chosen => chosen.whole.val

theorem Ready.whole_reads {written : Written scope decls .synth} (ready : Ready host recognizer written) :
    ready.whole.inferredMember = ready.prefix.reduct.inferredMember := by
  cases ready with
  | moved _ chosen => exact chosen.ranked_reads.symm

theorem Ready.whole_replays {written : Written scope decls .synth} (ready : Ready host recognizer written) :
    SymmetricConversion NativeWithCutSpecialization ready.prefix.source ready.whole := by
  cases ready with
  | moved _ chosen => exact chosen.whole_replays

private theorem different {before after : NativeCutProof scope} (step : Integrated.Exact before after) : before ≠ after := by
  intro same
  subst after
  have terminating := Integrated.exact_stronglyNormalizing.apply before
  induction terminating with
  | intro current _ descend => exact descend current step step

def Ready.receipt {written : Written scope decls .synth} (ready : Ready host recognizer written) :
    ResidualReceiptCatalogue.Entry host recognizer :=
  ⟨c, n, scope, decls, .synth, .synth, written, ready.prefix, by
    cases ready with
    | moved _ chosen => exact different (Integrated.includes_movedNat chosen.ranked.property)⟩

/-- Prepare the derived method registration and choose at the final
    target of a literal accepted cut spine. -/
def Ready.selected {written : Written scope decls .synth} (ready : Ready host recognizer written) :
    ScopedPathApplication.Selected ready.prefix.source :=
  match ready with
  | .moved _ chosen => ⟨chosen.ranked.val, Integrated.includes_movedNat chosen.ranked.property⟩

theorem Ready.selected_reads {written : Written scope decls .synth} (ready : Ready host recognizer written) :
    ready.selected.target = ready.prefix.reduct := by
  cases ready
  rfl

/-- Continue directly in the scoped mixed evaluator from the checked
    source-selected Nat reduct. The first choice has already retained
    its original source methods and does not consult a manual table. -/
def Ready.continue {names : Names} {registeredAtoms : Atoms} (forms : Resolver names) (resolve : AtomReader registeredAtoms)
    (queries : ScopedMixedEvaluation.Queries registeredAtoms) {written : Written scope decls .synth}
    (ready : Ready host recognizer written) : Option (FiniteOrdinaryNormalization.Execution ready.prefix.source.proof) := do
  let step := ready.selected.execution
  let rest ← ScopedMixedEvaluation.execute forms resolve queries (pack step.reduct)
  return step.thenDo rest

set_option allowUnsafeReducibility true in
attribute [local reducible] pack

theorem Ready.continue_complete {names : Names} {registeredAtoms : Atoms} (forms : Resolver names)
    (resolve : AtomReader registeredAtoms) (queries : ScopedMixedEvaluation.Queries registeredAtoms)
    {written : Written scope decls .synth} (ready : Ready host recognizer written)
    {result : FiniteOrdinaryNormalization.Execution ready.selected.execution.reduct}
    (covered : ScopedMixedEvaluation.Plan forms resolve queries ready.selected.execution.reduct result) :
    ready.continue forms resolve queries = some (ready.selected.execution.thenDo result) := by
  unfold Ready.continue
  dsimp only
  rw [ScopedMixedEvaluation.execute_complete forms resolve queries covered]
  rfl

noncomputable def readReady (host : Host) (recognizer : Recognizer)
    (generators : ContextualNatReplay.Generators) (written : Written scope decls .synth) :
    Option (Ready host recognizer written) :=
  (read host recognizer written).bind fun occurrence =>
    match occurrence with
    | .raw _ => none
    | .moved (ctx := ctx) plan =>
      ((generators.atScope ctx.target).bind
        (fun probes => (choose plan probes).map (Ready.moved plan)))

noncomputable def readPrefix (host : Host) (recognizer : Recognizer)
    (generators : ContextualNatReplay.Generators) (written : Written scope decls .synth) :
    Option (CompiledPrefix host recognizer written) :=
  (readReady host recognizer generators written).map Ready.prefix

theorem readReady_moved {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx)
    (generators : ContextualNatReplay.Generators) :
    readReady host recognizer generators plan.written =
      (generators.atScope ctx.target).bind (fun probes => (choose plan probes).map (Ready.moved plan)) := by
  rw [readReady, read_moved]
  rfl

theorem readPrefix_moved {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx)
    (generators : ContextualNatReplay.Generators) :
    readPrefix host recognizer generators plan.written =
      (generators.atScope ctx.target).bind (fun probes => (choose plan probes).map Active.prefix) := by
  rw [readPrefix, readReady_moved]
  cases generators.atScope ctx.target with
  | none => rfl
  | some probes =>
    change ((choose plan probes).map (Ready.moved plan)).map Ready.prefix = (choose plan probes).map Active.prefix
    cases choose plan probes <;> rfl

/-- A finite collection may contain written heads at different scopes.
    Positive registrations retain their exact checked starting proofs. -/
structure WrittenHead where
  context : Presheaf.{0}
  count : Nat
  scope : Telescope context count
  decls : VariableDeclarations scope
  written : Written scope decls .synth

noncomputable def collect (host : Host) (recognizer : Recognizer)
    (generators : ContextualNatReplay.Generators) (written : List WrittenHead) :
    List (ResidualReceiptCatalogue.Entry host recognizer) :=
  written.filterMap fun head => (readReady host recognizer generators head.written).map Ready.receipt

theorem collect_of_ready (generators : ContextualNatReplay.Generators) (written : List WrittenHead)
    {head : WrittenHead} (listed : head ∈ written) {ready : Ready host recognizer head.written}
    (selected : readReady host recognizer generators head.written = some ready) :
    ready.receipt ∈ collect host recognizer generators written := by
  exact List.mem_filterMap.mpr ⟨head, listed, by rw [selected]; rfl⟩

theorem readPrefix_iff {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx)
    (generators : ContextualNatReplay.Generators) (probes : FiniteGenerators ctx.new)
    (available : generators.atScope ctx.target = some probes) :
    (readPrefix host recognizer generators plan.written).isSome = true ↔ UniformNatHead.ConstructorCase plan.moved := by
  rw [readPrefix_moved, available]
  simp only [Option.bind_some, Option.isSome_map]
  exact choose_iff plan probes

/-- Extend the original literal spine by one actual checked cut. -/
def append {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (targetDecls : VariableDeclarations target)
    {written : LexicalSubstitution ctx.m ctx.target.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry ctx.target target written) :
    RecursorCut host recognizer (ctx.thenDo target targetDecls geometry) :=
  ⟨.append plan.chain target targetDecls geometry, plan.motive, plan.base, plan.step, plan.operand, plan.recursor⟩

theorem append_compiled {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (targetDecls : VariableDeclarations target)
    {written : LexicalSubstitution ctx.m ctx.target.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry ctx.target target written) :
    (append plan target targetDecls geometry).compiled = plan.compiled.underSubstitution target geometry.code :=
  rfl

/-- A preceding accepted spine can still be mixed. The additional
    literal cut can make its final argument activate either branch,
    using the same original method witnesses. -/
theorem readPrefix_late {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (targetDecls : VariableDeclarations target)
    {written : LexicalSubstitution ctx.m ctx.target.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry ctx.target target written)
    (generators : ContextualNatReplay.Generators) (probes : FiniteGenerators new)
    (available : generators.atScope target = some probes)
    (pending : ¬ UniformNatHead.ConstructorCase plan.moved)
    (active : UniformNatHead.ConstructorCase (append plan target targetDecls geometry).moved) :
    readPrefix host recognizer generators plan.written = none ∧
      ∃ result, readPrefix host recognizer generators (append plan target targetDecls geometry).written = some result ∧
        result.source = plan.compiled.underSubstitution target geometry.code ∧
        result.reduct.inferredMember = result.source.inferredMember := by
  constructor
  · rw [readPrefix_moved]
    cases found : generators.atScope ctx.target with
    | none => rfl
    | some previous =>
      cases decision : choose plan previous with
      | none => simp only [Option.bind_some, decision, Option.map_none]
      | some chosen =>
        have selected := (choose_iff plan previous).mp (by rw [decision]; rfl)
        exact (pending selected).elim
  · let final := append plan target targetDecls geometry
    obtain ⟨chosen, found⟩ := Option.isSome_iff_exists.mp ((choose_iff final probes).mpr active)
    refine ⟨chosen.prefix, ?_, append_compiled plan target targetDecls geometry, ?_⟩
    · rw [readPrefix_moved]
      change (generators.atScope target).bind (fun available => (choose final available).map Active.prefix) = _
      rw [available]
      simp only [Option.bind_some, found, Option.map_some]
    · exact (Integrated.trace_reads chosen.prefix.trace).symm

private theorem readValue_eq {first next : Scoped.Read scope} (same : first.value = next.value)
    {d : Nat} (site : c.At d) : first.number site = next.number site :=
  congrArg (fun term : Section (natural c) => (term.member.apply site).2) same

/-- Constructor uniformity is stable under any actual mixed cut.
    It need not be reflected by the cut. -/
theorem constructor_pull {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) {change : Map new c}
    (code : MixedSubstitution.Code new scope change) (input : Scoped.Read scope)
    (active : UniformNatHead.ConstructorCase input) :
    UniformNatHead.ConstructorCase (input.pull target code) := by
  rcases active with zeroRead | ⟨pred, succRead⟩
  · apply Or.inl
    apply NatCutHeads.value_ext
    intro d site
    exact (Scoped.Read.pull_number target code input site).trans (readValue_eq zeroRead (change.apply site))
  · apply Or.inr
    refine ⟨pred.pull target code, NatCutHeads.value_ext _ _ ?_⟩
    intro d site
    exact (Scoped.Read.pull_number target code input site).trans
      ((readValue_eq succRead (change.apply site)).trans
        (congrArg Nat.succ (Scoped.Read.pull_number target code pred site).symm))

private theorem constructor_composite {ctx : SubstitutionContext}
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (targetDecls : VariableDeclarations target)
    {written : LexicalSubstitution ctx.m ctx.target.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry ctx.target target written) (input : Scoped.Read ctx.source)
    (active : UniformNatHead.ConstructorCase (input.pull ctx.target ctx.geometry.code)) :
    UniformNatHead.ConstructorCase (input.pull target (ctx.thenDo target targetDecls geometry).geometry.code) := by
  let first := input.pull ctx.target ctx.geometry.code
  let staged := first.pull target geometry.code
  let composed := input.pull target (ctx.thenDo target targetDecls geometry).geometry.code
  have same : staged.value = composed.value := by
    apply NatCutHeads.value_ext
    intro d site
    exact (Scoped.Read.pull_number target geometry.code first site).trans
      ((Scoped.Read.pull_number ctx.target ctx.geometry.code input (geometry.map.apply site)).trans
        (Scoped.Read.pull_number target (ctx.thenDo target targetDecls geometry).geometry.code input site).symm)
  have transferred : UniformNatHead.ConstructorCase staged := constructor_pull target geometry.code first active
  unfold UniformNatHead.ConstructorCase at transferred ⊢
  change staged.value = _ ∨ _ at transferred
  change composed.value = _ ∨ _
  rwa [same] at transferred

/-- At every proper prefix, including the original scope, the
    same original scrutinee has no uniform constructor choice. -/
def EarlierMixed : {ctx : SubstitutionContext} → NestedKanFull.Chain ctx → Scoped.Read ctx.source → Prop
  | _, .single _, input => ¬ UniformNatHead.ConstructorCase input
  | _, .append (ctx := prior) earlier _ _ _, input =>
    EarlierMixed earlier input ∧ ¬ UniformNatHead.ConstructorCase (input.pull prior.target prior.geometry.code)

theorem earlierMixed_of_mixed {ctx : SubstitutionContext} (chain : NestedKanFull.Chain ctx)
    (input : Scoped.Read ctx.source)
    (pending : ¬ UniformNatHead.ConstructorCase (input.pull ctx.target ctx.geometry.code)) :
    EarlierMixed chain input := by
  induction chain with
  | single ctx => exact fun active => pending (constructor_pull ctx.target ctx.geometry.code input active)
  | @append prior earlier new k target targetDecls written geometry ih =>
    have earlierPending : ¬ UniformNatHead.ConstructorCase (input.pull prior.target prior.geometry.code) :=
      fun active => pending (constructor_composite target targetDecls geometry input active)
    exact ⟨ih input earlierPending, earlierPending⟩

theorem only_last {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (targetDecls : VariableDeclarations target)
    {written : LexicalSubstitution ctx.m ctx.target.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry ctx.target target written)
    (pending : ¬ UniformNatHead.ConstructorCase plan.moved) :
    EarlierMixed (append plan target targetDecls geometry).chain plan.recursor.natMember :=
  ⟨earlierMixed_of_mixed plan.chain plan.recursor.natMember pending, pending⟩

section Assignment

variable {motive : Source (.russell .formation) ((n + 1) + 1) scope.dimensionCount}
  {base : Source .check (n + 1) scope.dimensionCount} {step : Source .check ((n + 1) + 2) scope.dimensionCount}
  (head : RecursorHead host recognizer (NatCutHeads.natDecls decls) motive base step (NatCutHeads.variableSpine scope 0))

/-- A literal first cut which leaves the original newest Nat variable
    exposed, with both possible constructor branches. -/
def identityBeforeAssignment : SubstitutionContext :=
  let source := NatCutHeads.natScope scope
  let declarations := NatCutHeads.natDecls decls
  ⟨source, source, LexicalSubstitution.identity, LexicalSubstitution.Geometry.identity source, declarations, declarations⟩

def beforeAssignment : RecursorCut host recognizer (identityBeforeAssignment (decls := decls)) :=
  ⟨.single _, motive, base, step, NatCutHeads.variableSpine scope 0, head⟩

def afterAssignment (word : LexicalTerm n scope.dimensionCount) (input : Scoped.Read scope) :
    RecursorCut host recognizer ((identityBeforeAssignment (decls := decls)).thenDo scope decls
      (NatCutHeads.assignment decls word input).geometry) :=
  append (beforeAssignment head) scope decls (NatCutHeads.assignment decls word input).geometry

theorem beforeAssignment_number {d : Nat} (site : (natural c).family.total.At d) :
    (beforeAssignment head).moved.number site = site.2 := by
  let ctx := identityBeforeAssignment (decls := decls)
  change (head.natMember.pull ctx.target ctx.geometry.code).number site = _
  exact (Scoped.Read.pull_number ctx.target ctx.geometry.code head.natMember site).trans
    ((NatCutHeads.variableSpine_number host recognizer decls 0 head.inputAt head.recognized site).trans (Nat.add_zero _))

theorem beforeAssignment_mixed {d : Nat} (site : c.At d) :
    ¬ UniformNatHead.ConstructorCase (beforeAssignment head).moved := by
  rintro (vanishes | ⟨predecessor, successorRead⟩)
  · have impossible : (1 : Nat) = 0 :=
      (beforeAssignment_number head ⟨site, (1 : Nat)⟩).symm.trans (readValue_eq vanishes ⟨site, (1 : Nat)⟩)
    exact Nat.noConfusion impossible
  · have impossible : (0 : Nat) = (predecessor.number ⟨site, (0 : Nat)⟩).succ :=
      (beforeAssignment_number head ⟨site, (0 : Nat)⟩).symm.trans (readValue_eq successorRead ⟨site, (0 : Nat)⟩)
    exact Nat.noConfusion impossible

theorem afterAssignment_value (word : LexicalTerm n scope.dimensionCount) (input : Scoped.Read scope) :
    (afterAssignment head word input).moved.value = input.value := by
  let ctx := (identityBeforeAssignment (decls := decls)).thenDo scope decls
    (NatCutHeads.assignment decls word input).geometry
  apply NatCutHeads.value_ext
  intro d site
  change (head.natMember.pull scope ctx.geometry.code).number site = input.number site
  exact (Scoped.Read.pull_number ctx.target ctx.geometry.code head.natMember site).trans
    ((NatCutHeads.variableSpine_number host recognizer decls 0 head.inputAt head.recognized
      (input.value.member.apply site)).trans (Nat.add_zero _))

/-- A checked recursor on the newest natural variable is initially
    mixed, then a genuine second cut selects the supplied constructor
    at the final scope while preserving its whole inferred formation. -/
theorem assignment_late (word : LexicalTerm n scope.dimensionCount) (input : Scoped.Read scope)
    {d : Nat} (site : c.At d) (constructor : UniformNatHead.ConstructorCase input)
    (generators : ContextualNatReplay.Generators) (probes : FiniteGenerators c)
    (available : generators.atScope scope = some probes) :
    EarlierMixed (afterAssignment head word input).chain head.natMember ∧
      readPrefix host recognizer generators (beforeAssignment head).written = none ∧
      ∃ result, readPrefix host recognizer generators (afterAssignment head word input).written = some result ∧
        result.source = (afterAssignment head word input).compiled ∧
        result.reduct.inferredMember = result.source.inferredMember := by
  let prior := beforeAssignment head
  let last := afterAssignment head word input
  let geometry := (NatCutHeads.assignment decls word input).geometry
  have mixed := beforeAssignment_mixed head site
  have finalActive : UniformNatHead.ConstructorCase last.moved := by
    unfold UniformNatHead.ConstructorCase at constructor ⊢
    change (afterAssignment head word input).moved.value = _ ∨ _
    rwa [afterAssignment_value]
  exact ⟨only_last prior scope decls geometry mixed,
    readPrefix_late prior scope decls geometry generators probes available mixed finalActive⟩

end Assignment

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.WrittenNatRegistration
