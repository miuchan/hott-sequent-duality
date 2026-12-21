import CubicalSignatureComputationScopes
import CubicalSignatureComputedBatches
import CubicalSignatureGeneratedReflexiveCompanions

namespace NatCubical.Glue.Sections.SignatureGeneratedComputations

open SignatureIdentityCompiler
open SignatureBasedJReplay (CheckedJ CheckedBeta)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open SignatureComputedBatches (Batch)

universe m u

section Reading

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget records (domains.templates C))
  {Value : Context.{u} → Type (u+2)} (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (adapter : SignatureCompleteTerms.Adapter Value)
  {Γ : Context.{u}} (locals : List (Value Γ))

local notation "Lexical" => SignatureCompleteTerms.elaborate registry environment external full supplier adapter Γ locals

/-- The shape is the original written occurrence. The reading retains
the actual checker result of that occurrence, including its motive. -/
inductive Reading : Occurrence registry → Type (max m (u+2)) where
  | elimination {point motive method endpoint proof output}
      (checked : CheckedJ registry environment external full supplier adapter locals point motive method endpoint proof output) :
      Reading (.j point motive method endpoint proof)
  | computation {point motive method output}
      (checked : CheckedBeta registry environment external full supplier adapter locals point motive method output) :
      Reading (.jBeta point motive method)

namespace Reading

variable {environment external full supplier adapter locals} {occurrence : Occurrence registry}

def lexicalValue (reading : Reading environment external full supplier adapter locals occurrence) : Value Γ :=
  match reading with
  | .elimination (output := output) _ => output
  | .computation (output := output) _ => output

theorem lexical_exact (reading : Reading environment external full supplier adapter locals occurrence) :
    Lexical occurrence.raw = some reading.lexicalValue := by
  cases reading with
  | elimination checked => exact (SignatureBasedJReplay.j_exact registry environment external full supplier adapter).mpr ⟨checked⟩
  | computation checked => exact (SignatureBasedJReplay.jBeta_exact registry environment external full supplier adapter).mpr ⟨checked⟩

/-- The checked motive, method, and path data are fixed by the actual
reader equations. The recovery of a witness makes no additional choice
of a computation. -/
theorem unique (first next : Reading environment external full supplier adapter locals occurrence) :
    first = next := by
  have valueEq := Option.some.inj (first.lexical_exact.symm.trans next.lexical_exact)
  cases first with
  | elimination first =>
    cases next with
    | elimination next =>
      dsimp only [lexicalValue] at valueEq
      cases valueEq
      rcases first with ⟨inputs, endpoint, endpointRead, proof, proofRead, kernel, kernelRead, outputEq⟩
      rcases next with ⟨inputs', endpoint', endpointRead', proof', proofRead', kernel', kernelRead', outputEq'⟩
      obtain rfl := SignatureBasedJReplay.Inputs.unique registry environment external full supplier adapter inputs inputs'
      obtain rfl := Option.some.inj (endpointRead.symm.trans endpointRead')
      obtain rfl := Option.some.inj (proofRead.symm.trans proofRead')
      obtain rfl := Option.some.inj (kernelRead.symm.trans kernelRead')
      rfl
  | computation first =>
    cases next with
    | computation next =>
      dsimp only [lexicalValue] at valueEq
      cases valueEq
      obtain ⟨inputs, outputEq⟩ := first
      obtain ⟨inputs', outputEq'⟩ := next
      obtain rfl := SignatureBasedJReplay.Inputs.unique registry environment external full supplier adapter inputs inputs'
      rfl

def target (reading : Reading environment external full supplier adapter locals occurrence) : Context.{u} :=
  match reading with
  | .elimination checked => checked.inputs.motiveJudgement.family.family.total
  | .computation checked => checked.inputs.motiveJudgement.family.family.total

def binder (reading : Reading environment external full supplier adapter locals occurrence) : Binder Γ :=
  match reading with
  | .elimination checked => checked.inputs.binder
  | .computation checked => checked.inputs.binder

def motive (reading : Reading environment external full supplier adapter locals occurrence) : MotiveJudgement reading.binder :=
  match reading with
  | .elimination checked => checked.inputs.motiveJudgement
  | .computation checked => checked.inputs.motiveJudgement

theorem target_family (reading : Reading environment external full supplier adapter locals occurrence) :
    reading.target = reading.motive.family.family.total := by
  cases reading <;> rfl

open ConstructorIdentityIntegration

/-- When the read motive is the code of a specified small sort, its
map to that sort is the canonical projection of the decoded pullback. -/
def interpretNamedSort (reading : Reading environment external full supplier adapter locals occurrence)
    (sort : Fibrant.{0,u} Russell.terminalContext)
    (code : reading.motive.code = MemberInput.typeCode sort reading.binder.scope) :
    Map reading.target sort.family.total :=
  let displayed := congrArg (fun name => (Russell.decodeFibrant name).family.total) code
  cast (congrArg (fun context => Map context sort.family.total) (reading.target_family.trans displayed).symm)
    (MemberInput.realized (Γ := reading.binder.scope) sort).value

/-- Use the actual compiled eliminator or the actual propositional
computation cube. The result degree is inferred by the written form. -/
def evaluate (reading : Reading environment external full supplier adapter locals occurrence)
    {carrier : Presheaf.{m}} (interpretation : Map reading.target carrier) (parameter : Γ.At d) :
    carrier.At (occurrence.degree d) :=
  match reading with
  | .elimination checked =>
    SignatureComputedBasedRows.elimination checked.inputs.motiveJudgement interpretation
      checked.kernel.arguments checked.kernel.expression parameter
  | .computation checked =>
    SignatureComputedBasedRows.computation checked.inputs.motiveJudgement interpretation
      (.computation checked.inputs.motiveJudgement checked.inputs.bodyExpr checked.inputs.methodExpr) parameter

end Reading

/-- Run the original lexical checker and recover its exact based
reading. A failing lexical check produces no computation assignment. -/
noncomputable def read : (occurrence : Occurrence registry) →
    Option (Reading environment external full supplier adapter locals occurrence)
  | .j point motive method endpoint proof =>
      (Lexical (.j point motive method endpoint proof)).attach.map fun found =>
        .elimination (Classical.choice ((SignatureBasedJReplay.j_exact registry environment external full supplier adapter).mp found.property))
  | .jBeta point motive method =>
      (Lexical (.jBeta point motive method)).attach.map fun found =>
        .computation (Classical.choice ((SignatureBasedJReplay.jBeta_exact registry environment external full supplier adapter).mp found.property))

theorem read_exact (occurrence : Occurrence registry) :
    ((read environment external full supplier adapter locals occurrence).map Reading.lexicalValue) =
      Lexical occurrence.raw := by
  cases occurrence with
  | j point motive method endpoint proof =>
    cases checked : Lexical (.j point motive method endpoint proof) with
    | none =>
      simp only [read, Occurrence.raw, Option.attach_eq_none_iff.mpr checked, Option.map_none, checked]
    | some output =>
      simp only [read, Occurrence.raw, Option.attach_eq_some _ ⟨output, checked⟩, Option.map_some,
        Reading.lexicalValue]
      exact checked.symm
  | jBeta point motive method =>
    cases checked : Lexical (.jBeta point motive method) with
    | none =>
      simp only [read, Occurrence.raw, Option.attach_eq_none_iff.mpr checked, Option.map_none, checked]
    | some output =>
      simp only [read, Occurrence.raw, Option.attach_eq_some _ ⟨output, checked⟩, Option.map_some,
        Reading.lexicalValue]
      exact checked.symm

/-- The automatic recovery replays the very same certified reading. -/
theorem read_replay {occurrence : Occurrence registry}
    (selected : Reading environment external full supplier adapter locals occurrence) :
    read environment external full supplier adapter locals occurrence = some selected := by
  cases found : read environment external full supplier adapter locals occurrence with
  | none =>
    have exactValue := read_exact environment external full supplier adapter locals occurrence
    rw [found, Option.map_none, selected.lexical_exact] at exactValue
    cases exactValue
  | some actual =>
    exact congrArg some (actual.unique selected)

end Reading

section Generated

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
  {Index : Type m} (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)

def declaredHead (position : Index) : Head J :=
  ⟨(sites position).parameters.inputs, (sites position).resultSort, (sites position).degree⟩

variable {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}

/-- The operation and its printed name are taken from the compiled
header. The equation records the inferred input and result profiles. -/
structure Placement (header : Table.Checked sorts table) where
  name : Index → Table.HeadName (RootLabel := Label) (Token := Token)
  reference : ∀ position, header.names.Reference (name position)
  profile : ∀ position, header.signature.head (reference position).val = declaredHead sites position

namespace Placement

def standalone (header : Table.Checked sorts (Allocated.table (Token := Token) sites))
    (same : header = Allocated.checked sites) : Placement sites header := by
  subst header
  exact ⟨Allocated.name, Allocated.reference sites, Allocated.head_exact sites⟩

def appended (before : Table.Checked sorts table)
    (header : Table.Checked sorts (Table.append table (Allocated.table (Token := Token) sites)))
    (same : header = Allocated.appendedHeader sites before) : Placement sites header := by
  subst header
  exact ⟨fun position => Table.newName (Allocated.name position),
    Allocated.appended_reference sites before, Allocated.appended_head_exact sites before⟩

end Placement

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget records (domains.templates C))
  {Value : Context.{u} → Type (u+2)} (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (adapter : SignatureCompleteTerms.Adapter Value)
  (X : Diagram.{m,m,m} J)

/-- The runtime supplies ordinary scope valuations and a map into the
declared sort from the motive actually returned by the lexical checker.
The computed rows are constructed from those readings. -/
structure Runtime where
  locals : ∀ position, List (Value (sites position).context)
  Parameter : Index → Type m
  point : ∀ position, Parameter position → (sites position).context.At (sites position).parameter.1
  inputs : ∀ position, Parameter position → (sites position).parameters.inputs.scope.Env X
  interpretation : ∀ position
    (reading : Reading environment external full supplier adapter (locals position) (sites position).source),
    Map reading.target (X.carrier (sites position).resultSort)

namespace Runtime

variable {sites environment external full supplier adapter X}
  (runtime : Runtime sites environment external full supplier adapter X)

abbrev Readings :=
  ∀ position, Reading environment external full supplier adapter (runtime.locals position) (sites position).source

noncomputable abbrev readAt (position : Index) :=
  read environment external full supplier adapter (runtime.locals position) (sites position).source

noncomputable def check : Option runtime.Readings := by
  classical
  exact if existsAt : ∀ position, (runtime.readAt position).isSome
    then some (fun position => (runtime.readAt position).get (existsAt position)) else none

theorem check_iff :
    runtime.check.isSome ↔
      ∀ position, (SignatureCompleteTerms.elaborate registry environment external full supplier adapter
        (sites position).context (runtime.locals position) (sites position).source.raw).isSome := by
  have each : ∀ position, (runtime.readAt position).isSome ↔
      (SignatureCompleteTerms.elaborate registry environment external full supplier adapter
        (sites position).context (runtime.locals position) (sites position).source.raw).isSome := by
    intro position
    have same := read_exact environment external full supplier adapter (runtime.locals position) (sites position).source
    have output : (runtime.readAt position).isSome =
        (SignatureCompleteTerms.elaborate registry environment external full supplier adapter
          (sites position).context (runtime.locals position) (sites position).source.raw).isSome :=
      by simpa only [Option.isSome_map] using congrArg Option.isSome same
    exact (congrArg (· = true) output).to_iff
  have gate : runtime.check.isSome ↔ ∀ position, (runtime.readAt position).isSome := by
    classical
    unfold check
    split <;> simp_all
  exact gate.trans (forall_congr' each)

theorem check_reads {selected : runtime.Readings} (found : runtime.check = some selected) (position : Index) :
    runtime.readAt position = some (selected position) := by
  classical
  unfold check at found
  split at found
  · have atSite := congrFun (Option.some.inj found) position
    exact ((Option.some_get _).symm).trans (congrArg some atSite)
  · cases found

theorem check_replay (selected : runtime.Readings) : runtime.check = some selected := by
  classical
  unfold check
  have available : ∀ position, (runtime.readAt position).isSome :=
    fun position => Option.isSome_of_eq_some (read_replay environment external full supplier adapter _ (selected position))
  rw [dite_eq_left available]
  exact congrArg some (funext fun position =>
    Option.get_of_eq_some _ (read_replay environment external full supplier adapter _ (selected position)))

variable {sortEq : DecidableEq J.Obj} {body : Independent.Body (J := J) table}
  (accepted : AdaptiveSequential.Compiled C sorts sortEq body) (placement : Placement sites accepted.headers)

/-- Each row is computed using the lexical reading at that site and
placed at its inferred, actually checked operation. -/
def toBatch (selected : runtime.Readings) : Batch accepted X where
  Site := Index
  Parameter := runtime.Parameter
  operation := fun position => (placement.reference position).val
  inputs position point :=
    (congrArg Head.inputs (placement.profile position).symm) ▸ runtime.inputs position point
  value position point :=
    let reading := selected position
    (placement.profile position).symm ▸
      reading.evaluate (runtime.interpretation position reading) (runtime.point position point)

noncomputable def install : Option (Batch accepted X) :=
  runtime.check.map (runtime.toBatch accepted placement)

theorem install_iff :
    (runtime.install accepted placement).isSome ↔
      ∀ position, (SignatureCompleteTerms.elaborate registry environment external full supplier adapter
        (sites position).context (runtime.locals position) (sites position).source.raw).isSome := by
  rw [install, Option.isSome_map]
  exact runtime.check_iff

theorem installed_readings {batch : Batch accepted X} (found : runtime.install accepted placement = some batch) :
    ∃ selected : runtime.Readings, runtime.check = some selected ∧ batch = runtime.toBatch accepted placement selected :=
  let ⟨readings, checked, same⟩ := Option.map_eq_some_iff.mp found
  ⟨readings, checked, same.symm⟩

theorem install_replay (selected : runtime.Readings) :
    runtime.install accepted placement = some (runtime.toBatch accepted placement selected) := by
  rw [install, runtime.check_replay selected, Option.map_some]

end Runtime

section Compiler

variable {sortEq : DecidableEq J.Obj} {sites environment external full supplier adapter X}
  (runtime : Runtime sites environment external full supplier adapter X)

theorem standalone_header
    {body : Independent.Body (J := J) (Allocated.table (Token := Token) sites)}
    (accepted : AdaptiveSequential.Compiled C sorts sortEq body) :
    accepted.headers = Allocated.checked sites :=
  Option.some.inj ((Table.check_replay sorts _ DeclarativeRaw.Assembly.classical
    DeclarativeRaw.Assembly.classical_complete accepted.headers).symm.trans
      (Allocated.check_replay sites DeclarativeRaw.Assembly.classical DeclarativeRaw.Assembly.classical_complete))

/-- Compile the actual generated header and guarded body, then install
the read values at the inferred operation addresses. -/
noncomputable def Runtime.compile (body : Independent.Body (J := J) (Allocated.table (Token := Token) sites))
    (sortEq : DecidableEq J.Obj) :
    Option ((accepted : AdaptiveSequential.Compiled C sorts sortEq body) × Batch accepted X) := do
  let accepted ← AdaptiveSequential.check body C sorts sortEq
  let batch ← runtime.install accepted (Placement.standalone sites accepted.headers (standalone_header accepted))
  return ⟨accepted, batch⟩

theorem Runtime.compile_iff (body : Independent.Body (J := J) (Allocated.table (Token := Token) sites))
    (sortEq : DecidableEq J.Obj) :
    (runtime.compile body sortEq).isSome ↔
      (AdaptiveSequential.check body C sorts sortEq).isSome ∧
      ∀ position, (SignatureCompleteTerms.elaborate registry environment external full supplier adapter
        (sites position).context (runtime.locals position) (sites position).source.raw).isSome := by
  unfold Runtime.compile
  cases found : AdaptiveSequential.check body C sorts sortEq with
  | none => simp
  | some accepted =>
    let chosen := Placement.standalone sites accepted.headers (standalone_header accepted)
    rw [← runtime.install_iff accepted chosen]
    change (Option.bind (runtime.install accepted chosen) (fun batch => some
      (⟨accepted, batch⟩ : (read : AdaptiveSequential.Compiled C sorts sortEq body) × Batch read X))).isSome ↔ _
    cases runtime.install accepted chosen <;> simp

theorem Runtime.compile_replay
    {body : Independent.Body (J := J) (Allocated.table (Token := Token) sites)}
    (accepted : AdaptiveSequential.Compiled C sorts sortEq body) (selected : runtime.Readings) :
    runtime.compile body sortEq = some ⟨accepted,
      runtime.toBatch accepted (Placement.standalone sites accepted.headers (standalone_header accepted)) selected⟩ := by
  unfold Runtime.compile
  rw [AdaptiveSequential.check_replay body accepted]
  change (runtime.install accepted (Placement.standalone sites accepted.headers (standalone_header accepted))).bind _ = _
  rw [runtime.install_replay]
  rfl

variable (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  (additions : Additions (J := J) earlier.table (Allocated.table sites))

/-- The continuation of a successful adaptive append can install every
generated value at the actual tagged fresh name of that result. -/
noncomputable def Runtime.installAppend (evidence : (Allocated.request sites earlier additions).Evidence) :
    Option (Batch ((Allocated.request sites earlier additions).next evidence).compiled X) :=
  let accepted := ((Allocated.request sites earlier additions).next evidence).compiled
  runtime.install accepted (Placement.appended sites earlier.compiled.headers accepted.headers
    (Allocated.admitted_header sites earlier additions evidence))

theorem Runtime.installAppend_iff (evidence : (Allocated.request sites earlier additions).Evidence) :
    (runtime.installAppend earlier additions evidence).isSome ↔
      ∀ position, (SignatureCompleteTerms.elaborate registry environment external full supplier adapter
        (sites position).context (runtime.locals position) (sites position).source.raw).isSome :=
  runtime.install_iff _ _

end Compiler

end Generated

section ScopeDiscovery

open SignatureComputationScopes (State follow Reads follow_checked)

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {adapter : SignatureCompleteTerms.Adapter Value}
  {root : SignatureCompleteTerms.Raw registry} (initial : State Value)
  (checked : Reads registry environment external full supplier adapter initial root)

include checked in
private theorem scope_available (address : Address root) :
    (follow registry environment external full supplier adapter initial address.2).isSome := by
  obtain ⟨_, found, _⟩ := follow_checked registry environment external full supplier adapter initial address.2 checked
  exact Option.isSome_of_eq_some found

/-- Read each local context from the original checked root and its
actual path through the binders. -/
def pathState (address : Address root) : State Value :=
  (follow registry environment external full supplier adapter initial address.2).get (scope_available initial checked address)

theorem path_lexical (address : Address root) :
    Reads registry environment external full supplier adapter (pathState initial checked address) address.1.raw := by
  obtain ⟨entered, found, reads⟩ := follow_checked registry environment external full supplier adapter initial address.2 checked
  have same : pathState initial checked address = entered := Option.get_of_eq_some _ found
  exact same.symm ▸ reads

variable {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}

/-- The remaining declaration data concerns the actual recovered
scope. It describes its retained inputs, result sort and cube chart. -/
structure ScopedProfile (scope : State Value) where
  parameter : (degree : Nat) × scope.context.At degree
  resultToken : SortLabel
  resultSort : J.Obj
  sortRead : sorts.denotes resultToken resultSort
  parameters : Parameters (VarLabel := VarLabel) sorts (Prefix.empty J)

variable (selected : Address root → Prop)

set_option hygiene false in
local notation "Positions" => {address : Address root // selected address}

variable (profile : ∀ position : Positions,
  ScopedProfile (VarLabel := VarLabel) (sorts := sorts) (pathState initial checked position.val))

def scopedSites (position : Positions) : Site (VarLabel := VarLabel) sorts registry :=
  ⟨position.val.1, (pathState initial checked position.val).context, (profile position).parameter,
    (profile position).resultToken, (profile position).resultSort, (profile position).sortRead, (profile position).parameters⟩

variable {X : Diagram.{m,m,m} J}
  (parameters : Positions → Type m)
  (point : ∀ position, parameters position →
    (scopedSites initial checked selected profile position).context.At
      (scopedSites initial checked selected profile position).parameter.1)
  (inputs : ∀ position, parameters position → (profile position).parameters.inputs.scope.Env X)
  (interpretation : ∀ position (reading : Reading environment external full supplier adapter
      (pathState initial checked position.val).locals position.val.1),
    Map reading.target (X.carrier (profile position).resultSort))

def scopedRuntime : Runtime (scopedSites initial checked selected profile) environment external full supplier adapter X :=
  ⟨fun position => (pathState initial checked position.val).locals, parameters, point, inputs, interpretation⟩

theorem scopedRuntime_checks :
    (scopedRuntime initial checked selected profile parameters point inputs interpretation).check.isSome := by
  apply (Runtime.check_iff _).mpr
  intro position
  obtain ⟨output, found⟩ := path_lexical initial checked position.val
  exact Option.isSome_of_eq_some found

/-- For selected sites of an already checked root, only the generated
guarded presentation can still reject the combined run. -/
theorem scoped_compile_iff
    (body : Independent.Body (J := J) (Allocated.table (Token := Token) (scopedSites initial checked selected profile)))
    (sortEq : DecidableEq J.Obj) :
    ((scopedRuntime initial checked selected profile parameters point inputs interpretation).compile body sortEq).isSome ↔
      (AdaptiveSequential.check body C sorts sortEq).isSome := by
  let runtime := scopedRuntime initial checked selected profile parameters point inputs interpretation
  have selectedOk := runtime.check_iff.mp (scopedRuntime_checks initial checked selected profile parameters point inputs interpretation)
  exact (runtime.compile_iff body sortEq).trans ⟨And.left, fun guarded => ⟨guarded, selectedOk⟩⟩

end ScopeDiscovery

section CompanionAllocation

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}

def Occurrence.IsBeta : Occurrence registry → Prop
  | .j .. => False
  | .jBeta .. => True

def Occurrence.reflexiveCompanion : (source : Occurrence registry) → source.IsBeta → Occurrence registry
  | .j .., impossible => False.elim impossible
  | .jBeta point motive method, _ => SignatureGeneratedReflexiveCompanions.companion point motive method

theorem Occurrence.reflexiveCompanion_degree (source : Occurrence registry) (beta : source.IsBeta) (d : Nat) :
    (source.reflexiveCompanion beta).degree d = source.degree d - 1 := by
  cases source with
  | j => exact False.elim beta
  | jBeta => exact (Nat.add_sub_cancel d 1).symm

variable {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
  {Index : Type m} (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)

abbrev CompanionAddresses := Index ⊕ {position : Index // (sites position).source.IsBeta}

/-- Original sites retain their profiles. Each beta site also has its
reflexive companion at a distinct tagged address. -/
def withCompanions : CompanionAddresses sites → Site (VarLabel := VarLabel) sorts registry
  | .inl position => sites position
  | .inr ⟨position, beta⟩ =>
    let original := sites position
    {original with source := original.source.reflexiveCompanion beta}

theorem companion_site_degree (position : {position : Index // (sites position).source.IsBeta}) :
    (withCompanions sites (.inr position)).degree = (sites position.val).degree - 1 :=
  (sites position.val).source.reflexiveCompanion_degree position.property (sites position.val).parameter.1

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {adapter : SignatureCompleteTerms.Adapter Value}
  (locals : ∀ position, List (Value (sites position).context))
  (selected : ∀ position, Reading environment external full supplier adapter (locals position) (sites position).source)

def companionLocals : ∀ position : CompanionAddresses sites, List (Value (withCompanions sites position).context)
  | .inl position => locals position
  | .inr position => locals position.val

/-- A successfully checked beta supplies the actual lexical reading of
its synthesized companion in the same recovered context. -/
theorem companion_reading {Γ : Context.{u}} {locals : List (Value Γ)} {source : Occurrence registry}
    (original : Reading environment external full supplier adapter locals source) (beta : source.IsBeta)
    (reflexive : ∀ code : Map Γ russellUniverse.{u}, environment.localCompiler.identity.converts code code)
    (reflects : ∀ core : SignatureSurface.Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core) :
    Nonempty (Reading environment external full supplier adapter locals (source.reflexiveCompanion beta)) := by
  cases original with
  | elimination _ => exact False.elim beta
  | computation checked =>
    obtain ⟨read⟩ := SignatureGeneratedReflexiveCompanions.Companion.available checked reflexive reflects
    exact ⟨.elimination read.checked⟩

variable (reflexive : ∀ position (code : Map (sites position).context russellUniverse.{u}),
    environment.localCompiler.identity.converts code code)
  (reflects : ∀ position (core : SignatureSurface.Synthesized (sites position).context),
    adapter.eraseCore (adapter.reflect core) = some core)

/-- The source-selected readings and their derived companions can
be used directly in the simultaneous computed batch. -/
noncomputable def withCompanionReadings : ∀ position : CompanionAddresses sites,
    Reading environment external full supplier adapter (companionLocals sites locals position)
      (withCompanions sites position).source
  | .inl position => selected position
  | .inr ⟨position, beta⟩ => Classical.choice
    (companion_reading (selected position) beta (reflexive position) (reflects position))

theorem withCompanionReadings_replay (position : CompanionAddresses sites) :
    read environment external full supplier adapter (companionLocals sites locals position) (withCompanions sites position).source =
      some (withCompanionReadings sites locals selected reflexive reflects position) :=
  read_replay environment external full supplier adapter _ _

end CompanionAllocation

end NatCubical.Glue.Sections.SignatureGeneratedComputations
