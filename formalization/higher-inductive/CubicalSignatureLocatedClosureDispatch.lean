import CubicalSignatureComputationPositionCompose
import CubicalSignatureLocatedCallReader
import CubicalSignatureLocatedFiniteCall
import CubicalSignatureFiniteCallPositions
import CubicalSignatureOutputClosureMethods

namespace NatCubical.Glue.Sections.SignatureLocatedClosureDispatch

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations (Occurrence Position NoFiniteCall)
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)
open SignatureIntrinsicBoundaries (Local Symbolic)
open SignatureSymbolicClosures (Closure)

universe m u

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table) {target : DemandScope.{m,m,m} J}
  (names : Names VarLabel target.Variable)
  {native : InterleavedSignature J} (registry : HeadResolution.Registry native)

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "Stack" => List (Option (Closure header names))

variable (root : Raw)

/-- An unchanged subtree can be read by an existing closure checker.
Its ordinary code and pending functions live in the selected target header. -/
abbrev BaseReader := ∀ {node : Raw}, Position root node → Stack → Option (Closure header names)

/-- A generated computation is selected at its original typed position.
Different appearances of identical written syntax have different positions. -/
abbrev LeafReader :=
  ∀ occurrence : Occurrence registry, Position root occurrence.raw → Stack → Option (Local header names)

variable (base : BaseReader header names registry root) (resolve : LeafReader header names registry root)

def noCalls : CallReader header registry := ⟨fun _ _ => none⟩

/-- Follow the original application and binding edges while producing
symbols in the target header, including newly generated operations. -/
inductive Dispatches : ∀ {node : Raw}, Position root node → Stack → Closure header names →
    (calls : CallReader header registry := noCalls header registry) →
    (finite : FiniteNumberingReader registry := noFiniteNumbering registry) → Prop where
  | localVar {calls finite entries index closure} {position : Position root (.localVar index)}
      (found : entries[index]? = some (some closure)) :
      Dispatches position entries closure calls finite
  | unchanged {calls finite entries node closure} {position : Position root node}
      (clean : NoFiniteCall node)
      (found : base position entries = some closure) :
      Dispatches position entries closure calls finite
  | based {calls entries} {occurrence : Occurrence registry} {position : Position root occurrence.raw}
      {settled : Local header names} (found : resolve occurrence position entries = some settled) {finite} :
      Dispatches position entries (.direct settled.2.2) calls finite
  | letE {calls finite entries binding body closure next} {position : Position root (.letE binding body)}
      (bound : Dispatches (.descend position .letValue) entries closure calls finite)
      (result : Dispatches (.descend position .letBody) (some closure :: entries) next calls finite) :
      Dispatches position entries next calls finite
  | letUnrepresented {calls finite entries binding body next} {position : Position root (.letE binding body)}
      (result : Dispatches (.descend position .letBody) (none :: entries) next calls finite) :
      Dispatches position entries next calls finite
  | positiveApply {calls finite entries function argument closure operand normal next}
      {position : Position root (.positiveApply function argument)}
      (fn : Dispatches (.descend position .positiveFunction) entries closure calls finite)
      (arg : Dispatches (.descend position .positiveArgument) entries operand calls finite)
      (read : operand.readback = some normal)
      (cut : Closure.Positive closure normal next) :
      Dispatches position entries next calls finite
  | externalApply {calls finite entries function token closure next}
      {position : Position root (.externalApply function token)}
      (fn : Dispatches (.descend position .externalFunction) entries closure calls finite)
      (cut : Closure.ExternalSmall closure token next) :
      Dispatches position entries next calls finite
  | externalLargeApply {calls finite entries function token closure next}
      {position : Position root (.externalLargeApply function token)}
      (fn : Dispatches (.descend position .externalLargeFunction) entries closure calls finite)
      (cut : Closure.External closure token next) :
      Dispatches position entries next calls finite

  | call {calls finite entries head labels}
      {operands : ∀ selected : Resolved registry head labels, Slot selected.val → Raw}
      {position : Position root (.call head labels operands)}
      (call : LocatedCall calls position)
      {closures : Slot call.selected.val → Closure header names}
      (terms : CallReference.Operands (joined := header) (names := names) (selected := call.selected))
      (children : ∀ slot, Dispatches (call.operandPosition slot) entries (closures slot) calls finite)
      (reads : ∀ slot, (closures slot).readback = some ⟨_, _, terms slot⟩) :
      Dispatches position entries (.direct (call.reference.symbolic terms)) calls finite

  | finiteCall {calls finite entries head labels count}
      {operands : Fin count → Raw}
      {position : Position root (.finiteCall head labels count operands)}
      (call : LocatedFiniteCall calls finite position)
      {closures : Slot call.selected.val → Closure header names}
      (terms : CallReference.Operands (joined := header) (names := names) (selected := call.selected))
      (children : ∀ slot, Dispatches (call.operandPosition slot) entries (closures slot) calls finite)
      (reads : ∀ slot, (closures slot).readback = some ⟨_, _, terms slot⟩) :
      Dispatches position entries (.direct (call.reference.symbolic terms)) calls finite

  | refl {calls finite entries point closure i d}
      {position : Position root (.refl point)} {term : Symbolic header names i d}
      (child : Dispatches (.descend position .reflPoint) entries closure calls finite)
      (settled : closure.readback = some ⟨i, d, term⟩) :
      Dispatches position entries (.direct term.refl) calls finite

/-- At a visited finite call the exact registered numbering is mandatory,
even if the fallback reader can produce an old symbolic closure. -/
theorem Dispatches.finite_requires_numbering {calls : CallReader header registry}
    {finite : FiniteNumberingReader registry} {entries : Stack} {head labels count}
    {operands : Fin count → Raw} {position : Position root (.finiteCall head labels count operands)}
    {closure : Closure header names}
    (derivation : Dispatches header names registry root base resolve position entries closure calls finite) :
    Nonempty (LocatedFiniteCall calls finite position) := by
  have detects {node : Raw} {path : Position root node} {closed : Closure header names}
      (read : Dispatches header names registry root base resolve path entries closed calls finite)
      (shape : node = .finiteCall head labels count operands) (same : HEq path position) :
      Nonempty (LocatedFiniteCall calls finite position) := by
    cases read with
    | unchanged clean _ =>
      cases shape
      exact False.elim clean.finiteCall
    | @based _ _ occurrence _ _ _ => cases occurrence <;> cases shape
    | finiteCall call =>
      cases shape
      cases eq_of_heq same
      exact ⟨call⟩
    | localVar | letE | letUnrepresented | positiveApply | externalApply | externalLargeApply | call | refl =>
      cases shape
  exact detects derivation rfl HEq.rfl

/-- Reflect the generated reading selected at the original reflexivity
operand. The result retains both the exact address and the original grade. -/
theorem Dispatches.refl_of_selected {calls : CallReader header registry} {finite : FiniteNumberingReader registry}
    {entries : Stack} {occurrence : Occurrence registry} {position : Position root (.refl occurrence.raw)}
    {settled : Local header names}
    (found : resolve occurrence (.descend position .reflPoint) entries = some settled) :
    Dispatches header names registry root base resolve position entries (.direct settled.2.2.refl) calls finite :=
  .refl (.based found) rfl

/-- The selected derivation retains the actual computation positions and
the exact ordinary body at the grade requested by the enclosing guard. -/
structure SupportedBy {node : Raw} (position : Position root node) (entries : Stack) (i : J.Obj) (d : Nat)
    (calls : CallReader header registry) (finite : FiniteNumberingReader registry) where
  closure : Closure header names
  derives : Dispatches header names registry root base resolve position entries closure calls finite
  body : Symbolic header names i d
  readback : closure.readback = some ⟨i, d, body⟩

abbrev Supported {node : Raw} (position : Position root node) (entries : Stack) (i : J.Obj) (d : Nat)
    (calls : CallReader header registry := noCalls header registry)
    (finite : FiniteNumberingReader registry := noFiniteNumbering registry) :=
  SupportedBy header names registry root base resolve position entries i d calls finite

/-- The ordinary bodies at this grade that have a full located
derivation. The predicate refers to the body independently of the
type of the callbacks used to justify it. -/
def SupportsBody {node : Raw} (position : Position root node) (entries : Stack) {i : J.Obj} {d : Nat}
    (calls : CallReader header registry) (finite : FiniteNumberingReader registry)
    (body : Symbolic header names i d) : Prop :=
  ∃ reading : Supported header names registry root base resolve position entries i d calls finite,
    reading.body = body

private noncomputable def chooseBody {Body : Type m} (supported : Body → Prop) : Option {body // supported body} := by
  classical
  exact if present : ∃ body, supported body then
    some ⟨Classical.choose present, Classical.choose_spec present⟩
  else none

/-- Choose an ordinary body from the supported set at this grade, and
then recover a full located derivation of that same body. -/
noncomputable def compile {node : Raw} (position : Position root node) (entries : Stack) (i : J.Obj) (d : Nat)
    (calls : CallReader header registry := noCalls header registry)
    (finite : FiniteNumberingReader registry := noFiniteNumbering registry) :
    Option (Supported header names registry root base resolve position entries i d calls finite) :=
  (chooseBody (SupportsBody header names registry root base resolve position entries calls finite
    (i := i) (d := d))).map fun body => Classical.choose body.property

private theorem compile_body_eq {node : Raw} (position : Position root node) (entries : Stack) (i : J.Obj) (d : Nat)
    (calls : CallReader header registry) (finite : FiniteNumberingReader registry) :
    (compile header names registry root base resolve position entries i d calls finite).map SupportedBy.body =
      (chooseBody (SupportsBody header names registry root base resolve position entries calls finite
        (i := i) (d := d))).map Subtype.val := by
  unfold compile
  cases chooseBody (SupportsBody header names registry root base resolve position entries calls finite
    (i := i) (d := d)) with
  | none => rfl
  | some chosen => exact congrArg some (Classical.choose_spec chosen.property)

theorem compile_iff {node : Raw} (position : Position root node) (entries : Stack) (i : J.Obj) (d : Nat)
    (calls : CallReader header registry := noCalls header registry)
    (finite : FiniteNumberingReader registry := noFiniteNumbering registry) :
    (compile header names registry root base resolve position entries i d calls finite).isSome ↔
      Nonempty (Supported header names registry root base resolve position entries i d calls finite) := by
  classical
  unfold compile chooseBody
  split
  · rename_i present
    obtain ⟨_, reading, _⟩ := present
    exact ⟨fun _ => ⟨reading⟩, fun _ => rfl⟩
  · rename_i absent
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨reading⟩
      exact (absent ⟨reading.body, reading, rfl⟩).elim

/-- Two runs over the same typed header choose the very same ordinary
body if they justify the same candidates. The callback evidence
recovered for a chosen body may depend on the particular run. -/
theorem compile_body_reindex {node : Raw} (position : Position root node) (entries : Stack) (i : J.Obj) (d : Nat)
    (calls : CallReader header registry) (finite : FiniteNumberingReader registry)
    {nextRoot nextNode : Raw} (nextBase : BaseReader header names registry nextRoot)
    (nextResolve : LeafReader header names registry nextRoot)
    (nextPosition : Position nextRoot nextNode) (nextEntries : Stack)
    (nextCalls : CallReader header registry) (nextFinite : FiniteNumberingReader registry)
    (same : ∀ body : Symbolic header names i d,
      SupportsBody header names registry root base resolve position entries calls finite body ↔
        SupportsBody header names registry nextRoot nextBase nextResolve nextPosition nextEntries nextCalls nextFinite body) :
    (compile header names registry root base resolve position entries i d calls finite).map SupportedBy.body =
      (compile header names registry nextRoot nextBase nextResolve nextPosition nextEntries i d nextCalls nextFinite).map SupportedBy.body := by
  rw [compile_body_eq, compile_body_eq]
  have predicates := funext fun body => propext (same body)
  rw [predicates]

section ReflexivityLicensing

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (domains : Signature.Domains header.signature)
  (available : DemandTest (header.signature.profile C) target → Prop)

/-- Reflexivity adds no guard obligations to its retained operand. -/
theorem refl_licensed_iff {i d} (term : Symbolic header names i d) :
    term.refl.code.Licensed domains C available ↔ term.code.Licensed domains C available := by
  change (Signature.Code.restrict BoundSides.CubeSub.weaken term.code).Licensed domains C available ↔ _
  constructor
  · intro licensed
    have operand {i d} {code : Signature.Code header.signature target i d}
        (check : code.Licensed domains C available) :
        match code with
        | .restrict _ body => body.Licensed domains C available
        | _ => True := by
      cases check with
      | restrict _ child => exact child
      | _ => exact True.intro
    exact operand licensed
  · intro licensed
    exact .restrict BoundSides.CubeSub.weaken licensed

end ReflexivityLicensing

section ReflexivityModel

open BoundSides (CubeSub)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {Y : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y)
  (valuation : target.Env Y)

/-- A map of carriers sends the original reflexivity cube to the
degeneracy computed by the symbolic term in the target model. -/
theorem refl_evaluates_mapped {i d} (term : Symbolic header names i d) {source : Presheaf.{m}}
    (map : Map source (Y.carrier i)) (point : source.At d)
    (evaluated : DemandTerm.Eval rows valuation (term.code.lower C) (map.apply point)) :
    DemandTerm.Eval rows valuation (term.refl.code.lower C) (map.apply (source.restrict point CubeSub.weaken)) :=
  (map.natural point CubeSub.weaken) ▸ term.refl_evaluates rows valuation evaluated

end ReflexivityModel

section Unchanged

variable {names} {registry : HeadResolution.Registry header.interleaved}
  (heads : SignatureLexicalBoundaryLowering.HeadNames header registry)
  (rules : SignatureIntrinsicBoundaries.Extension header names registry)
  (rawRoot : SignatureCompleteTerms.Raw registry)

/-- Adapt the already implemented closure normalizer when source and
target headers agree. No generated leaf is resolved by this adapter. -/
noncomputable def unchanged : BaseReader header names registry rawRoot :=
  fun {node} _ entries => (SignatureSymbolicClosures.normalize header names registry heads rules entries node).map
    SignatureSymbolicClosures.Normalized.value

theorem unchanged_exact {node : SignatureCompleteTerms.Raw registry} (position : Position rawRoot node)
    (entries : Stack) {closure : Closure header names}
    (found : unchanged header heads rules rawRoot position entries = some closure) :
    SignatureSymbolicClosures.Dispatches header names registry heads rules entries node closure := by
  obtain ⟨normalized, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact normalized.derives

end Unchanged

end NatCubical.Glue.Sections.SignatureLocatedClosureDispatch

namespace NatCubical.Glue.Sections.SignatureLocatedClosureDispatch

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations (Occurrence Position Child NoFiniteCall)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State stepWithOutput followWithOutput)
open SignatureCompleteSignature (Locals termAdapter)
open SignatureIntrinsicBoundaries (Realizes)
open BoundSides (CubeSub)
open SignatureLexicalBoundaryLowering (Denotes)
open SignatureNestedInfinitary (Resolved)
open SignatureSymbolicClosures (Closure Bindings nativeSmallApply)
open InfinitaryOperands (Slot)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  {header : Table.Checked sorts table} {target : DemandScope.{m,m,m} J}
  {names : Names VarLabel target.Variable}
  {native : InterleavedSignature J} {registry : HeadResolution.Registry native}

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "Stack" => List (Option (Closure header names))

variable {root : Raw} {base : BaseReader header names registry root} {resolve : LeafReader header names registry root}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {nativeDomains : Signature.Domains native.lower} {X Y : Diagram.{m,m,m} J}
  {nativeRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (native.lower.profile C) X}
  {nativeEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} nativeDomains nativeRows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget nativeRows (nativeDomains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry nativeEnvironment Value}
  {output : SignatureCompleteTerms.OutputReader nativeEnvironment Value}
  {domains : Signature.Domains header.signature}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {Γ : Context.{u}} {valuation : target.Env Y} {initial : State.{u} Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter nativeEnvironment.localCompiler.identity external
set_option hygiene false in
local notation "Native" =>
  SignatureCompleteTerms.elaborateWithOutput registry nativeEnvironment external full supplier Adapter output Γ
set_option hygiene false in
local notation "Follow" => followWithOutput registry nativeEnvironment external full supplier Adapter output initial
set_option hygiene false in
local notation "Related" => Bindings header names environment external Γ valuation
set_option hygiene false in
local notation "Interprets" => Closure.Interprets header names environment external Γ valuation

/-- Carry the native constructor row into the target model. The map
must preserve every input and the output, and the two lexical hosts
must agree on observations along that map. -/
structure RowTransport {head : Nat} {labels : List Nat}
    {branch : Resolved registry head labels} (reference : CallReference header branch)
    (nativeRow : nativeRows.Row branch.val)
    (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows) where
  map : DiagramMap X Y
  row : rows.Row reference.reference.val
  inputs : ∀ slot,
    CallReference.input rows reference row slot =
      (map.component ((native.lower.head branch.val).inputs.scope.sort slot)).apply (nativeRows.input nativeRow slot)
  outputAt : CallReference.output rows reference row =
    (map.component (native.lower.head branch.val).sort).apply (nativeRows.output nativeRow)
  observes : ∀ {i d} (core : Synthesized Γ) {cube : (X.carrier i).At d},
    (nativeEnvironment.host Γ).operand core cube →
    (environment.host Γ).operand core ((map.component i).apply cube)

structure CallTransport {calls : CallReader header registry} {head : Nat} {labels : List Nat}
    {written : ∀ branch : Resolved registry head labels, Slot branch.val → Raw}
    {position : Position root (.call head labels written)} (call : LocatedCall calls position)
    (output : SignatureCompleteTerms.OutputReader nativeEnvironment Value)
    (lexical : Locals Γ) (result : Value Γ)
    (cut : LocatedCall.NativeCut (external := external) (full := full) (supplier := supplier)
      call output lexical result)
    (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
    extends RowTransport (nativeEnvironment := nativeEnvironment) (Γ := Γ)
      call.reference (cut.certificate.row full).val environment where
  nativeResult : ∃ core, result.eraseCore = some core ∧
    (nativeEnvironment.host Γ).operand core (nativeRows.output (cut.certificate.row full).val)

/-- Subtree readers and carried constructor rows meet the native
checker at the same reached scope and actual output. -/
structure Soundness
    (base : BaseReader header names registry root) (resolve : LeafReader header names registry root)
    (output : SignatureCompleteTerms.OutputReader nativeEnvironment Value)
    (initial : State.{u} Value) (Γ : Context.{u}) (valuation : target.Env Y)
    (calls : CallReader header registry := noCalls header registry)
    (finite : FiniteNumberingReader registry := noFiniteNumbering registry) : Prop where
  identity : environment.localCompiler.identity = nativeEnvironment.localCompiler.identity
  unchanged : ∀ {node : Raw} (position : Position root node) {entries : Stack}
    {closure : Closure header names} {lexical : Locals Γ} {result : Value Γ},
    NoFiniteCall node → base position entries = some closure → (Follow position) = some ⟨Γ, lexical⟩ →
    Related entries lexical → Native lexical node = some result → Interprets closure result
  based : ∀ (occurrence : Occurrence registry) (position : Position root occurrence.raw) {entries : Stack}
    {settled : SignatureIntrinsicBoundaries.Local header names} {lexical : Locals Γ} {result : Value Γ},
    resolve occurrence position entries = some settled → (Follow position) = some ⟨Γ, lexical⟩ →
    Related entries lexical → Native lexical occurrence.raw = some result →
      Realizes header names environment Γ valuation settled.2.2 result
  reflexivity : ∀ {i d} (core proof : Synthesized Γ) (cube : (Y.carrier i).At d),
    (environment.host Γ).operand core cube → SignatureSurface.Binding.reflectReflexivity core = some proof →
    (environment.host Γ).operand proof ((Y.carrier i).restrict cube CubeSub.weaken)
  call : ∀ {head labels} {written : ∀ branch : Resolved registry head labels, Slot branch.val → Raw}
    (position : Position root (.call head labels written)) (call : LocatedCall calls position)
    {lexical : Locals Γ} {result : Value Γ},
    Follow position = some ⟨Γ, lexical⟩ →
    ∀ cut : LocatedCall.NativeCut (external := external) (full := full) (supplier := supplier)
      call output lexical result,
      Nonempty (CallTransport call output lexical result cut environment)
  finiteCall : ∀ {head labels count} {written : Fin count → Raw}
    (position : Position root (.finiteCall head labels count written)) (call : LocatedFiniteCall calls finite position)
    {lexical : Locals Γ} {result : Value Γ},
    Follow position = some ⟨Γ, lexical⟩ →
    Native lexical (.finiteCall head labels count written) = some result →
    ∃ row : nativeRows.Row call.selected.val,
      (∀ slot, ∃ value core,
        Native lexical (written (call.operandIndex slot)) = some value ∧ value.eraseCore = some core ∧
        (nativeEnvironment.host Γ).operand core (nativeRows.input row slot)) ∧
      (∃ core, result.eraseCore = some core ∧ (nativeEnvironment.host Γ).operand core (nativeRows.output row)) ∧
      Nonempty (RowTransport (nativeEnvironment := nativeEnvironment) (Γ := Γ) call.reference row environment)

private theorem evaluatesAtObservation {i d}
    {term : SignatureIntrinsicBoundaries.Symbolic header names i d} {value : Value Γ}
    {input : (Y.carrier i).At d}
    (realized : Realizes header names environment Γ valuation term value)
    (observed : Denotes header environment value input) :
    DemandTerm.Eval rows valuation (term.code.lower C) input := by
  obtain ⟨cube, evaluated, first, atFirst, denotesFirst⟩ := realized
  obtain ⟨next, atNext, denotesNext⟩ := observed
  cases Option.some.inj (atFirst.symm.trans atNext)
  have firstAt := ((environment.host Γ).read_exact _ _).mpr denotesFirst
  have nextAt := ((environment.host Γ).read_exact _ _).mpr denotesNext
  exact Option.some.inj (firstAt.symm.trans nextAt) ▸ evaluated

/-- Both native constructor forms evaluate through the same carried
row and the recursive evaluations of its actual arguments. -/
private theorem RowTransport.realizes {head labels} {branch : Resolved registry head labels}
    {reference : CallReference header branch} {source : nativeRows.Row branch.val}
    (carried : RowTransport (nativeEnvironment := nativeEnvironment) (Γ := Γ) reference source environment)
    (terms : CallReference.Operands (joined := header) (names := names) (selected := branch))
    (children : ∀ slot, ∃ value core,
      Realizes header names environment Γ valuation (terms slot) value ∧ value.eraseCore = some core ∧
      (nativeEnvironment.host Γ).operand core (nativeRows.input source slot))
    {result : Value Γ}
    (nativeResult : ∃ core, result.eraseCore = some core ∧
      (nativeEnvironment.host Γ).operand core (nativeRows.output source)) :
    Realizes header names environment Γ valuation (reference.symbolic terms) result := by
  refine CallReference.realizes rows valuation reference terms carried.row ?_ ?_
  · intro slot
    obtain ⟨value, core, interpreted, erased, input⟩ := children slot
    exact evaluatesAtObservation interpreted ⟨core, erased, (carried.inputs slot).symm ▸ carried.observes core input⟩
  · obtain ⟨core, erased, observed⟩ := nativeResult
    exact ⟨core, erased, carried.outputAt.symm ▸ carried.observes core observed⟩

private theorem descend_scope {parent child : Raw} {position : Position root parent}
    {edge : Child parent child} {previous next : State.{u} Value}
    (reached : Follow position = some previous)
    (step : stepWithOutput registry nativeEnvironment external full supplier Adapter output previous edge = some next) :
    Follow (.descend position edge) = some next :=
  Option.bind_eq_some_iff.mpr ⟨previous, reached, step⟩

/-- Interpret the located derivation against the actual old output-aware
checker. Let bodies receive the native bound value at the same recorded path. -/
theorem Dispatches.interprets
    {calls : CallReader header registry} {finite : FiniteNumberingReader registry}
    (laws : Soundness (environment := environment) (external := external) (full := full) (supplier := supplier)
      base resolve output initial Γ valuation calls finite)
    {node : Raw} {position : Position root node} {entries : Stack} {closure : Closure header names}
    (derivation : Dispatches header names registry root base resolve position entries closure calls finite)
    {lexical : Locals Γ} {result : Value Γ}
    (reached : Follow position = some ⟨Γ, lexical⟩)
    (captures : Related entries lexical)
    (checked : Native lexical node = some result) :
    Interprets closure result := by
  induction derivation generalizing lexical result with
  | localVar found =>
    obtain ⟨actual, read, agrees⟩ := captures _ _ found
    exact Option.some.inj (read.symm.trans checked) ▸ agrees
  | unchanged clean found =>
    exact laws.unchanged _ clean found reached captures checked
  | based found =>
    exact laws.based _ _ found reached captures checked
  | letE bound body bindingIH bodyIH =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨value, boundAt, bodyAt⟩ := checked
    have entersBinding := descend_scope (edge := Child.letValue) reached rfl
    have entersBody := descend_scope (edge := Child.letBody) (next := ⟨Γ, value :: lexical⟩) reached (by
      simp only [stepWithOutput, boundAt, Option.map_some]
      rfl)
    exact bodyIH laws entersBody (captures.push _ value (fun _ same =>
      Option.some.inj same ▸ bindingIH laws entersBinding captures boundAt)) bodyAt
  | letUnrepresented body bodyIH =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨value, boundAt, bodyAt⟩ := checked
    have entersBody := descend_scope (edge := Child.letBody) (next := ⟨Γ, value :: lexical⟩) reached (by
      simp only [stepWithOutput, boundAt, Option.map_some]
      rfl)
    exact bodyIH laws entersBody (captures.push none value (fun _ impossible => by cases impossible)) bodyAt
  | positiveApply fn arg read cut fnIH argIH =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨function, functionAt, argument, argumentAt, applied⟩ := checked
    change Value.positiveApply nativeEnvironment.localCompiler.identity function argument = some result at applied
    rw [← laws.identity] at applied
    exact cut.interprets
      (fnIH laws (descend_scope (edge := Child.positiveFunction) reached rfl) captures functionAt)
      (Closure.readback_sound (argIH laws (descend_scope (edge := Child.positiveArgument) reached rfl) captures argumentAt) read)
      applied
  | externalApply fn cut fnIH =>
    rw [SignatureCompleteTerms.elaborateWithOutput] at checked
    simp only [Option.bind_eq_bind, Option.bind_assoc] at checked
    change (Native lexical _).bind (fun function => nativeSmallApply external function _) = some result at checked
    obtain ⟨function, found, applied⟩ := Option.bind_eq_some_iff.mp checked
    exact cut.interprets (fnIH laws (descend_scope (edge := Child.externalFunction) reached rfl) captures found) applied
  | externalLargeApply fn cut fnIH =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨function, found, applied⟩ := checked
    exact cut.interprets (fnIH laws (descend_scope (edge := Child.externalLargeFunction) reached rfl) captures found) applied
  | call call terms children reads childIH =>
    obtain ⟨cut⟩ := (LocatedCall.native_iff call output lexical).mp checked
    obtain ⟨carried⟩ := laws.call _ call reached cut
    refine carried.toRowTransport.realizes terms ?_ carried.nativeResult
    intro slot
    obtain ⟨atSlot, value, core, checkedArg, erased, nativeArg⟩ :=
      LocatedCall.NativeCut.operand_checked call output lexical cut reached slot
    have interpreted := Closure.readback_sound (childIH slot laws atSlot captures checkedArg) (reads slot)
    exact ⟨value, core, interpreted, erased, ((cut.certificate.row full).property slot).symm ▸ nativeArg⟩
  | finiteCall call terms children reads childIH =>
    obtain ⟨row, operands, resultAt, ⟨carried⟩⟩ := laws.finiteCall _ call reached checked
    refine carried.realizes terms ?_ resultAt
    intro slot
    obtain ⟨value, core, checkedArg, erased, nativeArg⟩ := operands slot
    have atSlot : Follow (call.operandPosition slot) = some ⟨Γ, lexical⟩ :=
      descend_scope (edge := Child.finiteArgument (call.operandIndex slot)) reached rfl
    have interpreted := Closure.readback_sound (childIH slot laws atSlot captures checkedArg) (reads slot)
    exact ⟨value, core, interpreted, erased, nativeArg⟩

  | refl child settled pointIH =>
    rw [SignatureCompleteTerms.elaborateWithOutput] at checked
    obtain ⟨core, checkedPoint, reflected⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨value, nativeAt, erased⟩ := Option.bind_eq_some_iff.mp checkedPoint
    obtain ⟨proof, reflectedAt, resultAt⟩ := Option.map_eq_some_iff.mp reflected
    have pointAt := descend_scope (edge := Child.reflPoint) reached rfl
    obtain ⟨cube, evaluated, interpreted, interpretedAt, seen⟩ :=
      Closure.readback_sound (pointIH laws pointAt captures nativeAt) settled
    change value.eraseCore = some core at erased
    cases Option.some.inj (interpretedAt.symm.trans erased)
    subst result
    exact ⟨_, .restrict CubeSub.weaken evaluated, proof, rfl, laws.reflexivity core proof _ seen reflectedAt⟩

theorem Supported.realizes
    {calls : CallReader header registry} {finite : FiniteNumberingReader registry}
    (laws : Soundness (environment := environment) (external := external) (full := full) (supplier := supplier)
      base resolve output initial Γ valuation calls finite)
    {node : Raw} {position : Position root node} {entries : Stack} {i d}
    (supported : Supported header names registry root base resolve position entries i d calls finite)
    {lexical : Locals Γ} {result : Value Γ}
    (reached : Follow position = some ⟨Γ, lexical⟩)
    (captures : Related entries lexical)
    (checked : Native lexical node = some result) :
    Realizes header names environment Γ valuation supported.body result :=
  Closure.readback_sound (supported.derives.interprets laws reached captures checked) supported.readback

/-- A proof about the method-relative dispatch can replay at the
original composed declaration position and the same selected scope. -/
theorem Supported.realizesFromPrefix
    {calls : CallReader header registry} {finite : FiniteNumberingReader registry}
    (laws : Soundness (environment := environment) (external := external) (full := full) (supplier := supplier)
      base resolve output initial Γ valuation calls finite)
    {node top : Raw} {position : Position root node} {entries : Stack} {i d}
    (supported : Supported header names registry root base resolve position entries i d calls finite)
    (outerInitial : State.{u} Value) (outerPath : Position top root)
    {lexical : Locals Γ} {result : Value Γ}
    (atRoot : followWithOutput registry nativeEnvironment external full supplier Adapter output outerInitial outerPath =
      some initial)
    (reached : followWithOutput registry nativeEnvironment external full supplier Adapter output outerInitial
      (outerPath.compose position) = some ⟨Γ, lexical⟩)
    (captures : Related entries lexical)
    (checked : Native lexical node = some result) :
    Realizes header names environment Γ valuation supported.body result := by
  rw [SignatureComputationScopes.followWithOutput_compose, atRoot, Option.bind_some] at reached
  exact supported.realizes laws reached captures checked

end NatCubical.Glue.Sections.SignatureLocatedClosureDispatch

namespace NatCubical.Glue.Sections.SignatureLocatedClosureDispatch

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations (Position)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureCompleteSignature (Locals)
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} (before : Table.Checked sorts old) (fresh : Table.Checked sorts new)
  {registry : HeadResolution.Registry before.interleaved} (heads : SignatureLexicalBoundaryLowering.HeadNames before registry)

set_option hygiene false in
local notation "Joined" => Table.appendChecked old new sorts before fresh
set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {nativeDomains : Signature.Domains before.signature} {X Y : Diagram.{m,m,m} J}
  {nativeRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (before.signature.profile C) X}
  {nativeEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} nativeDomains nativeRows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget nativeRows (nativeDomains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry nativeEnvironment Value}
  (output : SignatureCompleteTerms.OutputReader nativeEnvironment Value)
  {domains : Signature.Domains (Joined).signature}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  {Γ : Context.{u}} (lexical : Locals Γ)
  {head : Nat} {labels : List Nat} {root : Raw}
  {written : ∀ branch : Resolved registry head labels, Slot branch.val → Raw}
  {position : Position root (.call head labels written)}
  (call : LocatedCall (taggedCallReader before fresh heads) position) {result : Value Γ}
  (cut : LocatedCall.NativeCut (external := external) (full := full) (supplier := supplier) call output lexical result)

set_option hygiene false in
local notation "Reduct" => OperationReindex.records (Joined).signature (Sum.inl : Old → Old ⊕ New) rows

/-- The inherited row map works for either native constructor clause,
after reading the selected original row. -/
def RowTransport.ofTaggedRows (selected : Resolved registry head labels) (source : nativeRows.Row selected.val)
    (map : DiagramMap X Y) (carries : DemandInterpretation.Map nativeRows (Reduct) map)
    (observes : ∀ {i d} (core : Synthesized Γ) {cube : (X.carrier i).At d},
      (nativeEnvironment.host Γ).operand core cube →
      (environment.host Γ).operand core ((map.component i).apply cube)) :
    RowTransport (nativeEnvironment := nativeEnvironment) (Γ := Γ)
      (taggedReference before fresh heads selected) source environment :=
  ⟨map, carries.row source, carries.input source, carries.output source, observes⟩

/-- The usual row map into the inherited reduct supplies every row
equation. Only lexical observation coherence and the original output
policy's coherence remain as hypotheses. -/
noncomputable def CallTransport.ofTaggedRows
    (map : DiagramMap X Y) (carries : DemandInterpretation.Map nativeRows (Reduct) map)
    (observes : ∀ {i d} (core : Synthesized Γ) {cube : (X.carrier i).At d},
      (nativeEnvironment.host Γ).operand core cube →
      (environment.host Γ).operand core ((map.component i).apply cube))
    (coherent : SignatureIntrinsicBoundaries.SelectedOutputCoherence (Γ := Γ) full output external supplier) :
    CallTransport call output lexical result cut environment := by
  rcases call with ⟨selected, found, named, reads⟩
  change some (taggedReference before fresh heads selected) = some named at reads
  obtain rfl := Option.some.inj reads
  let original := (cut.certificate.row full).val
  exact ⟨RowTransport.ofTaggedRows before fresh heads environment selected original map carries observes,
    coherent selected found lexical (written selected) cut.certificate cut.supplied cut.resultAt⟩

end NatCubical.Glue.Sections.SignatureLocatedClosureDispatch
