import CubicalSignatureLocatedClosureDispatch
import CubicalSignatureLocatedBasedMethod

namespace NatCubical.Glue.Sections.SignatureLocatedLetCapture

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations (Position)
open SignatureComputationScopes (State stepWithOutput followWithOutput)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureSymbolicClosures (Closure Bindings visible)
open SignatureIntrinsicBoundaries (Local Realizes)
open LedgerIteration

universe m u

section Native

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Check" =>
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "Follow" => followWithOutput registry environment external full supplier Adapter output

/-- Retain the actual native value and both lexical readings of a
successful let. The body is checked with precisely that value in slot zero. -/
structure NativeLet (before : State.{u} Value) (written body : Raw) (result : Value before.context) where
  bound : Value before.context
  writtenAt : Check before.context before.locals written = some bound
  bodyAt : Check before.context (bound :: before.locals) body = some result

theorem openLetBody (before : State.{u} Value) (written body : Raw) (result : Value before.context) :
    Check before.context before.locals (.letE written body) = some result ↔
      Nonempty (NativeLet registry environment external full supplier output before written body result) := by
  simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind, Option.bind_eq_some_iff]
  exact ⟨fun ⟨bound, writtenAt, bodyAt⟩ => ⟨⟨bound, writtenAt, bodyAt⟩⟩,
    fun ⟨packet⟩ => ⟨packet.bound, packet.writtenAt, packet.bodyAt⟩⟩

namespace NativeLet

variable {registry environment external full supplier output}
  {before : State.{u} Value} {written body : Raw} {result : Value before.context}
  (reading : NativeLet registry environment external full supplier output before written body result)
  {root : Raw} (initial : State.{u} Value) (position : Position root (.letE written body))

theorem followLetValue
    (reached : Follow initial position = some before) :
    Follow initial (.descend position .letValue) = some before := by
  rw [followWithOutput, reached, Option.bind_some]
  rfl

/-- Following the original suffix enters the extended state, with the
bound value selected by the same native checker as the enclosing let. -/
theorem followLetBody
    (reached : Follow initial position = some before) :
    Follow initial (position.compose (.descend .here .letBody)) = some (before.bind reading.bound) := by
  rw [Position.compose, Position.compose_here, followWithOutput, reached, Option.bind_some]
  simp only [stepWithOutput, reading.writtenAt, Option.map_some]

end NativeLet

end Native

section HeadCapture

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  {header : Table.Checked sorts table} {target : DemandScope.{m,m,m} J}
  {names : Names VarLabel target.Variable}
  (entries : List (Option (Closure header names)))

theorem visible_new_binding (closure : Closure header names) :
    (visible header names (some closure :: entries))[0]? = some closure.readback := rfl

theorem visible_without_binding :
    (visible header names (none :: entries))[0]? = some none := rfl

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}}
  {Γ : Context.{u}} {valuation : target.Env Y}
  {closure : Closure header names} {native : Value Γ} {operand : Local header names}

/-- If a generated operand reads the newly pushed symbolic local, its
meaning is the native bound value already realized by that closure. -/
theorem read_new_binding
    (chosen : (visible header names (some closure :: entries))[0]? = some (some operand))
    (interpreted : Closure.Interprets header names environment external Γ valuation closure native) :
    Realizes header names environment Γ valuation operand.2.2 native :=
  Closure.readback_sound interpreted (Option.some.inj ((visible_new_binding entries closure).symm.trans chosen))

end HeadCapture

end NatCubical.Glue.Sections.SignatureLocatedLetCapture

namespace NatCubical.Glue.Sections.SignatureLocatedLetCapture

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations (Position)
open SignatureComputationScopes (State followWithOutput)
open SignatureLexicalTypeClosure (Value)
open SignatureSymbolicClosures (Closure Bindings)
open SignatureLocatedClosureDispatch (CallReader FiniteNumberingReader BaseReader LeafReader Soundness Dispatches)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  {header : Table.Checked sorts table} {target : DemandScope.{m,m,m} J}
  {names : Names VarLabel target.Variable}
  {native : InterleavedSignature J} {registry : HeadResolution.Registry native}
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
  {initial before : State.{u} Value} {valuation : target.Env Y}

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter nativeEnvironment.localCompiler.identity external
set_option hygiene false in
local notation "Follow" => followWithOutput registry nativeEnvironment external full supplier Adapter output

/-- Interpret only the selected bound subterm, then extend the captures
with the value of the actual native let binding. -/
theorem NativeLet.pushBindings {root written body : Raw} {position : Position root (.letE written body)}
    {base : BaseReader header names registry root} {resolve : LeafReader header names registry root}
    {calls : CallReader header registry} {finite : FiniteNumberingReader registry}
    {entries : List (Option (Closure header names))} {closure : Closure header names}
    {result : Value before.context}
    (read : NativeLet registry nativeEnvironment external full supplier output before written body result)
    (laws : Soundness (environment := environment) (external := external) (full := full) (supplier := supplier)
      base resolve output initial before.context valuation calls finite)
    (derivation : Dispatches header names registry root base resolve (.descend position .letValue) entries closure calls finite)
    (captures : Bindings header names environment external before.context valuation entries before.locals)
    (reached : Follow initial position = some before) :
    Bindings header names environment external before.context valuation
      (some closure :: entries) (before.bind read.bound).locals := by
  have bound := derivation.interprets laws (followLetValue initial position reached) captures read.writtenAt
  exact captures.push _ read.bound (fun _ known => Option.some.inj known ▸ bound)

end NatCubical.Glue.Sections.SignatureLocatedLetCapture

namespace NatCubical.Glue.Sections.SignatureLocatedLetCapture

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureComputationScopes (State followWithOutput step_checkedWithOutput)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureSymbolicClosures (Closure visible Bindings)
open SignatureIntrinsicBoundaries (Realizes)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureLocatedBasedMethod (ScopedOperand descendantLocation profile_scope_exact)
open SignatureGeneratedBasedMethods (sourceIndex inferredChildSlot)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage
set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw Registry

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw Raw)}
  (initial : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations

variable (requests : ∀ index (located : Reached index),
  Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (profiles : Profiles current initial locations requests) (child : Index)

set_option hygiene false in
local notation "Expanded" => withCompanions (sites current initial locations requests profiles)
set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded current.stage.compiled.headers
set_option hygiene false in
local notation "Reference" => Allocated.appended_reference (Token := Token) Expanded current.stage.compiled.headers (.inl child)
set_option hygiene false in
local notation "Inputs" => ((Joined).signature.head (Reference).val).inputs.scope
set_option hygiene false in
local notation "Origin" slot:arg => sourceIndex current printing initial locations requests profiles child slot

section Symbolic

variable {target : DemandScope.{m,m,m} J} {names : Names VarLabel target.Variable}
  (entries : List (Option (Closure (Joined) names)))
  (slot : (Inputs).Variable) (isNew : Origin slot = 0)

include isNew in
/-- The child cannot capture slot zero through the unrepresented-let
rule. The actual operand lookup encounters the explicit hole. -/
theorem no_operand_for_unrepresented :
    ¬ Nonempty (ScopedOperand current printing initial locations requests profiles child
      (visible (Joined) names (none :: entries)) slot) := by
  rintro ⟨captured⟩
  have lookup := (congrArg (fun index => (visible (Joined) names (none :: entries))[index]?) isNew).symm.trans captured.found
  rw [visible_without_binding] at lookup
  cases lookup

variable {joinedDomains : Signature.Domains (Joined).signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) Y}
  {joinedEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} joinedDomains rows}
  {Γ : Context.{u}} {valuation : target.Env Y}
  {closure : Closure (Joined) names} {bound : Value Γ} {previous : List (Value Γ)}

include isNew in
/-- Reuse the capture relation just extended by the located let.
The generated operand then denotes the same actual bound value. -/
theorem ScopedOperand.fromBound
    (operand : ScopedOperand current printing initial locations requests profiles child
      (visible (Joined) names (some closure :: entries)) slot)
    (captures : Bindings (Joined) names joinedEnvironment external Γ valuation
      (some closure :: entries) (bound :: previous)) :
    Realizes (Joined) names joinedEnvironment Γ valuation operand.body bound := by
  obtain ⟨actual, seen, interpreted⟩ := captures 0 closure rfl
  have exactValue : actual = bound := (Option.some.inj seen).symm
  subst actual
  have chosen := (congrArg (fun index => (visible (Joined) names (some closure :: entries))[index]?) isNew).symm.trans
    operand.found
  exact read_new_binding entries chosen interpreted

end Symbolic

section Source

variable (parent : Index)
  {point motive value : Raw} (occurrence : Occurrence Registry)
  (parentSource : (locations parent).source = .jBeta point motive (.letE value occurrence.raw))

set_option hygiene false in
local notation "Method" => (SignatureCompleteTerms.Raw.letE value occurrence.raw)
set_option hygiene false in
local notation "Relative" => ((Position.here : Position Method Method).descend SignatureGeneratedComputations.Child.letBody :
  Position Method occurrence.raw)
set_option hygiene false in
local notation "Parent" => (profiles parent).1.val.1
set_option hygiene false in
local notation "ChildScope" => (profiles child).1.val.1
set_option hygiene false in
local notation "Check" =>
  SignatureCompleteTerms.elaborateWithOutput Registry environment external full supplier
    (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output
set_option hygiene false in
local notation "Retained" slot:arg => (profiles child).2.inputOrigin
  (inferredChildSlot current printing initial locations requests profiles child slot)

private theorem found_head {first next : State.{u} Value} {bound : Value first.context}
    {captured : Value next.context}
    (scope : next = first.bind bound) (found : next.locals[0]? = some captured) :
    HEq captured bound := by
  cases scope
  exact heq_of_eq (Option.some.inj found).symm

/-- For the actual checked descendant at the let body's position,
the native operand whose inferred origin is zero is the value checked
for the let binding. This obtains the state from the original route. -/
theorem native_source_is_new_binding
    (routed : locations child = descendantLocation current (locations parent) occurrence parentSource Relative)
    (slot : (Inputs).Variable) (isNew : Origin slot = 0) :
    ∃ bound : Value (Parent).context,
      Check (Parent).context (Parent).locals value = some bound ∧
      (ChildScope) = (Parent).bind bound ∧ HEq (Retained slot).value bound := by
  have parentReads := (profiles parent).1.val.2.lexical_exact
  have writtenParent := congrArg Occurrence.raw parentSource
  rw [writtenParent] at parentReads
  obtain ⟨methodScope, methodAt, methodValue, methodRead⟩ := step_checkedWithOutput Registry environment external full supplier
    (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output
    (Parent) SignatureGeneratedComputations.Child.betaMethod parentReads
  change some (Parent) = some methodScope at methodAt
  obtain rfl := (Option.some.inj methodAt).symm
  obtain ⟨opened⟩ := (openLetBody Registry environment external full supplier output (Parent)
    value occurrence.raw methodValue).mp methodRead
  have childAt := profile_scope_exact current initial locations requests profiles parent child occurrence
    parentSource Relative routed
  have follows := NativeLet.followLetBody opened (Parent) (Position.here : Position Method Method) rfl
  have scope : (ChildScope) = (Parent).bind opened.bound :=
    Option.some.inj (childAt.symm.trans follows)
  have found := (congrArg (fun index => (ChildScope).locals[index]?) isNew).symm.trans (Retained slot).found
  exact ⟨opened.bound, opened.writtenAt, scope, found_head scope found⟩

private theorem observe_bound {before after : State.{u} Value} {bound : Value before.context}
    {retained : Value after.context} {core : Synthesized after.context}
    {i d} {cube : (current.carrier.carrier i).At d}
    (scope : after = before.bind bound) (same : HEq retained bound)
    (erases : retained.eraseCore = some core) (observed : (environment.host after.context).operand core cube) :
    ∃ core, bound.eraseCore = some core ∧ (environment.host before.context).operand core cube := by
  cases scope
  exact ⟨core, eq_of_heq same ▸ erases, observed⟩

/-- The actual inferred tuple observes the term checked by the original
let binding, at the retained child's genuine sort and degree. -/
theorem native_tuple_reads_new_binding
    (routed : locations child = descendantLocation current (locations parent) occurrence parentSource Relative)
    (provided : (requests child (profiles child).1).ProvidesInputs)
    (slot : (Inputs).Variable) (isNew : Origin slot = 0) :
    ∃ bound : Value (Parent).context,
      Check (Parent).context (Parent).locals value = some bound ∧
      (ChildScope) = (Parent).bind bound ∧
      ∃ core, bound.eraseCore = some core ∧
        (environment.host (Parent).context).operand core
          ((profiles child).2.operandTuple provided
            (inferredChildSlot current printing initial locations requests profiles child slot)) := by
  obtain ⟨bound, accepted, reached, agrees⟩ :=
    native_source_is_new_binding current printing initial locations requests profiles child parent
      occurrence parentSource routed slot isNew
  obtain ⟨_, erased, observed⟩ := SignatureLocatedBasedMethod.operand_origin_exact current printing
    initial locations requests profiles child provided slot
  exact ⟨bound, accepted, reached, observe_bound current (environment := environment) reached agrees erased observed⟩

end Source

end NatCubical.Glue.Sections.SignatureLocatedLetCapture
