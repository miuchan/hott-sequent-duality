import CubicalSignatureComputationScopeReindex

namespace NatCubical.Glue.Sections.SignatureLocatedSourceReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (Value)
open SignatureCompleteSignature (TypeHost Locals declarationHost extendDecoded)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (Aligned ScopeMap ValueRelation EdgeReplay ExternalDomainReplay follow_reindex)
open SignatureGeneratedDeclarationProgram (TypeAddress DeclarationAddress followType followDeclarations)
open SignatureGeneratedComputations (Position Occurrence ReadingWithOutput readWithOutput readWithOutput_exact)
open SignatureOutputDeclarationScope (locate locateComputation)
open SignatureOutputAwareDeclarations (fullHostWithOutput)

universe m u v

section DeclarationPath

variable {TermSyntax : Type v} (oldHost nextHost : TypeHost.{u,v} TermSyntax) (agrees : ValueRelation.{u})

/-- The native code name chooses the decoded pullback, independent of
the syntax of the two terms that read that name. -/
def decodedSquare {Γ Δ : Context.{u}} {change : Map Δ Γ}
    (oldCode : Term Γ russellUniverse.{u}) (nextCode : Term Δ russellUniverse.{u})
    (names : nextCode.name = change.thenMap oldCode.name) :
    FamilyMap (Russell.decodeFibrant nextCode.name).family.projection
      (Russell.decodeFibrant oldCode.name).family.projection change := by
  rw [names]
  exact SignatureLexical.decodedMap change oldCode.name

theorem decodedSquare_lift {Γ Δ : Context.{u}} {change : Map Δ Γ}
    (oldCode : Term Γ russellUniverse.{u}) (nextCode : Term Δ russellUniverse.{u})
    (names : nextCode.name = change.thenMap oldCode.name) :
    Nonempty (decodedSquare oldCode nextCode names).Lift := by
  let fromName (name : Map Δ russellUniverse.{u}) (_ : name = change.thenMap oldCode.name) :
      Term Δ russellUniverse.{u} := Term.named name
  have agreesAtName : ∀ name (same : name = change.thenMap oldCode.name),
      Nonempty (decodedSquare oldCode (fromName name same) same).Lift := by
    rintro _ rfl
    exact ⟨SignatureLexical.decodedLift change oldCode.name⟩
  exact agreesAtName nextCode.name names

/-- Local premises at binding rules. For a prior declaration the two
returned steps carry a cartesian square of their displayed formations. -/
structure DeclarationReplay : Prop where
  weakening : ScopeMap.RespectsWeakening agrees
  code : ∀ {old next : State.{u} Value} (scope : ScopeMap agrees old next) {term : TermSyntax}
    {code : Term old.context russellUniverse.{u}}, oldHost.code old.context old.locals term = some code →
    ∃ shifted, nextHost.code next.context next.locals term = some shifted ∧
      shifted.name = scope.change.thenMap code.name
  generic : ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ}
    (oldCode : Term Γ russellUniverse.{u}) (nextCode : Term Δ russellUniverse.{u})
    (names : nextCode.name = change.thenMap oldCode.name),
    agrees (decodedSquare oldCode nextCode names).value
      (.core (SignatureLargeFormations.genericArgument oldCode))
      (.core (SignatureLargeFormations.genericArgument nextCode))
  external : ExternalDomainReplay agrees oldHost.external nextHost.external
  declaration : ∀ {old next : State.{u} Value} (scope : ScopeMap agrees old next)
    {written : SignatureLargeFormations.Raw TermSyntax} {step : SignatureDeclarationTelescope.Step Locals old.context},
    (declarationHost oldHost).read old.context old.locals written = some step →
    ∃ shifted, (declarationHost nextHost).read next.context next.locals written = some shifted ∧
      ∃ over : FamilyMap shifted.formation.projection step.formation.projection scope.change,
        Nonempty over.Lift ∧ Aligned (agrees over.value) step.locals shifted.locals

/-- Revisit a term inside the same written type. The two product
branches use their actual checked family pullbacks. -/
theorem followType_reindex (laws : DeclarationReplay oldHost nextHost agrees)
    {type : SignatureLargeFormations.Raw TermSyntax} {term : TermSyntax} (address : TypeAddress type term)
    {old next entered : State.{u} Value} (scope : ScopeMap agrees old next)
    (found : followType oldHost old address = some entered) :
    ∃ shifted, followType nextHost next address = some shifted ∧ Nonempty (ScopeMap agrees entered shifted) := by
  induction address generalizing old next entered with
  | decode | identityFirst | identityNext | positiveDomain =>
    cases Option.some.inj found
    exact ⟨next, rfl, ⟨scope⟩⟩
  | positiveBody inner ih =>
    obtain ⟨code, read, body⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨shifted, checked, names⟩ := laws.code scope read
    let over := decodedSquare code shifted names
    let rest := scope.under over laws.weakening
    let extended : ScopeMap agrees
        ⟨(Russell.decodeFibrant code.name).family.total, extendDecoded code old.locals⟩
        ⟨(Russell.decodeFibrant shifted.name).family.total, extendDecoded shifted next.locals⟩ :=
      ⟨over.value, .cons (laws.generic code shifted names) rest.locals⟩
    obtain ⟨result, reached, witness⟩ := ih extended body
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨shifted, checked, reached⟩, witness⟩
  | externalBody inner ih =>
    obtain ⟨domain, read, body⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨shifted, checked, over, _⟩ := laws.external scope read
    obtain ⟨result, reached, witness⟩ := ih (scope.under over laws.weakening) body
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨shifted, checked, reached⟩, witness⟩

/-- Re-run the original declaration prefix and reach the same term
root with the aligned locals of the newly checked prefix. -/
theorem followDeclarations_reindex (laws : DeclarationReplay oldHost nextHost agrees)
    {written : List (SignatureLargeFormations.Raw TermSyntax)} {term : TermSyntax}
    (address : DeclarationAddress written term) {old next entered : State.{u} Value}
    (scope : ScopeMap agrees old next)
    (found : followDeclarations oldHost old address = some entered) :
    ∃ shifted, followDeclarations nextHost next address = some shifted ∧ Nonempty (ScopeMap agrees entered shifted) := by
  induction address generalizing old next entered with
  | first inner => exact followType_reindex oldHost nextHost agrees laws inner scope found
  | later rest ih =>
    obtain ⟨step, read, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨shifted, checked, over, _, aligned⟩ := laws.declaration scope read
    let enteredScope : ScopeMap agrees ⟨step.formation.total, step.locals⟩ ⟨shifted.formation.total, shifted.locals⟩ :=
      ⟨over.value, aligned⟩
    obtain ⟨result, reached, witness⟩ := ih enteredScope tail
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨shifted, checked, reached⟩, witness⟩

/-- Re-run the complete declaration checker by replaying each returned
step at its actual prefix. The final map aligns all terminal locals. -/
theorem elaborate_reindex (laws : DeclarationReplay oldHost nextHost agrees)
    {old next : State.{u} Value} (scope : ScopeMap agrees old next)
    {written : List (SignatureLargeFormations.Raw TermSyntax)}
    {checked : SignatureDeclarationTelescope.Telescope Locals old.context}
    (found : SignatureCompleteSignature.elaborate oldHost old.context old.locals written = some checked) :
    ∃ shifted, SignatureCompleteSignature.elaborate nextHost next.context next.locals written = some shifted ∧
      Nonempty (ScopeMap agrees ⟨checked.total, checked.finalLocals old.locals⟩
        ⟨shifted.total, shifted.finalLocals next.locals⟩) := by
  induction written generalizing old next with
  | nil =>
    cases Option.some.inj found
    exact ⟨.empty, rfl, ⟨scope⟩⟩
  | cons written remaining ih =>
    change (do
      let step ← (declarationHost oldHost).read old.context old.locals written
      let tail ← SignatureCompleteSignature.elaborate oldHost step.formation.total step.locals remaining
      return .extend step tail) = some checked at found
    obtain ⟨step, read, suffix⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨tail, completed, same⟩ := Option.bind_eq_some_iff.mp suffix
    cases Option.some.inj same
    obtain ⟨shifted, readShifted, over, _, aligned⟩ := laws.declaration scope read
    let entered : ScopeMap agrees ⟨step.formation.total, step.locals⟩ ⟨shifted.formation.total, shifted.locals⟩ :=
      ⟨over.value, aligned⟩
    obtain ⟨newTail, finished, witness⟩ := ih entered completed
    exact ⟨.extend shifted newTail, Option.bind_eq_some_iff.mpr ⟨shifted, readShifted,
      Option.bind_eq_some_iff.mpr ⟨newTail, finished, rfl⟩⟩, witness⟩

end DeclarationPath

section OutputAware

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {oldDomains nextDomains : Signature.Domains signature.lower} {X Y : Diagram.{m,m,m} J}
  {oldRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  {nextRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (oldEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} oldDomains oldRows)
  (nextEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} nextDomains nextRows)
  (oldExternal nextExternal : SignatureExternalProducts.Host.{u})
  (oldFull : FullTarget oldRows (oldDomains.templates C)) (nextFull : FullTarget nextRows (nextDomains.templates C))
  (oldSupplier : SignatureCompleteTerms.Supplier registry oldEnvironment Value)
  (nextSupplier : SignatureCompleteTerms.Supplier registry nextEnvironment Value)
  (oldOutput : SignatureCompleteTerms.OutputReader oldEnvironment Value)
  (nextOutput : SignatureCompleteTerms.OutputReader nextEnvironment Value)
  (agrees : ValueRelation.{u})

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "OldHost" => fullHostWithOutput registry oldEnvironment oldExternal oldFull oldSupplier oldOutput
set_option hygiene false in
local notation "NextHost" => fullHostWithOutput registry nextEnvironment nextExternal nextFull nextSupplier nextOutput
set_option hygiene false in
local notation "Edges" => EdgeReplay registry oldEnvironment nextEnvironment oldExternal nextExternal oldFull nextFull
  oldSupplier nextSupplier oldOutput nextOutput agrees
set_option hygiene false in
local notation "OldLocate" => locate registry oldEnvironment oldExternal oldFull oldSupplier oldOutput
set_option hygiene false in
local notation "NextLocate" => locate registry nextEnvironment nextExternal nextFull nextSupplier nextOutput
set_option hygiene false in
local notation "OldComputation" => locateComputation registry oldEnvironment oldExternal oldFull oldSupplier oldOutput
set_option hygiene false in
local notation "NextComputation" => locateComputation registry nextEnvironment nextExternal nextFull nextSupplier nextOutput

variable {written : List (SignatureLargeFormations.Raw Raw)} {root : Raw}

/-- Both locator runs use the same written declaration address and term
path. Their reached scopes supply the map used by later inference. -/
theorem locate_reindex (declarations : DeclarationReplay OldHost NextHost agrees) (edges : Edges)
    {old next entered : State.{u} Value} (scope : ScopeMap agrees old next)
    (address : DeclarationAddress written root) {node : Raw} (position : Position root node)
    (found : OldLocate old address position = some entered) :
    ∃ shifted, NextLocate next address position = some shifted ∧ Nonempty (ScopeMap agrees entered shifted) := by
  obtain ⟨declaration, readDeclaration, readPosition⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨newDeclaration, itsRead, ⟨declared⟩⟩ := followDeclarations_reindex OldHost NextHost agrees
    declarations address scope readDeclaration
  obtain ⟨shifted, reached, witness⟩ := follow_reindex registry oldEnvironment nextEnvironment oldExternal nextExternal
    oldFull nextFull oldSupplier nextSupplier oldOutput nextOutput agrees edges declared position readPosition
  exact ⟨shifted, Option.bind_eq_some_iff.mpr ⟨newDeclaration, itsRead, reached⟩, witness⟩

set_option hygiene false in
local notation "OldAdapter" => SignatureCompleteSignature.termAdapter oldEnvironment.localCompiler.identity oldExternal
set_option hygiene false in
local notation "NextAdapter" => SignatureCompleteSignature.termAdapter nextEnvironment.localCompiler.identity nextExternal
set_option hygiene false in
local notation "OldReading" state:arg occurrence:arg =>
  ReadingWithOutput oldEnvironment oldExternal oldFull oldSupplier OldAdapter oldOutput (state).locals occurrence

/-- At the selected occurrence, compare native results of the actual
J or beta checker. The prefix and path are supplied by the locator. -/
def OccurrenceReplay : Prop :=
  ∀ {old next : State.{u} Value} (scope : ScopeMap agrees old next)
    (occurrence : Occurrence registry) (selected : OldReading old occurrence),
    ∃ shifted, (NextHost).term next.context next.locals occurrence.raw = some shifted ∧
      agrees scope.change selected.lexicalValue shifted

set_option maxHeartbeats 500000 in
/-- A re-run selects a checked computation at the same source address
and compares its native result at the reached substitution. -/
theorem locateComputation_reindex (declarations : DeclarationReplay OldHost NextHost agrees) (edges : Edges)
    (outputs : OccurrenceReplay registry oldEnvironment nextEnvironment oldExternal nextExternal
      oldFull nextFull oldSupplier nextSupplier oldOutput nextOutput agrees)
    {old next entered : State.{u} Value} (scope : ScopeMap agrees old next)
    (address : DeclarationAddress written root) {occurrence : Occurrence registry}
    (position : Position root occurrence.raw) {selected : OldReading entered occurrence}
    (found : OldComputation old address position = some ⟨entered, selected⟩) :
    ∃ (shifted : State.{u} Value) (reading : ReadingWithOutput nextEnvironment nextExternal nextFull nextSupplier
        NextAdapter nextOutput shifted.locals occurrence),
      NextComputation next address position = some ⟨shifted, reading⟩ ∧
      ∃ reached : ScopeMap agrees entered shifted,
        agrees reached.change selected.lexicalValue reading.lexicalValue := by
  obtain ⟨active, reached, chosen⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨oldRead, _, equal⟩ := Option.map_eq_some_iff.mp chosen
  cases equal
  obtain ⟨shifted, located, ⟨replay⟩⟩ := locate_reindex registry oldEnvironment nextEnvironment oldExternal nextExternal
    oldFull nextFull oldSupplier nextSupplier oldOutput nextOutput agrees declarations edges scope address position reached
  obtain ⟨value, read, named⟩ := outputs replay occurrence selected
  have actual := readWithOutput_exact nextEnvironment nextExternal nextFull nextSupplier NextAdapter nextOutput shifted.locals occurrence
  have lexical : _ = some value := actual.trans read
  obtain ⟨reading, checked, exactValue⟩ := Option.map_eq_some_iff.mp lexical
  exact ⟨shifted, reading, Option.bind_eq_some_iff.mpr ⟨shifted, located,
    Option.map_eq_some_iff.mpr ⟨reading, checked, rfl⟩⟩, replay, exactValue.symm ▸ named⟩

end OutputAware

end NatCubical.Glue.Sections.SignatureLocatedSourceReindex
