import CubicalSignatureReplayAdmission
import CubicalSignatureFormationRecheck
import CubicalSignatureAdmittedLexicalReplay

namespace NatCubical.Glue.Sections.SignatureAdmittedFormationReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureCompleteSignature (TypeHost Locals bind declarationHost extendDecoded)
open SignatureCompleteSignature.Types (Derives)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (Aligned ScopeMap ValueRelation)
open SignatureLargeFormations (genericArgument)
open SignatureFormationProductReplay (Cartesian)
open SignatureDeclaredVariableReplay (bindMap bindLift bindScope stackSquare stackLift)
open SignatureGeneratedDeclarationProgram (TypeAddress DeclarationAddress followType followDeclarations)
open SignatureLocatedSourceReindex (decodedSquare)

open SignatureReplayAdmission (ReachedScope MapCondition)
open SignatureFormationRecheck (GenericArgumentsReplay FormationChart DeclaredVariablesReplay)
open SignatureDeclarationTelescope (Telescope)

universe u v

noncomputable section

variable {TermSyntax : Type v} (oldHost nextHost : TypeHost.{u,v} TermSyntax)
  (values : ValueRelation.{u}) (condition : MapCondition.{u})

/-- Each scope-opening rule supplies its actual supported square. -/
structure Rules : Prop where
  weakening : ScopeMap.RespectsWeakening values
  code : ∀ {old next : State.{u} Value} (scope : ReachedScope values condition old next) {term : TermSyntax}
    {code : Term old.context russellUniverse.{u}}, oldHost.code old.context old.locals term = some code →
    ∃ shifted, nextHost.code next.context next.locals term = some shifted ∧ shifted.name = scope.change.thenMap code.name
  generic : GenericArgumentsReplay values
  decoded : ∀ {old next : State.{u} Value} (scope : ReachedScope values condition old next)
    (first : Term old.context russellUniverse.{u}) (shifted : Term next.context russellUniverse.{u})
    (names : shifted.name = scope.change.thenMap first.name),
    condition (Cartesian.decoded scope.change first shifted names).map.value
  external : ∀ {old next : State.{u} Value} (scope : ReachedScope values condition old next) {token : Nat}
    {first : Fibrant.{u+1,u} old.context}, oldHost.external old.context token = some first →
    ∃ shifted, nextHost.external next.context token = some shifted ∧
      ∃ over : FamilyMap shifted.family.projection first.family.projection scope.change,
        Nonempty over.Lift ∧ condition over.value

set_option maxHeartbeats 1200000 in
/-- Rebuild the actual target formation by its original derivation.
Both products compare the domains first and then recheck their bodies
at the resulting extended context. -/
theorem derives_chart_replay (rules : Rules oldHost nextHost values condition)
    {Γ : Context.{u}} {locals : Locals Γ} {source : SignatureLargeFormations.Raw TermSyntax} {formation : TypeForm Γ}
    (accepted : Derives oldHost Γ locals source formation) :
    ∀ {next : State.{u} Value} (scope : ReachedScope values condition ⟨Γ, locals⟩ next),
      ∃ shifted : TypeForm next.context, Derives nextHost next.context next.locals source shifted ∧
        Nonempty (FormationChart scope.change formation shifted) := by
  induction accepted with
  | universeType Γ locals =>
    intro next scope
    exact ⟨.universeType, .universeType _ _, ⟨.universe scope.change⟩⟩
  | @decode Γ locals token code found =>
    intro next scope
    obtain ⟨shifted, checked, names⟩ := rules.code scope found
    exact ⟨.decoded shifted, .decode checked, ⟨.decoded scope.change names⟩⟩
  | @identity Γ locals first last a b left right =>
    intro next scope
    obtain ⟨shiftedA, readA, nameA⟩ := rules.code scope left
    obtain ⟨shiftedB, readB, nameB⟩ := rules.code scope right
    exact ⟨.codeIdentity shiftedA shiftedB, .identity readA readB, ⟨.codeIdentity scope.change nameA nameB⟩⟩
  | @inductiveProduct Γ locals token body code codomain found _ ih =>
    intro next scope
    obtain ⟨shifted, target, names⟩ := rules.code scope found
    let domain := Cartesian.decoded scope.change code shifted names
    have permitted := rules.decoded scope code shifted names
    let rest := scope.scope.under domain.map rules.weakening
    have argument : values domain.map.value (.core (genericArgument code)) (.core (genericArgument shifted)) := by
      rw [Cartesian.decoded_map scope.change code shifted names]
      exact rules.generic code shifted names
    let active : ReachedScope values condition
        ⟨(Russell.decodeFibrant code.name).family.total, extendDecoded code locals⟩
        ⟨(Russell.decodeFibrant shifted.name).family.total, extendDecoded shifted next.locals⟩ :=
      ⟨⟨domain.map.value, .cons argument rest.locals⟩, permitted⟩
    obtain ⟨newBody, checked, ⟨bodyChart⟩⟩ := ih active
    exact ⟨.inductiveProduct shifted newBody, .inductiveProduct target checked, ⟨.inductiveProduct names bodyChart⟩⟩
  | @externalProduct Γ locals token body domain codomain found _ ih =>
    intro next scope
    obtain ⟨shifted, target, over, ⟨lift⟩, permitted⟩ := rules.external scope found
    let domainChart : Cartesian scope.change (.small domain) (.small shifted) := ⟨over, lift⟩
    obtain ⟨newBody, checked, ⟨bodyChart⟩⟩ := ih (scope.under over rules.weakening permitted)
    exact ⟨.externalProduct shifted newBody, .externalProduct target checked, ⟨.externalProduct domainChart bodyChart⟩⟩

/-- Compare the result of the real type-formation option check. -/
theorem elaborate_chart_replay (rules : Rules oldHost nextHost values condition)
    {old next : State.{u} Value} (scope : ReachedScope values condition old next)
    {source : SignatureLargeFormations.Raw TermSyntax} {formation : TypeForm old.context}
    (checked : SignatureCompleteSignature.Types.elaborate oldHost old.context old.locals source = some formation) :
    ∃ shifted, SignatureCompleteSignature.Types.elaborate nextHost next.context next.locals source = some shifted ∧
      Nonempty (FormationChart scope.change formation shifted) := by
  obtain ⟨shifted, target, chart⟩ := derives_chart_replay oldHost nextHost values condition rules
    ((SignatureCompleteSignature.Types.elaborate_iff oldHost).mp checked) scope
  exact ⟨shifted, (SignatureCompleteSignature.Types.elaborate_iff nextHost).mpr target, chart⟩

/-- A checked declaration extends the supported scope by the actual
binder chart of its accepted type. -/
def DeclaredSupport (values : ValueRelation.{u}) (condition : MapCondition.{u}) : Prop :=
  ∀ {old next : State.{u} Value} (scope : ReachedScope values condition old next)
    {first : TypeForm old.context} {shifted : TypeForm next.context}
    (chart : FormationChart scope.change first shifted),
    condition (bindMap first shifted scope.change chart.cartesian.map).value

theorem declaration_of_chart (rules : Rules oldHost nextHost values condition) (fresh : DeclaredVariablesReplay values)
    (support : DeclaredSupport values condition)
    {old next : State.{u} Value} (scope : ReachedScope values condition old next) {source : SignatureLargeFormations.Raw TermSyntax}
    {first} (checked : (declarationHost oldHost).read old.context old.locals source = some first) :
    ∃ shifted, (declarationHost nextHost).read next.context next.locals source = some shifted ∧
      ∃ over : FamilyMap shifted.formation.projection first.formation.projection scope.change,
        Nonempty over.Lift ∧ Aligned (values over.value) first.locals shifted.locals ∧ condition over.value := by
  obtain ⟨original, formed, rfl⟩ := Option.map_eq_some_iff.mp checked
  obtain ⟨newFormation, newRead, ⟨chart⟩⟩ :=
    elaborate_chart_replay oldHost nextHost values condition rules scope formed
  let extended := bindScope scope.scope original newFormation chart.cartesian.map rules.weakening (fresh chart)
  exact ⟨bind next.locals newFormation, Option.map_eq_some_iff.mpr ⟨newFormation, newRead, rfl⟩,
    bindMap original newFormation scope.change chart.cartesian.map,
    ⟨bindLift original newFormation scope.change chart.cartesian.map chart.cartesian.lift⟩,
    extended.locals, support scope chart⟩

/-- The type-address rules and checked declarations return the
    admitted scope used by the next source read. -/
structure DeclarationReplay : Prop extends Rules oldHost nextHost values condition where
  declaration : ∀ {old next : State.{u} Value} (scope : ReachedScope values condition old next)
    {source : SignatureLargeFormations.Raw TermSyntax} {first},
    (declarationHost oldHost).read old.context old.locals source = some first →
    ∃ shifted, (declarationHost nextHost).read next.context next.locals source = some shifted ∧
      ∃ over : FamilyMap shifted.formation.projection first.formation.projection scope.change,
        Nonempty over.Lift ∧ Aligned (values over.value) first.locals shifted.locals ∧ condition over.value

theorem declarations_of_chart (rules : Rules oldHost nextHost values condition)
    (fresh : DeclaredVariablesReplay values) (support : DeclaredSupport values condition) :
    DeclarationReplay oldHost nextHost values condition := by
  refine ⟨rules, ?_⟩
  intro old next scope source first found
  exact declaration_of_chart oldHost nextHost values condition rules fresh support scope found

/-- Follow the written type address using the native readings of its
    decoded and external domains, keeping support for the reached map. -/
theorem followType_reindex (laws : DeclarationReplay oldHost nextHost values condition)
    {type : SignatureLargeFormations.Raw TermSyntax} {term : TermSyntax}
    (address : TypeAddress type term) {old next entered : State.{u} Value}
    (scope : ReachedScope values condition old next)
    (found : followType oldHost old address = some entered) :
    ∃ shifted, followType nextHost next address = some shifted ∧
      Nonempty (ReachedScope values condition entered shifted) := by
  induction address generalizing old next entered with
  | decode | identityFirst | identityNext | positiveDomain =>
    cases Option.some.inj found
    exact ⟨next, rfl, ⟨scope⟩⟩
  | positiveBody inner ih =>
    obtain ⟨code, read, body⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨shifted, checked, names⟩ := laws.code scope read
    let over := decodedSquare code shifted names
    have supported : condition over.value := by
      change condition (decodedSquare code shifted names).value
      rw [← Cartesian.decoded_map scope.change code shifted names]
      exact laws.decoded scope code shifted names
    let rest := scope.under over laws.weakening supported
    let extended : ReachedScope values condition
        ⟨(Russell.decodeFibrant code.name).family.total, extendDecoded code old.locals⟩
        ⟨(Russell.decodeFibrant shifted.name).family.total, extendDecoded shifted next.locals⟩ :=
      ⟨⟨over.value, .cons (laws.generic code shifted names) rest.locals⟩, supported⟩
    obtain ⟨result, reached, witness⟩ := ih extended body
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨shifted, checked, reached⟩, witness⟩
  | externalBody inner ih =>
    obtain ⟨domain, read, body⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨shifted, checked, over, _, supported⟩ := laws.external scope read
    obtain ⟨result, reached, witness⟩ := ih (scope.under over laws.weakening supported) body
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨shifted, checked, reached⟩, witness⟩

/-- Follow the actual checked declaration prefix, carrying the
    admitted scope of the declaration selected at each step. -/
theorem followDeclarations_reindex (laws : DeclarationReplay oldHost nextHost values condition)
    {written : List (SignatureLargeFormations.Raw TermSyntax)} {term : TermSyntax}
    (address : DeclarationAddress written term) {old next entered : State.{u} Value}
    (scope : ReachedScope values condition old next)
    (found : followDeclarations oldHost old address = some entered) :
    ∃ shifted, followDeclarations nextHost next address = some shifted ∧
      Nonempty (ReachedScope values condition entered shifted) := by
  induction address generalizing old next entered with
  | first inner =>
    exact followType_reindex oldHost nextHost values condition laws inner scope found
  | later rest ih =>
    obtain ⟨step, read, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨shifted, checked, over, _, aligned, supported⟩ := laws.declaration scope read
    let active : ReachedScope values condition
        ⟨step.formation.total, step.locals⟩ ⟨shifted.formation.total, shifted.locals⟩ :=
      ⟨⟨over.value, aligned⟩, supported⟩
    obtain ⟨result, reached, witness⟩ := ih active tail
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨shifted, checked, reached⟩, witness⟩

/-- The whole checked telescope comparison retains the composed
pullback and the actual terminal local readings. -/
structure TelescopeChart {old next : State.{u} Value} (scope : ReachedScope values condition old next)
    (first : Telescope Locals old.context) (shifted : Telescope Locals next.context) where
  map : FamilyMap shifted.projection first.projection scope.change
  lift : map.Lift
  supported : condition map.value
  locals : Aligned (values map.value) (first.finalLocals old.locals) (shifted.finalLocals next.locals)

def TelescopeChart.terminalScope {old next : State.{u} Value} {scope : ReachedScope values condition old next}
    {first : Telescope Locals old.context} {shifted : Telescope Locals next.context}
    (chart : TelescopeChart values condition scope first shifted) :
    ReachedScope values condition ⟨first.total, first.finalLocals old.locals⟩
      ⟨shifted.total, shifted.finalLocals next.locals⟩ :=
  ⟨⟨chart.map.value, chart.locals⟩, chart.supported⟩

private def identitySquare {Γ Δ : Context.{u}} (change : Map Δ Γ) :
    FamilyMap (Map.identityMap Δ) (Map.identityMap Γ) change :=
  ⟨change, fun _ => rfl⟩

private def identityLift {Γ Δ : Context.{u}} (change : Map Δ Γ) : (identitySquare change).Lift where
  lift parameter _ _ := parameter
  lift_parameter _ _ _ := rfl
  lift_value _ _ same := same.symm
  ext same _ := same

set_option maxHeartbeats 1000000 in
/-- Paste the actual declaration squares in order. At every prefix
the next source read uses the scope given by the preceding square. -/
theorem telescope_replay_of_declarations (rules : DeclarationReplay oldHost nextHost values condition)
    {old next : State.{u} Value} (scope : ReachedScope values condition old next)
    {written : List (SignatureLargeFormations.Raw TermSyntax)} {telescope : Telescope Locals old.context}
    (accepted : SignatureCompleteSignature.elaborate oldHost old.context old.locals written = some telescope) :
    ∃ shifted, SignatureCompleteSignature.elaborate nextHost next.context next.locals written = some shifted ∧
      Nonempty (TelescopeChart values condition scope telescope shifted) := by
  induction written generalizing old next with
  | nil =>
    cases Option.some.inj accepted
    exact ⟨.empty, rfl, ⟨⟨identitySquare scope.change, identityLift scope.change, scope.allowed, scope.locals⟩⟩⟩
  | cons source remaining ih =>
    change (do
      let first ← (declarationHost oldHost).read old.context old.locals source
      let tail ← SignatureCompleteSignature.elaborate oldHost first.formation.total first.locals remaining
      return .extend first tail) = some telescope at accepted
    obtain ⟨step, read, suffix⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨tail, rest, same⟩ := Option.bind_eq_some_iff.mp suffix
    cases Option.some.inj same
    obtain ⟨shifted, checked, over, ⟨lift⟩, locals, permitted⟩ := rules.declaration scope read
    let active : ReachedScope values condition ⟨step.formation.total, step.locals⟩ ⟨shifted.formation.total, shifted.locals⟩ :=
      ⟨⟨over.value, locals⟩, permitted⟩
    obtain ⟨newTail, readTail, ⟨chart⟩⟩ := ih active rest
    exact ⟨.extend shifted newTail, Option.bind_eq_some_iff.mpr ⟨shifted, checked,
      Option.bind_eq_some_iff.mpr ⟨newTail, readTail, rfl⟩⟩,
      ⟨⟨stackSquare over chart.map, stackLift over chart.map lift chart.lift, chart.supported, chart.locals⟩⟩⟩

theorem telescope_replay (rules : Rules oldHost nextHost values condition) (fresh : DeclaredVariablesReplay values)
    (support : DeclaredSupport values condition)
    {old next : State.{u} Value} (scope : ReachedScope values condition old next)
    {written : List (SignatureLargeFormations.Raw TermSyntax)} {telescope : Telescope Locals old.context}
    (accepted : SignatureCompleteSignature.elaborate oldHost old.context old.locals written = some telescope) :
    ∃ shifted, SignatureCompleteSignature.elaborate nextHost next.context next.locals written = some shifted ∧
      Nonempty (TelescopeChart values condition scope telescope shifted) :=
  telescope_replay_of_declarations oldHost nextHost values condition
    (declarations_of_chart oldHost nextHost values condition rules fresh support) scope accepted

section Native

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureSurface (Synthesized)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureLexicalRecheckAssembly (CoreRelation)
open SignatureAdmittedLexicalReplay (PrimitiveRules BasedRecursion core_replay)

universe m

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value) (cores : CoreRelation.{u})

set_option hygiene false in
local notation "Host" => fullHostWithOutput registry environment external full supplier output

variable (laws : PrimitiveRules registry environment external supplier output values cores condition)
  (based : BasedRecursion registry environment external full supplier output values cores condition)
  (codes : ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ}
    {first : Term Γ russellUniverse.{u}} {shifted : Synthesized Δ},
    cores change (.code first) shifted →
      ∃ actual : Term Δ russellUniverse.{u}, shifted = .code actual ∧ actual.name = change.thenMap first.name)

include laws based codes in
/-- The native type reader returns the actual target code selected by
    the admitted term recheck, with its transported name. -/
theorem typeCode_replay {old next : State.{u} Value} (scope : ReachedScope values condition old next)
    {source : SignatureCompleteTerms.Raw registry} {code : Term old.context russellUniverse.{u}}
    (found : (Host).code old.context old.locals source = some code) :
    ∃ actual, (Host).code next.context next.locals source = some actual ∧
      actual.name = scope.change.thenMap code.name := by
  obtain ⟨value, read, erased⟩ := ((Host).code_iff old.context old.locals source code).mp found
  obtain ⟨target, checked, observed⟩ := core_replay registry environment external full supplier output values cores
    condition laws based source scope (.code code) (Option.bind_eq_some_iff.mpr ⟨value, read, erased⟩)
  obtain ⟨actual, rfl, named⟩ := codes observed
  obtain ⟨targetValue, targetRead, targetErase⟩ := Option.bind_eq_some_iff.mp checked
  exact ⟨actual, ((Host).code_iff next.context next.locals source actual).mpr ⟨targetValue, targetRead, targetErase⟩, named⟩

include laws based codes in
/-- Type formation reuses the native term recheck and the chosen
    external-domain square, including its admission proof. -/
theorem rules_of_lexical (generic : GenericArgumentsReplay values)
    (decoded : ∀ {old next : State.{u} Value} (scope : ReachedScope values condition old next)
      (first : Term old.context russellUniverse.{u}) (shifted : Term next.context russellUniverse.{u})
      (names : shifted.name = scope.change.thenMap first.name),
      condition (Cartesian.decoded scope.change first shifted names).map.value) :
    Rules (Host) (Host) values condition := by
  refine ⟨laws.weakening, ?_, generic, decoded, ?_⟩
  · intro old next scope source code found
    exact typeCode_replay values condition registry environment external full supplier output cores laws based codes scope found
  · intro old next scope token domain found
    obtain ⟨shifted, checked, over, lifted, permitted, _⟩ := laws.externalFormation scope found
    exact ⟨shifted, checked, over, lifted, permitted⟩

end Native

end

end NatCubical.Glue.Sections.SignatureAdmittedFormationReplay
