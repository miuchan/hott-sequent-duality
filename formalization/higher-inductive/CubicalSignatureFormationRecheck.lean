import CubicalSignatureFormationAtomicReplay
import CubicalSignatureFormationProductReplay
import CubicalSignatureLexicalRecheckAssembly
import CubicalSignatureDeclaredVariableReplay

namespace NatCubical.Glue.Sections.SignatureFormationRecheck

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt Synthesized Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureCompleteSignature (TypeHost Locals bind declarationHost extendDecoded)
open SignatureCompleteSignature.Types (Derives)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (Aligned ScopeMap ValueRelation ExternalDomainReplay)
open SignatureLocatedSourceReindex (DeclarationReplay decodedSquare)
open SignatureLargeFormations (Formed genericArgument)
open SignatureFormationProductReplay (Cartesian)
open SignatureLexicalChartReindex (MemberChart observeMember observe_lift decodedMap_observe)
open SignatureDeclaredVariableReplay (BoundTransport bindMap bindLift boundVariable_transport bindScope stackSquare stackLift)

universe m u v

noncomputable section

section GenericArguments

variable {Γ Δ : Context.{u}} (change : Map Δ Γ)
  (original : Term Γ russellUniverse.{u}) (shifted : Term Δ russellUniverse.{u})
  (names : shifted.name = change.thenMap original.name)

private theorem decodedSquare_observes :
    (decodedSquare original shifted names).value.thenMap (Russell.decoded.reindexFamilyMap original.name).value =
      (Russell.decoded.reindexFamilyMap shifted.name).value := by
  let first := original.name
  have computed (next : Map Δ russellUniverse.{u}) (same : next = change.thenMap first) :
      (decodedSquare original (Term.named next) same).value.thenMap (Russell.decoded.reindexFamilyMap first).value =
        (Russell.decoded.reindexFamilyMap next).value := by
    cases same
    exact decodedMap_observe change first
  exact computed shifted.name names

/-- The two generic arguments of a decoded domain have the same
named member observation through the actual decoded square. -/
theorem genericArgument_chart :
    let after := (Russell.decodeFibrant shifted.name).family
    let member := fun (code : Map Γ russellUniverse.{u}) =>
      SignatureLexical.member (Russell.decodeFibrant code).family.projection code
        (Map.identityMap (Russell.decodeFibrant code).family.total) (fun _ => rfl)
    let nextMember := SignatureLexical.member after.projection shifted.name (Map.identityMap after.total) (fun _ => rfl)
    MemberChart (decodedSquare original shifted names).value (member original.name) nextMember := by
  dsimp only
  constructor
  · apply Map.equal_of_apply_eq
    intro degree point
    have looked := (decodedSquare original shifted names).over point
    have named := congrArg (fun map => map.apply ((Russell.decodeFibrant shifted.name).family.projection.apply point)) names
    exact named.trans (congrArg original.name.apply looked.symm)
  · have first := observe_lift (Russell.decodeFibrant original.name).family.projection original.name
      (Map.identityMap (Russell.decodeFibrant original.name).family.total) (fun _ => rfl)
    have next := observe_lift (Russell.decodeFibrant shifted.name).family.projection shifted.name
      (Map.identityMap (Russell.decodeFibrant shifted.name).family.total) (fun _ => rfl)
    rw [first, next]
    exact (Map.equal_of_apply_eq fun _ => rfl).trans
      ((decodedSquare_observes change original shifted names).symm.trans (Map.equal_of_apply_eq fun _ => rfl))

end GenericArguments

/-- The relation can compare the two native generic values introduced
when checking the body of a positive dependent product. -/
def GenericArgumentsReplay (values : ValueRelation.{u}) : Prop :=
  ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ}
    (first : Term Γ russellUniverse.{u}) (next : Term Δ russellUniverse.{u})
    (names : next.name = change.thenMap first.name),
    values (decodedSquare first next names).value (.core (genericArgument first)) (.core (genericArgument next))

theorem genericArguments_of_member_charts (values : ValueRelation.{u})
    (members : ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ}
      {code : Map Γ russellUniverse.{u}} {shifted : Map Δ russellUniverse.{u}}
      {first : MemberAt code} {next : MemberAt shifted},
      MemberChart change first next → values change (.core (.member code first)) (.core (.member shifted next))) :
    GenericArgumentsReplay values := by
  intro Γ Δ change first next names
  exact members (genericArgument_chart change first next names)

section Types

variable {TermSyntax : Type v} (oldHost nextHost : TypeHost.{u,v} TermSyntax) (values : ValueRelation.{u})

/-- The local replays used by formation checking. The actual recursive
formation and its cartesian comparison are derived below. -/
structure Rules : Prop where
  weakening : ScopeMap.RespectsWeakening values
  code : ∀ {old next : State.{u} Value} (scope : ScopeMap values old next) {term : TermSyntax}
    {code : Term old.context russellUniverse.{u}}, oldHost.code old.context old.locals term = some code →
    ∃ shifted, nextHost.code next.context next.locals term = some shifted ∧ shifted.name = scope.change.thenMap code.name
  generic : GenericArgumentsReplay values
  external : ExternalDomainReplay values oldHost.external nextHost.external

set_option genSizeOf false in
/-- Preserve the constructor of each checked type and its specific
comparison. In particular, a product keeps its domain and body maps. -/
inductive FormationChart : ∀ {Γ Δ : Context.{u}}, Map Δ Γ → TypeForm Γ → TypeForm Δ → Type (u + 2) where
  | universe {Γ Δ : Context.{u}} (change : Map Δ Γ) : FormationChart change .universeType .universeType
  | decoded {Γ Δ : Context.{u}} (change : Map Δ Γ)
      {first : Term Γ russellUniverse.{u}} {next : Term Δ russellUniverse.{u}}
      (name : next.name = change.thenMap first.name) : FormationChart change (.decoded first) (.decoded next)
  | codeIdentity {Γ Δ : Context.{u}} (change : Map Δ Γ)
      {oldFirst oldLast : Term Γ russellUniverse.{u}} {newFirst newLast : Term Δ russellUniverse.{u}}
      (first : newFirst.name = change.thenMap oldFirst.name) (last : newLast.name = change.thenMap oldLast.name) :
      FormationChart change (.codeIdentity oldFirst oldLast) (.codeIdentity newFirst newLast)
  | inductiveProduct {Γ Δ : Context.{u}} {change : Map Δ Γ}
      {oldCode : Term Γ russellUniverse.{u}} {newCode : Term Δ russellUniverse.{u}}
      {oldBody : TypeForm (Russell.decodeFibrant oldCode.name).family.total}
      {newBody : TypeForm (Russell.decodeFibrant newCode.name).family.total}
      (names : newCode.name = change.thenMap oldCode.name)
      (body : FormationChart (Cartesian.decoded change oldCode newCode names).map.value oldBody newBody) :
      FormationChart change (.inductiveProduct oldCode oldBody) (.inductiveProduct newCode newBody)
  | externalProduct {Γ Δ : Context.{u}} {change : Map Δ Γ}
      {oldDomain : Fibrant.{u+1,u} Γ} {newDomain : Fibrant.{u+1,u} Δ}
      {oldBody : TypeForm oldDomain.family.total} {newBody : TypeForm newDomain.family.total}
      (domains : Cartesian change (.small oldDomain) (.small newDomain))
      (body : FormationChart domains.map.value oldBody newBody) :
      FormationChart change (.externalProduct oldDomain oldBody) (.externalProduct newDomain newBody)

def FormationChart.cartesian :
    ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ} {old : TypeForm Γ} {next : TypeForm Δ},
      FormationChart change old next → Cartesian change old.formed next.formed
  | _, _, _, _, _, .universe change =>
    let chart := SignatureFormationAtomicReplay.typeUniverse change
    ⟨chart.project, chart.lift⟩
  | _, _, _, _, _, @FormationChart.decoded _ _ change first next name => Cartesian.decoded change first next name
  | _, _, _, _, _, @FormationChart.codeIdentity _ _ change oldFirst oldLast newFirst newLast first last =>
    let chart := SignatureFormationAtomicReplay.codeIdentity change oldFirst oldLast newFirst newLast first last
    ⟨chart.project, chart.lift⟩
  | _, _, _, _, _, .inductiveProduct names body => Cartesian.positive names (cartesian body)
  | _, _, _, _, _, .externalProduct domains body => domains.external (cartesian body)

set_option maxHeartbeats 1200000 in
/-- Rebuild the actual target formation by its original derivation.
Both products compare the domains first and then recheck their bodies
at the resulting extended context. -/
theorem derives_chart_replay (rules : Rules oldHost nextHost values)
    {Γ : Context.{u}} {locals : Locals Γ} {source : SignatureLargeFormations.Raw TermSyntax} {formation : TypeForm Γ}
    (accepted : Derives oldHost Γ locals source formation) :
    ∀ {next : State.{u} Value} (scope : ScopeMap values ⟨Γ, locals⟩ next),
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
    let rest := scope.under domain.map rules.weakening
    have argument : values domain.map.value (.core (genericArgument code)) (.core (genericArgument shifted)) := by
      rw [Cartesian.decoded_map scope.change code shifted names]
      exact rules.generic code shifted names
    let active : ScopeMap values
        ⟨(Russell.decodeFibrant code.name).family.total, extendDecoded code locals⟩
        ⟨(Russell.decodeFibrant shifted.name).family.total, extendDecoded shifted next.locals⟩ :=
      ⟨domain.map.value, .cons argument rest.locals⟩
    obtain ⟨newBody, checked, ⟨bodyChart⟩⟩ := ih active
    exact ⟨.inductiveProduct shifted newBody, .inductiveProduct target checked, ⟨.inductiveProduct names bodyChart⟩⟩
  | @externalProduct Γ locals token body domain codomain found _ ih =>
    intro next scope
    obtain ⟨shifted, target, over, ⟨lift⟩⟩ := rules.external scope found
    let domainChart : Cartesian scope.change (.small domain) (.small shifted) := ⟨over, lift⟩
    obtain ⟨newBody, checked, ⟨bodyChart⟩⟩ := ih (scope.under over rules.weakening)
    exact ⟨.externalProduct shifted newBody, .externalProduct target checked, ⟨.externalProduct domainChart bodyChart⟩⟩

/-- Compare the result of the real type-formation option check. -/
theorem elaborate_chart_replay (rules : Rules oldHost nextHost values)
    {old next : State.{u} Value} (scope : ScopeMap values old next)
    {source : SignatureLargeFormations.Raw TermSyntax} {formation : TypeForm old.context}
    (checked : SignatureCompleteSignature.Types.elaborate oldHost old.context old.locals source = some formation) :
    ∃ shifted, SignatureCompleteSignature.Types.elaborate nextHost next.context next.locals source = some shifted ∧
      Nonempty (FormationChart scope.change formation shifted) := by
  obtain ⟨shifted, target, chart⟩ := derives_chart_replay oldHost nextHost values rules
    ((SignatureCompleteSignature.Types.elaborate_iff oldHost).mp checked) scope
  exact ⟨shifted, (SignatureCompleteSignature.Types.elaborate_iff nextHost).mpr target, chart⟩

theorem elaborate_replay (rules : Rules oldHost nextHost values)
    {old next : State.{u} Value} (scope : ScopeMap values old next)
    {source : SignatureLargeFormations.Raw TermSyntax} {formation : TypeForm old.context}
    (checked : SignatureCompleteSignature.Types.elaborate oldHost old.context old.locals source = some formation) :
    ∃ shifted, SignatureCompleteSignature.Types.elaborate nextHost next.context next.locals source = some shifted ∧
      Nonempty (Cartesian scope.change formation.formed shifted.formed) := by
  obtain ⟨shifted, target, ⟨chart⟩⟩ := elaborate_chart_replay oldHost nextHost values rules scope checked
  exact ⟨shifted, target, ⟨chart.cartesian⟩⟩

/-- The relation recognizes a bound value through its historical
formation and its named term in the compared displayed square. -/
def BoundValuesReplay (values : ValueRelation.{u}) : Prop :=
  ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Value Γ} {next : Value Δ},
    BoundTransport change first next → values change first next

/-- Only the generic variables at the compared checked formations
are introduced during declaration replay. -/
def DeclaredVariablesReplay (values : ValueRelation.{u}) : Prop :=
  ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : TypeForm Γ} {next : TypeForm Δ}
    (chart : FormationChart change first next),
    values (bindMap first next change chart.cartesian.map).value
      (Value.boundVariable (SignatureLexicalTypeClosure.TypeAt.here first))
      (Value.boundVariable (SignatureLexicalTypeClosure.TypeAt.here next))

theorem declaredVariables_of_bound (values : ValueRelation.{u}) (bound : BoundValuesReplay values) :
    DeclaredVariablesReplay values := by
  intro Γ Δ change first next chart
  exact bound (boundVariable_transport first next change chart.cartesian.map ⟨chart.cartesian.lift⟩)

set_option maxHeartbeats 700000 in
/-- The native declaration step is itself replayed from the actual
formation result. Its fresh variable uses the induced binder square. -/
theorem declaration_of_chart (rules : Rules oldHost nextHost values) (fresh : DeclaredVariablesReplay values) :
    DeclarationReplay oldHost nextHost values := by
  refine ⟨rules.weakening, rules.code, rules.generic, rules.external, ?_⟩
  intro old next scope written previous found
  obtain ⟨oldFormation, oldRead, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨newFormation, newRead, ⟨shaped⟩⟩ := elaborate_chart_replay oldHost nextHost values rules scope oldRead
  let chart := shaped.cartesian
  let target := bind next.locals newFormation
  let extended := bindScope scope oldFormation newFormation chart.map rules.weakening (fresh shaped)
  exact ⟨target, Option.map_eq_some_iff.mpr ⟨newFormation, newRead, rfl⟩,
    bindMap oldFormation newFormation scope.change chart.map,
    ⟨bindLift oldFormation newFormation scope.change chart.map chart.lift⟩, extended.locals⟩

theorem declaration_of_formation (rules : Rules oldHost nextHost values) (bound : BoundValuesReplay values) :
    DeclarationReplay oldHost nextHost values :=
  declaration_of_chart oldHost nextHost values rules (declaredVariables_of_bound values bound)

open SignatureDeclarationTelescope (Telescope)

/-- The whole checked telescope comparison retains the composed
pullback and the actual terminal local readings. -/
structure TelescopeChart {old next : State.{u} Value} (scope : ScopeMap values old next)
    (first : Telescope Locals old.context) (shifted : Telescope Locals next.context) where
  map : FamilyMap shifted.projection first.projection scope.change
  lift : map.Lift
  locals : Aligned (values map.value) (first.finalLocals old.locals) (shifted.finalLocals next.locals)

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
theorem telescope_replay (rules : DeclarationReplay oldHost nextHost values)
    {old next : State.{u} Value} (scope : ScopeMap values old next)
    {written : List (SignatureLargeFormations.Raw TermSyntax)} {telescope : Telescope Locals old.context}
    (accepted : SignatureCompleteSignature.elaborate oldHost old.context old.locals written = some telescope) :
    ∃ shifted, SignatureCompleteSignature.elaborate nextHost next.context next.locals written = some shifted ∧
      Nonempty (TelescopeChart values scope telescope shifted) := by
  induction written generalizing old next with
  | nil =>
    cases Option.some.inj accepted
    exact ⟨.empty, rfl, ⟨⟨identitySquare scope.change, identityLift scope.change, scope.locals⟩⟩⟩
  | cons source remaining ih =>
    change (do
      let first ← (declarationHost oldHost).read old.context old.locals source
      let tail ← SignatureCompleteSignature.elaborate oldHost first.formation.total first.locals remaining
      return .extend first tail) = some telescope at accepted
    obtain ⟨step, read, suffix⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨tail, rest, same⟩ := Option.bind_eq_some_iff.mp suffix
    cases Option.some.inj same
    obtain ⟨shifted, checked, over, ⟨lift⟩, locals⟩ := rules.declaration scope read
    let active : ScopeMap values ⟨step.formation.total, step.locals⟩ ⟨shifted.formation.total, shifted.locals⟩ :=
      ⟨over.value, locals⟩
    obtain ⟨newTail, readTail, ⟨chart⟩⟩ := ih active rest
    exact ⟨.extend shifted newTail, Option.bind_eq_some_iff.mpr ⟨shifted, checked,
      Option.bind_eq_some_iff.mpr ⟨newTail, readTail, rfl⟩⟩,
      ⟨⟨stackSquare over chart.map, stackLift over chart.map lift chart.lift, chart.locals⟩⟩⟩

end Types

section Native

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureLexicalRecheckAssembly (CoreRelation typeCode_replay)

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (values : ValueRelation.{u}) (cores : CoreRelation.{u})

set_option hygiene false in
local notation "Host" => fullHostWithOutput registry environment external full supplier output

/-- The native term replay supplies the looked-up code and external
domain tests for the declaration formation. -/
theorem rules_of_lexical
    (lexical : SignatureLexicalRecheckAssembly.Rules registry environment external full supplier output values cores)
    (codes : ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ} {code : Term Γ russellUniverse.{u}} {shifted : Synthesized Δ},
      cores change (.code code) shifted →
        ∃ actual : Term Δ russellUniverse.{u}, shifted = .code actual ∧ actual.name = change.thenMap code.name)
    (generic : GenericArgumentsReplay values) : Rules (Host) (Host) values := by
  refine ⟨lexical.weakening, ?_, generic, lexical.externalDomain⟩
  intro old next scope term code found
  exact typeCode_replay registry environment external full supplier output values cores lexical codes scope found

end Native

end

end NatCubical.Glue.Sections.SignatureFormationRecheck
