import CubicalLexicalCatalogueHeads

namespace NatCubical.Glue.Sections.FormationCompiler.Comparison

open ScheduledRussellProducts (Small)

/-- Retain comparison to the original family after restricting the
current presentation along an actual parameter map. -/
def reindexSource {origin first next : Presheaf.{0}} {oldType : Small origin} {type : Small first}
    {site : Map first origin} (before : Comparison type oldType site) (change : Map next first) :
    Comparison (type.reindex change) oldType (change.thenMap site) :=
  let pulled := Comparison.canonical type change
  ⟨pulled.map.thenFamily before.map, pulled.lift.thenLift before.lift,
    FamilyMap.Preserves.thenFamily pulled.preserves before.preserves⟩

end NatCubical.Glue.Sections.FormationCompiler.Comparison

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)

def rebuiltExpected {origin context : Presheaf.{0}} {original : Small origin}
    (form : Derivation origin original) (site : Map context origin) : ExpectedType context :=
  ⟨(form.rebuild site).value, (form.rebuild site).tree⟩

/-- A formation is reconstructed from its native prototype, then
restricted along actual local maps. The latter steps retain their
literal pull nodes, including those created by dependent elimination. -/
inductive FormationProvenance {origin : Presheaf.{0}} {original : Small origin}
    (form : Derivation origin original) :
    {context : Presheaf.{0}} → (site : Map context origin) → (expected : ExpectedType context) →
    Comparison expected.type original site → Prop
  | rebuild {context : Presheaf.{0}} (site : Map context origin) :
      FormationProvenance form site (rebuiltExpected form site) (form.rebuild site).comparison
  | pull {first next : Presheaf.{0}} {site : Map first origin} {expected : ExpectedType first}
      {before : Comparison expected.type original site}
      (provenance : FormationProvenance form site expected before) (change : Map next first) :
      FormationProvenance form (change.thenMap site) ⟨_, .pull expected.form change⟩ (before.reindexSource change)

/-- The two actual formation presentations share one native origin.
Both the parameter maps and the displayed comparison maps commute. -/
structure SharedFormation (ctx : SubstitutionContext) (first : ExpectedType ctx.old) (next : ExpectedType ctx.new)
    (change : Comparison next.type first.type ctx.geometry.map) where
  origin : Presheaf.{0}
  type : Small origin
  form : Derivation origin type
  firstSite : Map ctx.old origin
  nextSite : Map ctx.new origin
  firstComparison : Comparison first.type type firstSite
  nextComparison : Comparison next.type type nextSite
  firstFormation : FormationProvenance form firstSite first firstComparison
  nextFormation : FormationProvenance form nextSite next nextComparison
  sites : ctx.geometry.map.thenMap firstSite = nextSite
  members : change.map.value.thenMap firstComparison.map.value = nextComparison.map.value

def ProvenanceAligned : ExpectedTypesAlong := fun ctx first next comparison =>
  Nonempty (SharedFormation ctx first next comparison)

private theorem relabeledComparison_totalMap {old new : Presheaf.{0}} {oldType : Small old} {newType : Small new}
    {first next : Map new old} (same : first = next) (comparison : Comparison newType oldType first) :
    (same ▸ comparison : Comparison newType oldType next).map.value = comparison.map.value := by
  subst next
  rfl

/-- The common native origin determines the entire comparison between
these two presentations, by Cartesian uniqueness. -/
theorem SharedFormation.comparison_eq {ctx : SubstitutionContext} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
    {comparison : Comparison next.type first.type ctx.geometry.map}
    (shared : SharedFormation ctx first next comparison) :
    comparison = shared.firstComparison.compareAlong (shared.sites.symm ▸ shared.nextComparison) := by
  let moved : Comparison next.type shared.type (ctx.geometry.map.thenMap shared.firstSite) :=
    shared.sites.symm ▸ shared.nextComparison
  apply Comparison.equal_of_totalMap
  apply Comparison.totalMap_unique shared.firstComparison
  exact shared.members.trans ((Comparison.compareAlong_totalMap shared.firstComparison moved).trans
    (relabeledComparison_totalMap shared.sites.symm shared.nextComparison)).symm

/-- Two canonical rebuilds above the actual context map supply the
initial shared formation, including its full comparison. -/
theorem provenance_rebuild (ctx : SubstitutionContext) {origin : Presheaf.{0}} {original : Small origin}
    (form : Derivation origin original) (site : Map ctx.old origin) :
    ProvenanceAligned ctx (rebuiltExpected form site) (rebuiltExpected form (ctx.geometry.map.thenMap site))
      (form.rebuildAlong site ctx.geometry.map) :=
  ⟨⟨origin, original, form, site, ctx.geometry.map.thenMap site, (form.rebuild site).comparison,
    (form.rebuild (ctx.geometry.map.thenMap site)).comparison, .rebuild site, .rebuild _, rfl,
    Comparison.compareAlong_totalMap _ _⟩⟩

/-- The rebuilt codomains have a common origin over the native domain.
Their context map uses the actual rebuilt binder comparison. -/
theorem provenance_rebuildCodomain (ctx : SubstitutionContext) {origin : Presheaf.{0}}
    {domain : Small origin} {body : Small domain.family.total}
    (head : Derivation origin domain) (tail : Derivation _ body) (site : Map ctx.old origin) :
    let first := head.rebuild site
    let next := head.rebuild (ctx.geometry.map.thenMap site)
    let domainComparison := head.rebuildAlong site ctx.geometry.map
    ProvenanceAligned (ctx.termBinder first.tree next.tree domainComparison)
      (rebuiltExpected tail first.comparison.map.value) (rebuiltExpected tail next.comparison.map.value)
      (head.rebuildCodomainAlong tail site ctx.geometry.map) := by
  let first := head.rebuild site
  let next := head.rebuild (ctx.geometry.map.thenMap site)
  let firstSite := first.comparison.map.value
  let nextSite := next.comparison.map.value
  exact ⟨⟨domain.family.total, body, tail, firstSite, nextSite,
    (tail.rebuild firstSite).comparison, (tail.rebuild nextSite).comparison, .rebuild firstSite, .rebuild nextSite,
    Comparison.compareAlong_totalMap first.comparison next.comparison,
    head.rebuildCodomainAlong_totalMap tail site ctx.geometry.map⟩⟩

/-- On the provenance alignment, the checking hypothesis for an
applied codomain follows from the tail alignment. The two sites in the
prototype are actual composites with the checked argument sections. -/
theorem provenance_fibre (ctx : SubstitutionContext)
    {domain : Small ctx.old} {nextDomain : Small ctx.new}
    {body : Small domain.family.total} {nextBody : Small nextDomain.family.total}
    (head : Derivation ctx.old domain) (nextHead : Derivation ctx.new nextDomain)
    (tail : Derivation _ body) (nextTail : Derivation _ nextBody)
    (domainComparison : Comparison nextDomain domain ctx.geometry.map)
    (tailComparison : Comparison nextBody body domainComparison.map.value)
    (first : Section domain) (next : Section nextDomain)
    (agrees : Section.Compares domainComparison first next)
    (tails : ProvenanceAligned (ctx.termBinder head nextHead domainComparison)
      ⟨body, tail⟩ ⟨nextBody, nextTail⟩ tailComparison) :
    ProvenanceAligned ctx ⟨_, .pull tail first.member⟩ ⟨_, .pull nextTail next.member⟩
      (selectedBody domainComparison tailComparison first next agrees) := by
  obtain ⟨shared⟩ := tails
  let firstSite := first.member.thenMap shared.firstSite
  let nextSite := next.member.thenMap shared.nextSite
  let firstCmp := shared.firstComparison.reindexSource first.member
  let nextCmp := shared.nextComparison.reindexSource next.member
  let selection := selectedBody domainComparison tailComparison first next agrees
  have sites : ctx.geometry.map.thenMap firstSite = nextSite := by
    apply Map.equal_of_apply_eq
    intro d site
    have throughArgument := congrArg shared.firstSite.apply (agrees site)
    have originalSite := congrArg (fun map : Map nextDomain.family.total shared.origin =>
      map.apply (next.member.apply site)) shared.sites
    exact throughArgument.symm.trans originalSite
  have members : selection.map.value.thenMap firstCmp.map.value = nextCmp.map.value := by
    apply Map.equal_of_apply_eq
    intro d value
    let chosen := (nextBody.family.reindexFamilyMap next.member).value.apply value
    have projected := selectedBody_projects domainComparison tailComparison first next agrees value
    have originalMember := congrArg (fun map : Map nextBody.family.total shared.type.family.total => map.apply chosen)
      shared.members
    exact (congrArg shared.firstComparison.map.value.apply projected).trans originalMember
  exact ⟨⟨shared.origin, shared.type, shared.form, firstSite, nextSite, firstCmp, nextCmp,
    .pull shared.firstFormation first.member, .pull shared.nextFormation next.member, sites, members⟩⟩

namespace ClosedTermCatalogue

open PresheafNat (terminal)

/-- Retain the actual tail alignment as well as the product selector's
domain alignment, so later dependent elimination can use both. -/
structure ProductHeadProvenance (ctx : SubstitutionContext) (first : SurfaceReading.ProductHead ctx.source)
    (target : SurfaceReading ctx.target) where
  across : ProductHeadAcross ProvenanceAligned ctx first target
  tailAligned : ProvenanceAligned (ctx.termBinder first.head across.next.head across.domainComparison)
    ⟨first.codomain, first.tail⟩ ⟨across.next.codomain, across.next.tail⟩ across.tailComparison

structure SumHeadProvenance (ctx : SubstitutionContext) (first : SurfaceReading.SumHead ctx.source)
    (target : SurfaceReading ctx.target) where
  across : SumHeadAcross ctx first target
  domainAligned : ProvenanceAligned ctx ⟨first.domain, first.head⟩ ⟨across.next.domain, across.next.head⟩ across.domainComparison
  tailAligned : ProvenanceAligned (ctx.termBinder first.head across.next.head across.domainComparison)
    ⟨first.codomain, first.tail⟩ ⟨across.next.codomain, across.next.tail⟩ across.tailComparison

private structure BinderProvenance (ctx : SubstitutionContext) (first : BinderComponents ctx.old) (next : BinderComponents ctx.new) where
  domainComparison : Comparison next.domain first.domain ctx.geometry.map
  tailComparison : Comparison next.codomain first.codomain domainComparison.map.value
  domainAligned : ProvenanceAligned ctx ⟨first.domain, first.head⟩ ⟨next.domain, next.head⟩ domainComparison
  tailAligned : ProvenanceAligned (ctx.termBinder first.head next.head domainComparison)
    ⟨first.codomain, first.tail⟩ ⟨next.codomain, next.tail⟩ tailComparison

private def closedBinderProvenance (ctx : SubstitutionContext) {domain : Small terminal} {body : Small domain.family.total}
    (head : Derivation terminal domain) (tail : Derivation _ body) :
    BinderProvenance ctx (rebuildBinder head tail (terminalProjection ctx.old))
      (rebuildBinder head tail (terminalProjection ctx.new)) :=
  ⟨head.rebuildAlong (terminalProjection ctx.old) ctx.geometry.map,
    head.rebuildCodomainAlong tail (terminalProjection ctx.old) ctx.geometry.map,
    provenance_rebuild ctx head (terminalProjection ctx.old),
    provenance_rebuildCodomain ctx head tail (terminalProjection ctx.old)⟩

private theorem productBinder_provenance {ctx : SubstitutionContext}
    {first : SurfaceReading.ProductHead ctx.source} {next : SurfaceReading.ProductHead ctx.target}
    {target : SurfaceReading ctx.target} {sourceBinder : BinderComponents ctx.old} {targetBinder : BinderComponents ctx.new}
    (sourceExact : ProductHead.components first = sourceBinder)
    (targetExact : ProductHead.components next = targetBinder)
    (binder : BinderProvenance ctx sourceBinder targetBinder)
    {sourceSection : Section (sourceBinder.domain.pi sourceBinder.codomain)}
    {targetSection : Section (targetBinder.domain.pi targetBinder.codomain)}
    (sourceMember : HEq first.member sourceSection) (targetMember : HEq next.member targetSection)
    (compares : Section.Compares (binder.domainComparison.pi binder.tailComparison) sourceSection targetSection)
    (selected : target.productHead = some next) : Nonempty (ProductHeadProvenance ctx first target) := by
  subst sourceBinder
  subst targetBinder
  have sameSource := eq_of_heq sourceMember
  have sameTarget := eq_of_heq targetMember
  subst sourceSection
  subst targetSection
  exact ⟨⟨⟨next, selected, binder.domainComparison, binder.tailComparison, binder.domainAligned, compares⟩, binder.tailAligned⟩⟩

private theorem sumBinder_provenance {ctx : SubstitutionContext}
    {first : SurfaceReading.SumHead ctx.source} {next : SurfaceReading.SumHead ctx.target}
    {target : SurfaceReading ctx.target} {sourceBinder : BinderComponents ctx.old} {targetBinder : BinderComponents ctx.new}
    (sourceExact : SumHead.components first = sourceBinder)
    (targetExact : SumHead.components next = targetBinder)
    (binder : BinderProvenance ctx sourceBinder targetBinder)
    {sourceSection : Section (sourceBinder.domain.sigma sourceBinder.codomain)}
    {targetSection : Section (targetBinder.domain.sigma targetBinder.codomain)}
    (sourceMember : HEq first.member sourceSection) (targetMember : HEq next.member targetSection)
    (compares : Section.Compares (binder.domainComparison.sigma binder.tailComparison) sourceSection targetSection)
    (selected : target.sumHead = some next) : Nonempty (SumHeadProvenance ctx first target) := by
  subst sourceBinder
  subst targetBinder
  have sameSource := eq_of_heq sourceMember
  have sameTarget := eq_of_heq targetMember
  subst sourceSection
  subst targetSection
  exact ⟨⟨⟨next, selected, binder.domainComparison, binder.tailComparison, compares⟩,
    binder.domainAligned, binder.tailAligned⟩⟩

section SelectedHeads

variable {ctx : SubstitutionContext} {domain : Small terminal} {body : Small domain.family.total}
variable (head : Derivation terminal domain) (tail : Derivation _ body)

/-- Both selected product heads of the closed declaration carry
canonical domain and tail provenance, for every actual mixed map. -/
theorem productAcross_provenance {member : Section (domain.pi body)}
    (term : ParameterDecorated (Telescope.empty terminal) member) (formation : term.read.formation = .pi head tail)
    {first : SurfaceReading.ProductHead ctx.source}
    (selected : (instantiate (.ofDecorated term) ctx.source).productHead = some first) :
    Nonempty (ProductHeadProvenance ctx first (instantiate (.ofDecorated term) ctx.target)) := by
  obtain ⟨found, sourcePicked, firstExact, firstMember, _⟩ := productHead_readback head tail term formation ctx.source
  have same := Option.some.inj (sourcePicked.symm.trans selected)
  subst found
  obtain ⟨next, targetPicked, targetExact, targetMember, _⟩ := productHead_readback head tail term formation ctx.target
  let binder := closedBinderProvenance ctx head tail
  exact productBinder_provenance firstExact targetExact binder firstMember targetMember
    (head.rebuildAlong_pi_sections tail (terminalProjection ctx.old) ctx.geometry.map member) targetPicked

theorem sumAcross_provenance {member : Section (domain.sigma body)}
    (term : ParameterDecorated (Telescope.empty terminal) member) (formation : term.read.formation = .sigma head tail)
    {first : SurfaceReading.SumHead ctx.source}
    (selected : (instantiate (.ofDecorated term) ctx.source).sumHead = some first) :
    Nonempty (SumHeadProvenance ctx first (instantiate (.ofDecorated term) ctx.target)) := by
  obtain ⟨found, sourcePicked, firstExact, firstMember, _⟩ := sumHead_readback head tail term formation ctx.source
  have same := Option.some.inj (sourcePicked.symm.trans selected)
  subst found
  obtain ⟨next, targetPicked, targetExact, targetMember, _⟩ := sumHead_readback head tail term formation ctx.target
  let binder := closedBinderProvenance ctx head tail
  exact sumBinder_provenance firstExact targetExact binder firstMember targetMember
    (head.rebuildAlong_sigma_sections tail (terminalProjection ctx.old) ctx.geometry.map member) targetPicked

end SelectedHeads

end ClosedTermCatalogue

section SelectedElimination

open ClosedTermCatalogue (ProductHeadProvenance SumHeadProvenance)

variable {ctx : SubstitutionContext} {sourceHost targetHost : LexicalHost}
variable {principalCode : ctx.SourceTerm} {principal : SurfaceReading ctx.source}
variable (initial : Synthesizes sourceHost ctx.source ctx.sourceDecls principalCode principal)
variable (moved : RecheckedSynthesis targetHost ctx principalCode principal)

include initial

/-- Assemble both lexical applications and recover provenance for the
actual instantiated codomain. No separate selected-fibre supplier is
needed after the argument and selected product heads compare. -/
theorem provenance_application {first : SurfaceReading.ProductHead ctx.source}
    (selected : principal.productHead = some first) (heads : ProductHeadProvenance ctx first moved.reading)
    {argument : ctx.SourceTerm} {oldArg : SurfaceAt ctx.source first.head}
    {newArg : SurfaceAt ctx.target heads.across.next.head}
    (sourceArgument : Checks sourceHost ctx.source ctx.sourceDecls argument ⟨⟨first.domain, first.head⟩, none⟩ oldArg)
    (targetArgument : Checks targetHost ctx.target ctx.targetDecls (argument.subst ctx.written)
      ⟨⟨heads.across.next.domain, heads.across.next.head⟩, none⟩ newArg)
    (compares : Section.Compares heads.across.domainComparison oldArg.member newArg.member) :
    let result := first.applyExact oldArg.term
    Synthesizes sourceHost ctx.source ctx.sourceDecls (.apply principalCode argument) result ∧
      ∃ replayed : RecheckedSynthesis targetHost ctx (.apply principalCode argument) result,
        ProvenanceAligned ctx ⟨result.type, result.formation⟩
          ⟨replayed.reading.type, replayed.reading.formation⟩ replayed.comparison := by
  let next := heads.across.next
  let headComparison := heads.across.domainComparison
  let tailComparison := heads.across.tailComparison
  let selectedComparison := selectedBody headComparison tailComparison oldArg.member newArg.member compares
  let result := next.applyExact newArg.term
  have sourceRule : Synthesizes sourceHost ctx.source ctx.sourceDecls (.apply principalCode argument)
      (first.applyExact oldArg.term) := .apply initial selected sourceArgument
  have targetRule : Synthesizes targetHost ctx.target ctx.targetDecls ((LexicalTerm.apply principalCode argument).subst ctx.written)
      result := .apply moved.synthesizes heads.across.selected targetArgument
  have agrees : Section.Compares selectedComparison (first.applyExact oldArg.term).member result.member :=
    pi_substitute_apply headComparison tailComparison first.member next.member oldArg.member newArg.member
      heads.across.agrees compares
  refine ⟨sourceRule, ⟨result, targetRule, selectedComparison, agrees⟩, ?_⟩
  exact provenance_fibre ctx first.head next.head first.tail next.tail headComparison tailComparison
    oldArg.member newArg.member compares heads.tailAligned

/-- Assemble both lexical second projections. The first projection
selects its actual dependent argument site in the common prototype. -/
theorem provenance_second {first : SurfaceReading.SumHead ctx.source}
    (selected : principal.sumHead = some first) (heads : SumHeadProvenance ctx first moved.reading) :
    Synthesizes sourceHost ctx.source ctx.sourceDecls (.second principalCode) first.secondExact ∧
      ∃ replayed : RecheckedSynthesis targetHost ctx (.second principalCode) first.secondExact,
        ProvenanceAligned ctx ⟨first.secondExact.type, first.secondExact.formation⟩
          ⟨replayed.reading.type, replayed.reading.formation⟩ replayed.comparison := by
  let next := heads.across.next
  let headComparison := heads.across.domainComparison
  let tailComparison := heads.across.tailComparison
  have firstAgrees : Section.Compares headComparison (sigmaFirst first.member) (sigmaFirst next.member) :=
    sigma_substitute_first headComparison tailComparison first.member next.member heads.across.agrees
  let chosenComparison := selectedBody headComparison tailComparison (sigmaFirst first.member) (sigmaFirst next.member) firstAgrees
  have sourceRead : principal.second = some first.secondExact :=
    (SurfaceReading.second_exact _ _).mpr ⟨first, selected, rfl⟩
  have targetRead : moved.reading.second = some next.secondExact :=
    (SurfaceReading.second_exact _ _).mpr ⟨next, heads.across.selected, rfl⟩
  have sourceRule : Synthesizes sourceHost ctx.source ctx.sourceDecls (.second principalCode) first.secondExact :=
    .second initial sourceRead
  have targetRule : Synthesizes targetHost ctx.target ctx.targetDecls ((LexicalTerm.second principalCode).subst ctx.written)
      next.secondExact := .second moved.synthesizes targetRead
  have agrees : Section.Compares chosenComparison first.secondExact.member next.secondExact.member :=
    sigma_substitute_second headComparison tailComparison first.member next.member heads.across.agrees
  refine ⟨sourceRule, ⟨next.secondExact, targetRule, chosenComparison, agrees⟩, ?_⟩
  exact provenance_fibre ctx first.head next.head first.tail next.tail headComparison tailComparison
    (sigmaFirst first.member) (sigmaFirst next.member) firstAgrees heads.tailAligned

end SelectedElimination

namespace ClosedTermCatalogue

open PresheafNat (terminal)

/-- A common closed catalogue entry supplies the complete relative
second-projection replay rule, including the selected output formation.
The two hosts may otherwise use different lookup and checking policies. -/
theorem namedSecond_provenance (catalogue : ClosedTermCatalogue) (sourceHost targetHost : LexicalHost)
    (ctx : SubstitutionContext) {domain : Small terminal} {body : Small domain.family.total}
    (head : Derivation terminal domain) (tail : Derivation _ body)
    {member : Section (domain.sigma body)} (term : ParameterDecorated (Telescope.empty terminal) member)
    (formation : term.read.formation = .sigma head tail) {label : Nat} (entry : catalogue label = some (.ofDecorated term)) :
    ∃ result : SurfaceReading ctx.source,
      Synthesizes (catalogue.install sourceHost) ctx.source ctx.sourceDecls (.second (.name label)) result ∧
      ∃ replayed : RecheckedSynthesis (catalogue.install targetHost) ctx (.second (.name label)) result,
        ProvenanceAligned ctx ⟨result.type, result.formation⟩
          ⟨replayed.reading.type, replayed.reading.formation⟩ replayed.comparison := by
  let closed := SurfaceReading.ofDecorated term
  let original := instantiate closed ctx.source
  let target := instantiate closed ctx.target
  have sourceRule : Synthesizes (catalogue.install sourceHost) ctx.source ctx.sourceDecls (.name label) original :=
    .name (congrArg (Option.map (fun value => instantiate value ctx.source)) entry)
  have targetRule : Synthesizes (catalogue.install targetHost) ctx.target ctx.targetDecls ((.name label : ctx.SourceTerm).subst ctx.written)
      target := .name (congrArg (Option.map (fun value => instantiate value ctx.target)) entry)
  let replayed : RecheckedSynthesis (catalogue.install targetHost) ctx (.name label) original :=
    ⟨target, targetRule, comparison closed ctx.source ctx.target ctx.geometry.map,
      instantiate_compares closed ctx.source ctx.target ctx.geometry.map⟩
  obtain ⟨first, selected, _, _, _⟩ := sumHead_readback head tail term formation ctx.source
  obtain ⟨heads⟩ := sumAcross_provenance (ctx := ctx) head tail term formation selected
  exact ⟨first.secondExact, provenance_second sourceRule replayed selected heads⟩

end ClosedTermCatalogue

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
