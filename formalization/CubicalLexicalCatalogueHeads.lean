import CubicalLexicalTermCatalogue
import CubicalFormationBinderCoherence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.ClosedTermCatalogue

open FormationCompiler (Comparison Derivation)
open PresheafNat (terminal)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat}

/-- The actual map by which a closed catalogue entry is instantiated. -/
def terminalProjection (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩

private def exposedReading (reading : InferredMember context) : InferredMember context :=
  let rebuilt := reading.formation.rebuild (Map.identityMap context)
  ⟨rebuilt.value, reading.member.rebuilt reading.formation (Map.identityMap context), rebuilt.tree⟩

private theorem expose_observation {scope : Telescope context count} (reading : SurfaceReading scope) :
    reading.expose.inferredMember = exposedReading reading.inferredMember :=
  congrArg (fun member => InferredMember.mk _ member reading.expose.formation) reading.expose_member

private theorem rebuiltPull_member {old : Presheaf.{0}} {type : Small old} (member : Section type)
    (form : Derivation old type) (change : Map context old) :
    (member.pull change).rebuilt (.pull form change) (Map.identityMap context) = member.rebuilt form change := by
  let original := (form.rebuild change).comparison
  let factor := Comparison.factor change (Map.identityMap context) original
  let composite := Section.recover factor ((member.pull change).along (Map.identityMap context))
  let projection := type.family.reindexFamilyMap change
  change composite = Section.recover original (member.along change)
  apply section_eq_of_member
  apply Section.recover_unique original (member.along change)
  intro d site
  let value := composite.member.apply site
  have factorProjection : projection.value.apply (factor.map.value.apply value) = original.map.value.apply value := by
    change projection.value.apply ((type.family.reindexLift change).lift value.1 (original.map.value.apply value)
      (original.map.over value)) = _
    exact (type.family.reindexLift change).lift_value _ _ _
  exact factorProjection.symm.trans
    ((congrArg projection.value.apply (Section.recover_value factor ((member.pull change).along (Map.identityMap context)) site)).trans
      (Section.recover_value (Comparison.canonical type change) (member.along change) site))

/-- Exposing an instantiated name computes the native rebuild of its
closed formation on the actual terminal map and the corresponding
recovered section. The complete inferred triple agrees literally. -/
theorem expose_exact (closed : SurfaceReading (Telescope.empty terminal)) (scope : Telescope context count) :
    let change := terminalProjection context
    let rebuilt := closed.formation.rebuild change
    (instantiate closed scope).expose.inferredMember = ⟨rebuilt.value, closed.member.rebuilt closed.formation change, rebuilt.tree⟩ := by
  rw [expose_observation, instantiate_reading]
  change InferredMember.mk _ ((closed.member.pull (terminalProjection context)).rebuilt
    (.pull closed.formation (terminalProjection context)) (Map.identityMap context))
    (closed.formation.rebuild (terminalProjection context)).tree = _
  exact congrArg (fun member => InferredMember.mk _ member (closed.formation.rebuild (terminalProjection context)).tree)
    (rebuiltPull_member closed.member closed.formation (terminalProjection context))

theorem expose_tree (closed : SurfaceReading (Telescope.empty terminal)) (scope : Telescope context count) :
    (instantiate closed scope).expose.term.ruleTree = closed.term.ruleTree :=
  (SurfaceReading.expose_tree _).trans (instantiate_tree closed scope)

/-- The domain and codomain are kept together with their actual native
formation rules, at their successive dependent contexts. -/
structure BinderComponents (context : Presheaf.{0}) where
  domain : Small context
  codomain : Small domain.family.total
  head : Derivation context domain
  tail : Derivation domain.family.total codomain

def rebuildBinder {domain : Small terminal} {codomain : Small domain.family.total}
    (head : Derivation terminal domain) (tail : Derivation domain.family.total codomain)
    (change : Map context terminal) : BinderComponents context :=
  let first := head.rebuild change
  let second := tail.rebuild first.comparison.map.value
  ⟨first.value, second.value, first.tree, second.tree⟩

def ProductHead.components {scope : Telescope context count} (head : SurfaceReading.ProductHead scope) : BinderComponents context :=
  ⟨head.domain, head.codomain, head.head, head.tail⟩

def SumHead.components {scope : Telescope context count} (head : SurfaceReading.SumHead scope) : BinderComponents context :=
  ⟨head.domain, head.codomain, head.head, head.tail⟩

private def binderView : {type : Small context} → Derivation context type → Option (BinderComponents context)
  | _, .pi head tail => some ⟨_, _, head, tail⟩
  | _, .sigma head tail => some ⟨_, _, head, tail⟩
  | _, _ => none

private theorem observation_member {first next : InferredMember context} (same : first = next) :
    HEq first.member next.member := by cases same; exact HEq.rfl

private theorem instantiateBinder_no_visible {closed : SurfaceReading (Telescope.empty terminal)} (scope : Telescope context count) :
    binderView (instantiate closed scope).formation = none := by
  rw [instantiate_formation]
  rfl

/-- The actual product selector exposes a closed formed product. Its
selected components are exactly the successive native rebuilds, and
its section is the native recovered section at that product. -/
theorem productHead_readback {domain : Small terminal} {codomain : Small domain.family.total}
    (head : Derivation terminal domain) (tail : Derivation domain.family.total codomain)
    {member : Section (domain.pi codomain)}
    (term : ParameterDecorated (Telescope.empty terminal) member) (formation : term.read.formation = .pi head tail)
    (scope : Telescope context count) :
    let closed := SurfaceReading.ofDecorated term
    let change := terminalProjection context
    ∃ found : SurfaceReading.ProductHead scope,
      (instantiate closed scope).productHead = some found ∧ ProductHead.components found = rebuildBinder head tail change ∧
      HEq found.member (member.rebuilt (.pi head tail) change) ∧ found.term.ruleTree = term.ruleTree := by
  let closed := SurfaceReading.ofDecorated term
  let change := terminalProjection context
  let componentsAt := rebuildBinder head tail change
  have exposed : (instantiate closed scope).expose.inferredMember =
      ⟨_, member.rebuilt (.pi head tail) change, .pi componentsAt.head componentsAt.tail⟩ := by
    exact (expose_exact closed scope).trans (congrArg
      (fun (code : Derivation terminal (domain.pi codomain)) =>
        InferredMember.mk _ (member.rebuilt code change) (code.rebuild change).tree) formation)
  have shape : ∃ body, closed.formation.ordinaryEtaShape = .function body := by
    refine ⟨tail.ordinaryEtaShape, ?_⟩
    change term.read.formation.ordinaryEtaShape = _
    rw [formation]
    rfl
  obtain ⟨found, selected, tree⟩ := instantiate_product_head closed scope shape
  have observation : found.inferredMember = (instantiate closed scope).expose.inferredMember := by
    rcases (instantiate closed scope).productHead_exact selected with original | expanded
    · have impossible := congrArg (fun read : InferredMember context => binderView read.formation) original
      change some (ProductHead.components found) = binderView (instantiate closed scope).formation at impossible
      rw [instantiateBinder_no_visible] at impossible
      cases impossible
    · exact expanded
  have observed := observation.trans exposed
  have components := congrArg (fun read : InferredMember context => binderView read.formation) observed
  change some (ProductHead.components found) = some componentsAt at components
  exact ⟨found, selected, Option.some.inj components, observation_member observed, tree⟩

/-- The actual sum selector exposes a closed formed sum. Its selected
dependent codomain uses the actual rebuilt domain comparison. -/
theorem sumHead_readback {domain : Small terminal} {codomain : Small domain.family.total}
    (head : Derivation terminal domain) (tail : Derivation domain.family.total codomain)
    {member : Section (domain.sigma codomain)}
    (term : ParameterDecorated (Telescope.empty terminal) member) (formation : term.read.formation = .sigma head tail)
    (scope : Telescope context count) :
    let closed := SurfaceReading.ofDecorated term
    let change := terminalProjection context
    ∃ found : SurfaceReading.SumHead scope,
      (instantiate closed scope).sumHead = some found ∧ SumHead.components found = rebuildBinder head tail change ∧
      HEq found.member (member.rebuilt (.sigma head tail) change) ∧ found.term.ruleTree = term.ruleTree := by
  let closed := SurfaceReading.ofDecorated term
  let change := terminalProjection context
  let componentsAt := rebuildBinder head tail change
  have exposed : (instantiate closed scope).expose.inferredMember =
      ⟨_, member.rebuilt (.sigma head tail) change, .sigma componentsAt.head componentsAt.tail⟩ := by
    exact (expose_exact closed scope).trans (congrArg
      (fun (code : Derivation terminal (domain.sigma codomain)) =>
        InferredMember.mk _ (member.rebuilt code change) (code.rebuild change).tree) formation)
  have shape : ∃ first second, closed.formation.ordinaryEtaShape = .pair first second := by
    refine ⟨head.ordinaryEtaShape, tail.ordinaryEtaShape, ?_⟩
    change term.read.formation.ordinaryEtaShape = _
    rw [formation]
    rfl
  obtain ⟨found, selected, tree⟩ := instantiate_sum_head closed scope shape
  have observation : found.inferredMember = (instantiate closed scope).expose.inferredMember := by
    rcases (instantiate closed scope).sumHead_exact selected with original | expanded
    · have impossible := congrArg (fun read : InferredMember context => binderView read.formation) original
      change some (SumHead.components found) = binderView (instantiate closed scope).formation at impossible
      rw [instantiateBinder_no_visible] at impossible
      cases impossible
    · exact expanded
  have observed := observation.trans exposed
  have components := congrArg (fun read : InferredMember context => binderView read.formation) observed
  change some (SumHead.components found) = some componentsAt at components
  exact ⟨found, selected, Option.some.inj components, observation_member observed, tree⟩

/-- Transport the native binder comparisons to the actual heads
selected by synthesis. The returned product rule uses the exact
selected target head and its recursively aligned domain. -/
theorem productHead_across {ctx : SubstitutionContext} {aligned : ExpectedTypesAlong}
    {first : SurfaceReading.ProductHead ctx.source} {next : SurfaceReading.ProductHead ctx.target}
    {targetReading : SurfaceReading ctx.target}
    {sourceComponents : BinderComponents ctx.old} {targetComponents : BinderComponents ctx.new}
    (sourceExact : ProductHead.components first = sourceComponents)
    (targetExact : ProductHead.components next = targetComponents)
    {sourceSection : Section (sourceComponents.domain.pi sourceComponents.codomain)}
    {targetSection : Section (targetComponents.domain.pi targetComponents.codomain)}
    (sourceMember : HEq first.member sourceSection) (targetMember : HEq next.member targetSection)
    (domainComparison : Comparison targetComponents.domain sourceComponents.domain ctx.geometry.map)
    (tailComparison : Comparison targetComponents.codomain sourceComponents.codomain domainComparison.map.value)
    (domainAligned : aligned ctx ⟨sourceComponents.domain, sourceComponents.head⟩
      ⟨targetComponents.domain, targetComponents.head⟩ domainComparison)
    (agrees : Section.Compares (domainComparison.pi tailComparison) sourceSection targetSection)
    (selected : targetReading.productHead = some next) : Nonempty (ProductHeadAcross aligned ctx first targetReading) := by
  subst sourceComponents
  subst targetComponents
  have sameSource := eq_of_heq sourceMember
  have sameTarget := eq_of_heq targetMember
  subst sourceSection
  subst targetSection
  exact ⟨⟨next, selected, domainComparison, tailComparison, domainAligned, agrees⟩⟩

/-- Transport the native binder comparisons to the actual selected
sum heads, retaining the dependent tail comparison. -/
theorem sumHead_across {ctx : SubstitutionContext}
    {first : SurfaceReading.SumHead ctx.source} {next : SurfaceReading.SumHead ctx.target}
    {targetReading : SurfaceReading ctx.target}
    {sourceComponents : BinderComponents ctx.old} {targetComponents : BinderComponents ctx.new}
    (sourceExact : SumHead.components first = sourceComponents)
    (targetExact : SumHead.components next = targetComponents)
    {sourceSection : Section (sourceComponents.domain.sigma sourceComponents.codomain)}
    {targetSection : Section (targetComponents.domain.sigma targetComponents.codomain)}
    (sourceMember : HEq first.member sourceSection) (targetMember : HEq next.member targetSection)
    (domainComparison : Comparison targetComponents.domain sourceComponents.domain ctx.geometry.map)
    (tailComparison : Comparison targetComponents.codomain sourceComponents.codomain domainComparison.map.value)
    (agrees : Section.Compares (domainComparison.sigma tailComparison) sourceSection targetSection)
    (selected : targetReading.sumHead = some next) : Nonempty (SumHeadAcross ctx first targetReading) := by
  subst sourceComponents
  subst targetComponents
  have sameSource := eq_of_heq sourceMember
  have sameTarget := eq_of_heq targetMember
  subst sourceSection
  subst targetSection
  exact ⟨⟨next, selected, domainComparison, tailComparison, agrees⟩⟩

section ClosedBinderReplay

variable {ctx : SubstitutionContext} {domain : Small terminal} {codomain : Small domain.family.total}
variable (head : Derivation terminal domain) (tail : Derivation domain.family.total codomain)

/-- The two actual selected product heads of a closed term compare
through the native rebuilt domain and codomain. The caller supplies
only the expected-domain alignment used when checking an argument. -/
theorem productAcross {aligned : ExpectedTypesAlong} {member : Section (domain.pi codomain)}
    (term : ParameterDecorated (Telescope.empty terminal) member) (formation : term.read.formation = .pi head tail)
    {first : SurfaceReading.ProductHead ctx.source}
    (selected : (instantiate (.ofDecorated term) ctx.source).productHead = some first)
    (domainAligned : aligned ctx
      ⟨_, (head.rebuild (terminalProjection ctx.old)).tree⟩ ⟨_, (head.rebuild (terminalProjection ctx.new)).tree⟩
      (head.rebuildAlong (terminalProjection ctx.old) ctx.geometry.map)) :
    Nonempty (ProductHeadAcross aligned ctx first (instantiate (.ofDecorated term) ctx.target)) := by
  obtain ⟨seen, picked, firstExact, firstMember, _⟩ := productHead_readback head tail term formation ctx.source
  have same := Option.some.inj (picked.symm.trans selected)
  subst seen
  obtain ⟨next, targetPicked, targetExact, targetMember, _⟩ := productHead_readback head tail term formation ctx.target
  exact productHead_across firstExact targetExact firstMember targetMember
    (head.rebuildAlong (terminalProjection ctx.old) ctx.geometry.map)
    (head.rebuildCodomainAlong tail (terminalProjection ctx.old) ctx.geometry.map) domainAligned
    (head.rebuildAlong_pi_sections tail (terminalProjection ctx.old) ctx.geometry.map member) targetPicked

/-- The two actual selected sum heads compare in their native dependent
fibres under any mixed map. No expected-domain query is needed. -/
theorem sumAcross {member : Section (domain.sigma codomain)}
    (term : ParameterDecorated (Telescope.empty terminal) member) (formation : term.read.formation = .sigma head tail)
    {first : SurfaceReading.SumHead ctx.source}
    (selected : (instantiate (.ofDecorated term) ctx.source).sumHead = some first) :
    Nonempty (SumHeadAcross ctx first (instantiate (.ofDecorated term) ctx.target)) := by
  obtain ⟨seen, picked, firstExact, firstMember, _⟩ := sumHead_readback head tail term formation ctx.source
  have same := Option.some.inj (picked.symm.trans selected)
  subst seen
  obtain ⟨next, targetPicked, targetExact, targetMember, _⟩ := sumHead_readback head tail term formation ctx.target
  exact sumHead_across firstExact targetExact firstMember targetMember
    (head.rebuildAlong (terminalProjection ctx.old) ctx.geometry.map)
    (head.rebuildCodomainAlong tail (terminalProjection ctx.old) ctx.geometry.map)
    (head.rebuildAlong_sigma_sections tail (terminalProjection ctx.old) ctx.geometry.map member) targetPicked

private theorem recheckedName_exact (catalogue : ClosedTermCatalogue) (targetHost : LexicalHost) (ctx : SubstitutionContext)
    {label : Nat} {closed : SurfaceReading (Telescope.empty terminal)} {original : SurfaceReading ctx.source}
    (entry : catalogue label = some closed)
    (moved : RecheckedSynthesis (catalogue.install targetHost) ctx (.name label) original) :
    moved.reading = instantiate closed ctx.target := by
  have declared : Synthesizes (catalogue.install targetHost) ctx.target ctx.targetDecls (.name label)
      (instantiate closed ctx.target) :=
    .name (congrArg (Option.map (fun value => instantiate value ctx.target)) entry)
  exact Option.some.inj (moved.accepts.symm.trans ((synthesize_iff (catalogue.install targetHost) _ _ _ _).mpr declared))

/-- The native product-head rule applies to re-synthesis of the named
operand in hosts installing the same closed catalogue entry. -/
theorem namedProductReplay (catalogue : ClosedTermCatalogue) (targetHost : LexicalHost)
    {aligned : ExpectedTypesAlong} {member : Section (domain.pi codomain)}
    (term : ParameterDecorated (Telescope.empty terminal) member) (formation : term.read.formation = .pi head tail)
    {label : Nat} {original : SurfaceReading ctx.source} {first : SurfaceReading.ProductHead ctx.source}
    (entry : catalogue label = some (.ofDecorated term)) (sourceRead : catalogue.lookup ctx.source label = some original)
    (moved : RecheckedSynthesis (catalogue.install targetHost) ctx (.name label) original)
    (selected : original.productHead = some first)
    (domainAligned : aligned ctx
      ⟨_, (head.rebuild (terminalProjection ctx.old)).tree⟩ ⟨_, (head.rebuild (terminalProjection ctx.new)).tree⟩
      (head.rebuildAlong (terminalProjection ctx.old) ctx.geometry.map)) :
    Nonempty (ProductHeadAcross aligned ctx first moved.reading) := by
  have chosen : catalogue.lookup ctx.source label = some (instantiate (.ofDecorated term) ctx.source) :=
    congrArg (Option.map (fun value => instantiate value ctx.source)) entry
  have sourceEq := Option.some.inj (sourceRead.symm.trans chosen)
  subst original
  rw [recheckedName_exact catalogue targetHost ctx entry moved]
  exact productAcross head tail term formation selected domainAligned

/-- The native sum-head rule applies to the actual re-synthesized
catalogue name, permitting checked projections in the selected fibres. -/
theorem namedSumReplay (catalogue : ClosedTermCatalogue) (targetHost : LexicalHost)
    {member : Section (domain.sigma codomain)}
    (term : ParameterDecorated (Telescope.empty terminal) member) (formation : term.read.formation = .sigma head tail)
    {label : Nat} {original : SurfaceReading ctx.source} {first : SurfaceReading.SumHead ctx.source}
    (entry : catalogue label = some (.ofDecorated term)) (sourceRead : catalogue.lookup ctx.source label = some original)
    (moved : RecheckedSynthesis (catalogue.install targetHost) ctx (.name label) original)
    (selected : original.sumHead = some first) :
    Nonempty (SumHeadAcross ctx first moved.reading) := by
  have chosen : catalogue.lookup ctx.source label = some (instantiate (.ofDecorated term) ctx.source) :=
    congrArg (Option.map (fun value => instantiate value ctx.source)) entry
  have sourceEq := Option.some.inj (sourceRead.symm.trans chosen)
  subst original
  rw [recheckedName_exact catalogue targetHost ctx entry moved]
  exact sumAcross head tail term formation selected

end ClosedBinderReplay

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.ClosedTermCatalogue
