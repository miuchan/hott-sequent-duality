import CubicalLexicalOrdinaryReplayConstruction

namespace NatCubical.Glue.Sections.FormationCompiler.Comparison

open ScheduledRussellProducts (Small)

/-- Compose two Cartesian comparisons without replacing either selected
presentation by a literal pullback. -/
def thenComparison {old middle new : Presheaf.{0}}
    {oldType : Small old} {middleType : Small middle} {newType : Small new}
    {outer : Map middle old} {inner : Map new middle}
    (after : Comparison newType middleType inner) (before : Comparison middleType oldType outer) :
    Comparison newType oldType (inner.thenMap outer) :=
  ⟨after.map.thenFamily before.map, after.lift.thenLift before.lift,
    FamilyMap.Preserves.thenFamily after.preserves before.preserves⟩

theorem factor_then_reindexSource {old middle new origin : Presheaf.{0}}
    {oldType : Small old} {newType : Small new} {native : Small origin}
    {site : Map old origin} (outer : Map middle old) (inner : Map new middle)
    (direct : Comparison newType oldType (inner.thenMap outer))
    (before : Comparison oldType native site) :
    (Comparison.factor outer inner direct).thenComparison (before.reindexSource outer) =
      direct.thenComparison before := by
  apply Comparison.equal_of_totalMap
  apply Map.equal_of_apply_eq
  intro d value
  exact congrArg before.map.value.apply ((oldType.family.reindexLift outer).lift_value _ _ (direct.map.over value))

end NatCubical.Glue.Sections.FormationCompiler.Comparison

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small Former)

/-- A local formation retains its native origin through literal pulls
and subsequent canonical rebuilds of the local presentation. -/
inductive FormationTrace {origin : Presheaf.{0}} {original : Small origin} (form : Derivation origin original) :
    {context : Presheaf.{0}} → (site : Map context origin) → (expected : ExpectedType context) →
      Comparison expected.type original site → Prop
  | rebuild {context : Presheaf.{0}} (site : Map context origin) :
      FormationTrace form site (rebuiltExpected form site) (form.rebuild site).comparison
  | pull {first next : Presheaf.{0}} {site : Map first origin} {expected : ExpectedType first}
      {before : Comparison expected.type original site}
      (trace : FormationTrace form site expected before) (change : Map next first) :
      FormationTrace form (change.thenMap site) ⟨_, .pull expected.form change⟩ (before.reindexSource change)
  | rebuildStep {first next : Presheaf.{0}} {site : Map first origin} {expected : ExpectedType first}
      {before : Comparison expected.type original site}
      (trace : FormationTrace form site expected before) (change : Map next first) :
      FormationTrace form (change.thenMap site) (rebuiltExpected expected.form change)
        ((expected.form.rebuild change).comparison.thenComparison before)

theorem FormationProvenance.toTrace {origin context : Presheaf.{0}} {original : Small origin}
    {form : Derivation origin original} {site : Map context origin} {expected : ExpectedType context}
    {before : Comparison expected.type original site}
    (provenance : FormationProvenance form site expected before) :
    FormationTrace form site expected before := by
  induction provenance with
  | rebuild site => exact .rebuild site
  | pull _ change earlier => exact earlier.pull change

/-- At a selected Pi or Sigma head, both literal formations have
their own traces. The whole comparison is the actual structural map
assembled from those domain and dependent-tail comparisons. -/
inductive BinderTraceView {origin : Presheaf.{0}} {domain : Small origin} {body : Small domain.family.total}
    (kind : Former) (head : Derivation origin domain) (tail : Derivation _ body)
    {context : Presheaf.{0}} (site : Map context origin) :
    (expected : ExpectedType context) →
      Comparison expected.type (binderExpected kind head tail).type site → Prop
  | formed {localDomain : Small context} {localBody : Small localDomain.family.total}
      {localHead : Derivation context localDomain} {localTail : Derivation _ localBody}
      {domainCmp : Comparison localDomain domain site} {bodyCmp : Comparison localBody body domainCmp.map.value}
      (headTrace : FormationTrace head site ⟨localDomain, localHead⟩ domainCmp)
      (tailTrace : FormationTrace tail domainCmp.map.value ⟨localBody, localTail⟩ bodyCmp) :
      BinderTraceView kind head tail site (binderExpected kind localHead localTail) (binderComparison kind domainCmp bodyCmp)

private theorem BinderTraceView.initial {origin context : Presheaf.{0}}
    {domain : Small origin} {body : Small domain.family.total}
    (kind : Former) (head : Derivation origin domain) (tail : Derivation _ body) (site : Map context origin) :
    let form := (binderExpected kind head tail).form
    BinderTraceView kind head tail site (rebuiltExpected form site) (form.rebuild site).comparison := by
  cases kind <;> exact .formed (.rebuild site) (.rebuild (head.rebuild site).comparison.map.value)

private theorem BinderTraceView.rebuildAlong {origin first next : Presheaf.{0}}
    {domain : Small origin} {body : Small domain.family.total}
    {kind : Former} {head : Derivation origin domain} {tail : Derivation _ body}
    {site : Map first origin} {expected : ExpectedType first}
    {before : Comparison expected.type (binderExpected kind head tail).type site}
    (view : BinderTraceView kind head tail site expected before) (change : Map next first) :
    BinderTraceView kind head tail (change.thenMap site) (rebuiltExpected expected.form change)
      ((expected.form.rebuild change).comparison.thenComparison before) := by
  cases view with
  | @formed localDomain localBody localHead localTail domainCmp bodyCmp headTrace tailTrace =>
    let headRebuilt := localHead.rebuild change
    let tailRebuilt := localTail.rebuild headRebuilt.comparison.map.value
    let nextHeadTrace := headTrace.rebuildStep change
    let nextTailTrace := tailTrace.rebuildStep headRebuilt.comparison.map.value
    cases kind
    · change BinderTraceView .pi head tail _ (binderExpected .pi headRebuilt.tree tailRebuilt.tree)
        ((headRebuilt.comparison.pi tailRebuilt.comparison).thenComparison (domainCmp.pi bodyCmp))
      have same : (headRebuilt.comparison.pi tailRebuilt.comparison).thenComparison (domainCmp.pi bodyCmp) =
          (headRebuilt.comparison.thenComparison domainCmp).pi (tailRebuilt.comparison.thenComparison bodyCmp) :=
        Comparison.equal_of_totalMap (Comparison.pi_totalMap_then domainCmp bodyCmp
        headRebuilt.comparison tailRebuilt.comparison (headRebuilt.comparison.thenComparison domainCmp)
        (tailRebuilt.comparison.thenComparison bodyCmp) rfl rfl)
      exact (congrArg (BinderTraceView .pi head tail _ (binderExpected .pi headRebuilt.tree tailRebuilt.tree))
        same).mpr (.formed nextHeadTrace nextTailTrace)
    · change BinderTraceView .sigma head tail _ (binderExpected .sigma headRebuilt.tree tailRebuilt.tree)
        ((headRebuilt.comparison.sigma tailRebuilt.comparison).thenComparison (domainCmp.sigma bodyCmp))
      have same : (headRebuilt.comparison.sigma tailRebuilt.comparison).thenComparison (domainCmp.sigma bodyCmp) =
          (headRebuilt.comparison.thenComparison domainCmp).sigma (tailRebuilt.comparison.thenComparison bodyCmp) :=
        Comparison.equal_of_totalMap (Comparison.sigma_totalMap_then domainCmp bodyCmp
        headRebuilt.comparison tailRebuilt.comparison (headRebuilt.comparison.thenComparison domainCmp)
        (tailRebuilt.comparison.thenComparison bodyCmp) rfl)
      exact (congrArg (BinderTraceView .sigma head tail _ (binderExpected .sigma headRebuilt.tree tailRebuilt.tree))
        same).mpr (.formed nextHeadTrace nextTailTrace)

/-- Rebuilding a traced head recovers both native traces through any
interleaving of restrictions and local rebuilds. -/
theorem FormationTrace.rebuildBinder {origin first next : Presheaf.{0}}
    {domain : Small origin} {body : Small domain.family.total}
    {kind : Former} {head : Derivation origin domain} {tail : Derivation _ body}
    {site : Map first origin} {expected : ExpectedType first}
    {before : Comparison expected.type (binderExpected kind head tail).type site}
    (trace : FormationTrace (binderExpected kind head tail).form site expected before) (change : Map next first) :
    BinderTraceView kind head tail (change.thenMap site) (rebuiltExpected expected.form change)
      ((expected.form.rebuild change).comparison.thenComparison before) := by
  induction trace generalizing next with
  | rebuild site => exact (BinderTraceView.initial kind head tail site).rebuildAlong change
  | @pull first middle site expected before _ outer ih =>
    let direct := expected.form.rebuild (change.thenMap outer)
    change BinderTraceView kind head tail _ (rebuiltExpected expected.form (change.thenMap outer))
      ((Comparison.factor outer change direct.comparison).thenComparison (before.reindexSource outer))
    rw [Comparison.factor_then_reindexSource]
    exact ih (change.thenMap outer)
  | rebuildStep _ outer ih => exact (ih outer).rebuildAlong change

private def isVisibleBinder (kind : Former) {context : Presheaf.{0}} {type : Small context}
    (form : Derivation context type) : Bool :=
  match kind, form with
  | .pi, .pi _ _ | .sigma, .sigma _ _ => true
  | _, _ => false

private theorem FormationTrace.visibleBinder {origin context : Presheaf.{0}}
    {domain : Small origin} {body : Small domain.family.total}
    {kind : Former} {head : Derivation origin domain} {tail : Derivation _ body}
    {site : Map context origin} {expected : ExpectedType context}
    {before : Comparison expected.type (binderExpected kind head tail).type site}
    (trace : FormationTrace (binderExpected kind head tail).form site expected before)
    (visible : isVisibleBinder kind expected.form = true) :
    BinderTraceView kind head tail site expected before := by
  cases trace with
  | rebuild site => exact BinderTraceView.initial kind head tail site
  | pull _ _ => cases kind <;> contradiction
  | rebuildStep earlier change => exact earlier.rebuildBinder change

open ClosedTermCatalogue (BinderComponents)

private def formationComponents {context : Presheaf.{0}} {type : Small context}
    (form : Derivation context type) : Option (BinderComponents context) :=
  match form with
  | .pi head tail | .sigma head tail => some ⟨_, _, head, tail⟩
  | _ => none

private theorem formationComponents_binder {context : Presheaf.{0}} (kind : Former)
    (components : BinderComponents context) :
    formationComponents (binderExpected kind components.head components.tail).form = some components := by
  cases kind <;> cases components <;> rfl

private theorem observed_member {context : Presheaf.{0}} {first next : InferredMember context}
    (same : first = next) : HEq first.member next.member := by
  cases same
  rfl

/-- The actual selected member and formation as seen by the original
native formation, including when the operand had a hidden head. -/
structure ObservedBinder {origin context : Presheaf.{0}} {domain : Small origin}
    {body : Small domain.family.total} {count : Nat} {scope : Telescope context count}
    (kind : Former) (head : Derivation origin domain) (tail : Derivation _ body)
    (operand : SurfaceReading scope) (site : Map context origin)
    (before : Comparison operand.type (binderExpected kind head tail).type site)
    (actual : InferredMember context) where
  components : BinderComponents context
  member : Section (binderExpected kind components.head components.tail).type
  reads : actual = ⟨_, member, (binderExpected kind components.head components.tail).form⟩
  domainComparison : Comparison components.domain domain site
  tailComparison : Comparison components.codomain body domainComparison.map.value
  domainTrace : FormationTrace head site ⟨components.domain, components.head⟩ domainComparison
  tailTrace : FormationTrace tail domainComparison.map.value ⟨components.codomain, components.tail⟩ tailComparison
  projects : ∀ {d : Nat} (atSite : context.At d),
    (binderComparison kind domainComparison tailComparison).map.value.apply (member.member.apply atSite) =
      before.map.value.apply (operand.member.member.apply atSite)

private theorem ObservedBinder.ofView {origin context : Presheaf.{0}} {domain : Small origin}
    {body : Small domain.family.total} {scope : Telescope context count}
    {kind : Former} {head : Derivation origin domain} {tail : Derivation _ body}
    {operand : SurfaceReading scope} {site : Map context origin}
    {before : Comparison operand.type (binderExpected kind head tail).type site}
    {expected : ExpectedType context} {seen : Comparison expected.type (binderExpected kind head tail).type site}
    (view : BinderTraceView kind head tail site expected seen) (member : Section expected.type)
    (projects : ∀ {d : Nat} (atSite : context.At d),
      seen.map.value.apply (member.member.apply atSite) = before.map.value.apply (operand.member.member.apply atSite)) :
    Nonempty (ObservedBinder kind head tail operand site before ⟨expected.type, member, expected.form⟩) := by
  cases view with
  | formed domainTrace tailTrace =>
    exact ⟨⟨⟨_, _, _, _⟩, member, rfl, _, _, domainTrace, tailTrace, @projects⟩⟩

private theorem FormationTrace.observeBinder {origin context : Presheaf.{0}} {domain : Small origin}
    {body : Small domain.family.total} {scope : Telescope context count}
    {kind : Former} {head : Derivation origin domain} {tail : Derivation _ body}
    {operand : SurfaceReading scope} {site : Map context origin}
    {before : Comparison operand.type (binderExpected kind head tail).type site}
    (trace : FormationTrace (binderExpected kind head tail).form site ⟨operand.type, operand.formation⟩ before)
    {actual : InferredMember context} (visible : isVisibleBinder kind actual.formation = true)
    (same : actual = operand.inferredMember ∨ actual = operand.expose.inferredMember) :
    Nonempty (ObservedBinder kind head tail operand site before actual) := by
  rcases same with direct | expanded
  · subst actual
    exact ObservedBinder.ofView (trace.visibleBinder visible) operand.member (fun _ => rfl)
  · subst actual
    let change := Map.identityMap context
    let rebuilt := operand.formation.rebuild change
    have comparison : Section.Compares rebuilt.comparison operand.member operand.expose.member := by
      rw [operand.expose_member]
      exact Section.recover_compares rebuilt.comparison operand.member
    exact ObservedBinder.ofView (trace.rebuildBinder change) operand.expose.member
      (fun atSite => congrArg before.map.value.apply (comparison atSite))

/-- A product selector at any traced native Pi origin carries the exact
selected formations and member, with both native component maps. -/
theorem FormationTrace.productOrigin {origin context : Presheaf.{0}} {domain : Small origin}
    {body : Small domain.family.total} {scope : Telescope context count}
    {head : Derivation origin domain} {tail : Derivation _ body}
    {operand : SurfaceReading scope} {site : Map context origin}
    {before : Comparison operand.type (domain.pi body) site}
    (trace : FormationTrace (.pi head tail) site ⟨operand.type, operand.formation⟩ before)
    {actual : SurfaceReading.ProductHead scope} (picked : operand.productHead = some actual) :
    Nonempty (ObservedBinder .pi head tail operand site before actual.inferredMember) :=
  FormationTrace.observeBinder (kind := .pi) trace rfl (operand.productHead_exact picked)

/-- A sum selector at any traced native Sigma origin carries the exact
selected formations and member, with both native component maps. -/
theorem FormationTrace.sumOrigin {origin context : Presheaf.{0}} {domain : Small origin}
    {body : Small domain.family.total} {scope : Telescope context count}
    {head : Derivation origin domain} {tail : Derivation _ body}
    {operand : SurfaceReading scope} {site : Map context origin}
    {before : Comparison operand.type (domain.sigma body) site}
    (trace : FormationTrace (.sigma head tail) site ⟨operand.type, operand.formation⟩ before)
    {actual : SurfaceReading.SumHead scope} (picked : operand.sumHead = some actual) :
    Nonempty (ObservedBinder .sigma head tail operand site before actual.inferredMember) :=
  FormationTrace.observeBinder (kind := .sigma) trace rfl (operand.sumHead_exact picked)

section Availability

variable {context : Presheaf.{0}} {type : Small context}

private theorem FormationTrace.ordinaryShape {origin : Presheaf.{0}} {native : Small origin}
    {form : Derivation origin native} {site : Map context origin} {expected : ExpectedType context}
    {before : Comparison expected.type native site}
    (trace : FormationTrace form site expected before) :
    expected.form.ordinaryEtaShape = form.ordinaryEtaShape := by
  induction trace with
  | rebuild site => exact form.rebuild_ordinaryEtaShape site
  | pull _ _ same => exact same
  | rebuildStep _ change same => exact (Derivation.rebuild_ordinaryEtaShape _ change).trans same

/-- The actual product search succeeds, even when all that is visibly
present in the result of the previous eliminator is a pull node. -/
theorem FormationTrace.productAvailable {origin : Presheaf.{0}} {domain : Small origin}
    {body : Small domain.family.total} {scope : Telescope context count}
    {head : Derivation origin domain} {tail : Derivation _ body}
    {operand : SurfaceReading scope} {site : Map context origin}
    {before : Comparison operand.type (domain.pi body) site}
    (trace : FormationTrace (.pi head tail) site ⟨operand.type, operand.formation⟩ before) :
    ∃ actual, operand.productHead = some actual := by
  have present := operand.productHead_available.mpr ⟨_, trace.ordinaryShape⟩
  cases selected : operand.productHead with
  | none => simp [selected] at present
  | some actual => exact ⟨actual, rfl⟩

theorem FormationTrace.sumAvailable {origin : Presheaf.{0}} {domain : Small origin}
    {body : Small domain.family.total} {scope : Telescope context count}
    {head : Derivation origin domain} {tail : Derivation _ body}
    {operand : SurfaceReading scope} {site : Map context origin}
    {before : Comparison operand.type (domain.sigma body) site}
    (trace : FormationTrace (.sigma head tail) site ⟨operand.type, operand.formation⟩ before) :
    ∃ actual, operand.sumHead = some actual := by
  have present := operand.sumHead_available.mpr ⟨_, _, trace.ordinaryShape⟩
  cases selected : operand.sumHead with
  | none => simp [selected] at present
  | some actual => exact ⟨actual, rfl⟩

end Availability

/-- Both local formations trace back to the designated native
formation. Both their parameter and their total-family maps commute. -/
structure FormationTraceAcross (ctx : SubstitutionContext) {origin : Presheaf.{0}} {original : Small origin}
    (form : Derivation origin original) (first : ExpectedType ctx.old) (next : ExpectedType ctx.new)
    (comparison : Comparison next.type first.type ctx.geometry.map) where
  firstSite : Map ctx.old origin
  nextSite : Map ctx.new origin
  firstComparison : Comparison first.type original firstSite
  nextComparison : Comparison next.type original nextSite
  firstTrace : FormationTrace form firstSite first firstComparison
  nextTrace : FormationTrace form nextSite next nextComparison
  sites : ctx.geometry.map.thenMap firstSite = nextSite
  members : comparison.map.value.thenMap firstComparison.map.value = nextComparison.map.value

def TraceAligned : ExpectedTypesAlong := fun ctx first next comparison =>
  ∃ (origin : Presheaf.{0}) (original : Small origin) (form : Derivation origin original),
    Nonempty (FormationTraceAcross ctx form first next comparison)

def SharedFormation.toTraceAcross {ctx : SubstitutionContext} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
    {comparison : Comparison next.type first.type ctx.geometry.map}
    (shared : SharedFormation ctx first next comparison) : FormationTraceAcross ctx shared.form first next comparison :=
  ⟨shared.firstSite, shared.nextSite, shared.firstComparison, shared.nextComparison, shared.firstFormation.toTrace,
    shared.nextFormation.toTrace, shared.sites, shared.members⟩

/-- Reindex both actual dependent tails along their independently
checked argument sections. The prototype itself remains the same. -/
def FormationTraceAcross.fibre (ctx : SubstitutionContext) {origin : Presheaf.{0}}
    {original : Small origin} {form : Derivation origin original}
    {domain : Small ctx.old} {nextDomain : Small ctx.new}
    {body : Small domain.family.total} {nextBody : Small nextDomain.family.total}
    (head : Derivation ctx.old domain) (nextHead : Derivation ctx.new nextDomain)
    (tail : Derivation _ body) (nextTail : Derivation _ nextBody)
    (domainComparison : Comparison nextDomain domain ctx.geometry.map)
    (tailComparison : Comparison nextBody body domainComparison.map.value)
    (first : Section domain) (next : Section nextDomain)
    (agrees : Section.Compares domainComparison first next)
    (shared : FormationTraceAcross (ctx.termBinder head nextHead domainComparison)
      form ⟨body, tail⟩ ⟨nextBody, nextTail⟩ tailComparison) :
    FormationTraceAcross ctx form ⟨_, .pull tail first.member⟩ ⟨_, .pull nextTail next.member⟩
      (selectedBody domainComparison tailComparison first next agrees) := by
  let firstSite := first.member.thenMap shared.firstSite
  let nextSite := next.member.thenMap shared.nextSite
  let firstCmp := shared.firstComparison.reindexSource first.member
  let nextCmp := shared.nextComparison.reindexSource next.member
  let selection := selectedBody domainComparison tailComparison first next agrees
  have sites : ctx.geometry.map.thenMap firstSite = nextSite := by
    apply Map.equal_of_apply_eq
    intro d site
    have throughArgument := congrArg shared.firstSite.apply (agrees site)
    have originalSite := congrArg (fun map : Map nextDomain.family.total origin =>
      map.apply (next.member.apply site)) shared.sites
    exact throughArgument.symm.trans originalSite
  have members : selection.map.value.thenMap firstCmp.map.value = nextCmp.map.value := by
    apply Map.equal_of_apply_eq
    intro d value
    let chosen := (nextBody.family.reindexFamilyMap next.member).value.apply value
    have projected := selectedBody_projects domainComparison tailComparison first next agrees value
    have originalMember := congrArg
      (fun map : Map nextBody.family.total original.family.total => map.apply chosen) shared.members
    exact (congrArg shared.firstComparison.map.value.apply projected).trans originalMember
  exact ⟨firstSite, nextSite, firstCmp, nextCmp, .pull shared.firstTrace first.member,
    .pull shared.nextTrace next.member, sites, members⟩

structure BinderTraceAcross (ctx : SubstitutionContext) {origin : Presheaf.{0}} {domain : Small origin}
    {body : Small domain.family.total} (kind : Former)
    (head : Derivation origin domain) (tail : Derivation _ body)
    (first : BinderComponents ctx.old) (next : BinderComponents ctx.new)
    (firstMember : Section (binderExpected kind first.head first.tail).type)
    (nextMember : Section (binderExpected kind next.head next.tail).type) where
  domainComparison : Comparison next.domain first.domain ctx.geometry.map
  tailComparison : Comparison next.codomain first.codomain domainComparison.map.value
  domainTrace : FormationTraceAcross ctx head
    ⟨first.domain, first.head⟩ ⟨next.domain, next.head⟩ domainComparison
  tailTrace : FormationTraceAcross (ctx.termBinder first.head next.head domainComparison)
    tail ⟨first.codomain, first.tail⟩ ⟨next.codomain, next.tail⟩ tailComparison
  agrees : Section.Compares (binderComparison kind domainComparison tailComparison) firstMember nextMember

private theorem comparison_transport {old new : Presheaf.{0}} {oldType : Small old} {newType : Small new}
    {first next : Map new old} (same : first = next) (comparison : Comparison newType oldType first) :
    (same ▸ comparison : Comparison newType oldType next).map.value = comparison.map.value := by
  subst next
  rfl

/-- The actual section comparison descends through the observed
component maps. Equality after projection to the shared origin
determines it by Cartesian uniqueness. -/
def ObservedBinder.across (ctx : SubstitutionContext) {origin : Presheaf.{0}} {domain : Small origin}
    {body : Small domain.family.total} {kind : Former}
    {head : Derivation origin domain} {tail : Derivation _ body}
    {first : SurfaceReading ctx.source} {next : SurfaceReading ctx.target}
    {firstSite : Map ctx.old origin} {nextSite : Map ctx.new origin}
    {firstCmp : Comparison first.type (binderExpected kind head tail).type firstSite}
    {nextCmp : Comparison next.type (binderExpected kind head tail).type nextSite}
    {firstRead : InferredMember ctx.old} {nextRead : InferredMember ctx.new}
    (before : ObservedBinder kind head tail first firstSite firstCmp firstRead)
    (after : ObservedBinder kind head tail next nextSite nextCmp nextRead)
    (change : Comparison next.type first.type ctx.geometry.map)
    (agrees : Section.Compares change first.member next.member)
    (sites : ctx.geometry.map.thenMap firstSite = nextSite)
    (members : change.map.value.thenMap firstCmp.map.value = nextCmp.map.value) :
    BinderTraceAcross ctx kind head tail before.components after.components before.member after.member := by
  subst nextSite
  let domainCmp := before.domainComparison.compareAlong after.domainComparison
  have heads : domainCmp.map.value.thenMap before.domainComparison.map.value = after.domainComparison.map.value :=
    Comparison.compareAlong_totalMap before.domainComparison after.domainComparison
  let movedTail : Comparison after.components.codomain body
      (domainCmp.map.value.thenMap before.domainComparison.map.value) := heads.symm ▸ after.tailComparison
  let tailCmp := before.tailComparison.compareAlong movedTail
  have tails : tailCmp.map.value.thenMap before.tailComparison.map.value = after.tailComparison.map.value :=
    (Comparison.compareAlong_totalMap before.tailComparison movedTail).trans
      (comparison_transport heads.symm after.tailComparison)
  let headTrace : FormationTraceAcross ctx head
      ⟨before.components.domain, before.components.head⟩ ⟨after.components.domain, after.components.head⟩ domainCmp :=
    ⟨firstSite, ctx.geometry.map.thenMap firstSite, before.domainComparison, after.domainComparison,
      before.domainTrace, after.domainTrace, rfl, heads⟩
  let tailTrace : FormationTraceAcross (ctx.termBinder before.components.head after.components.head domainCmp) tail
      ⟨before.components.codomain, before.components.tail⟩ ⟨after.components.codomain, after.components.tail⟩ tailCmp :=
    ⟨before.domainComparison.map.value, after.domainComparison.map.value, before.tailComparison,
      after.tailComparison, before.tailTrace, after.tailTrace, heads, tails⟩
  let wholeBefore := binderComparison (head := head) (tail := tail) (nextHead := before.components.head)
    (nextTail := before.components.tail) kind before.domainComparison before.tailComparison
  let wholeAfter := binderComparison (head := head) (tail := tail) (nextHead := after.components.head)
    (nextTail := after.components.tail) kind after.domainComparison after.tailComparison
  let wholeChange := binderComparison (head := before.components.head) (tail := before.components.tail)
    (nextHead := after.components.head) (nextTail := after.components.tail) kind domainCmp tailCmp
  have composed : wholeChange.map.value.thenMap wholeBefore.map.value = wholeAfter.map.value := by
    cases kind
    · exact Comparison.pi_totalMap_then before.domainComparison before.tailComparison domainCmp tailCmp
        after.domainComparison after.tailComparison heads tails
    · exact Comparison.sigma_totalMap_then before.domainComparison before.tailComparison domainCmp tailCmp
        after.domainComparison after.tailComparison tails
  refine ⟨domainCmp, tailCmp, headTrace, tailTrace, ?_⟩
  intro d atSite
  let point := after.member.member.apply atSite
  apply wholeBefore.lift.ext
  · exact ((wholeChange.map.over point).trans (congrArg ctx.geometry.map.apply (after.member.indexed atSite))).trans
      (before.member.indexed (ctx.geometry.map.apply atSite)).symm
  · calc
      _ = wholeAfter.map.value.apply point :=
        congrArg (fun map : Map _ _ => map.apply point) composed
      _ = nextCmp.map.value.apply (next.member.member.apply atSite) := after.projects atSite
      _ = firstCmp.map.value.apply (change.map.value.apply (next.member.member.apply atSite)) :=
        (congrArg (fun map : Map _ _ => map.apply (next.member.member.apply atSite)) members).symm
      _ = firstCmp.map.value.apply (first.member.member.apply (ctx.geometry.map.apply atSite)) :=
        congrArg firstCmp.map.value.apply (agrees atSite)
      _ = _ := (before.projects _).symm

private def BinderTraceAcross.transport (ctx : SubstitutionContext)
    {origin : Presheaf.{0}} {domain : Small origin} {body : Small domain.family.total}
    {kind : Former} {head : Derivation origin domain} {tail : Derivation _ body}
    {first actualFirst : BinderComponents ctx.old} {next actualNext : BinderComponents ctx.new}
    {firstMember : Section (binderExpected kind first.head first.tail).type}
    {nextMember : Section (binderExpected kind next.head next.tail).type}
    {actualFirstMember : Section (binderExpected kind actualFirst.head actualFirst.tail).type}
    {actualNextMember : Section (binderExpected kind actualNext.head actualNext.tail).type}
    (common : BinderTraceAcross ctx kind head tail first next firstMember nextMember)
    (firstExact : actualFirst = first) (nextExact : actualNext = next)
    (sourceMember : HEq actualFirstMember firstMember) (targetMember : HEq actualNextMember nextMember) :
    BinderTraceAcross ctx kind head tail actualFirst actualNext actualFirstMember actualNextMember := by
  subst first
  subst next
  cases eq_of_heq sourceMember
  cases eq_of_heq targetMember
  exact common

/-- The actual target product selector with both native
component origins available for subsequent eliminations. -/
structure ProductTraceAcross (ctx : SubstitutionContext) {origin : Presheaf.{0}} {domain : Small origin}
    {body : Small domain.family.total} (head : Derivation origin domain) (tail : Derivation _ body)
    (first : SurfaceReading.ProductHead ctx.source) (target : SurfaceReading ctx.target) where
  across : ProductHeadAcross TraceAligned ctx first target
  domainTrace : FormationTraceAcross ctx head
    ⟨first.domain, first.head⟩ ⟨across.next.domain, across.next.head⟩ across.domainComparison
  tailTrace : FormationTraceAcross (ctx.termBinder first.head across.next.head across.domainComparison)
    tail ⟨first.codomain, first.tail⟩ ⟨across.next.codomain, across.next.tail⟩ across.tailComparison

structure SumTraceAcross (ctx : SubstitutionContext) {origin : Presheaf.{0}} {domain : Small origin}
    {body : Small domain.family.total} (head : Derivation origin domain) (tail : Derivation _ body)
    (first : SurfaceReading.SumHead ctx.source) (target : SurfaceReading ctx.target) where
  across : SumHeadAcross ctx first target
  domainTrace : FormationTraceAcross ctx head
    ⟨first.domain, first.head⟩ ⟨across.next.domain, across.next.head⟩ across.domainComparison
  tailTrace : FormationTraceAcross (ctx.termBinder first.head across.next.head across.domainComparison)
    tail ⟨first.codomain, first.tail⟩ ⟨across.next.codomain, across.next.tail⟩ across.tailComparison

/-- Stable product selection for any common native Pi trace, with
no catalogue or on-shell head alignment hypothesis. -/
theorem FormationTraceAcross.product {ctx : SubstitutionContext} {origin : Presheaf.{0}}
    {domain : Small origin} {body : Small domain.family.total}
    {head : Derivation origin domain} {tail : Derivation _ body}
    {first : SurfaceReading ctx.source} {next : SurfaceReading ctx.target}
    {comparison : Comparison next.type first.type ctx.geometry.map}
    (trace : FormationTraceAcross ctx (.pi head tail) ⟨first.type, first.formation⟩
      ⟨next.type, next.formation⟩ comparison)
    (agrees : Section.Compares comparison first.member next.member)
    {actualFirst : SurfaceReading.ProductHead ctx.source} (picked : first.productHead = some actualFirst) :
    Nonempty (ProductTraceAcross ctx head tail actualFirst next) := by
  obtain ⟨actualNext, selected⟩ := trace.nextTrace.productAvailable
  obtain ⟨before⟩ := trace.firstTrace.productOrigin picked
  obtain ⟨after⟩ := trace.nextTrace.productOrigin selected
  have firstExact : ClosedTermCatalogue.ProductHead.components actualFirst = before.components :=
    Option.some.inj ((congrArg (fun read : InferredMember ctx.old => formationComponents read.formation)
      before.reads).trans (formationComponents_binder .pi before.components))
  have nextExact : ClosedTermCatalogue.ProductHead.components actualNext = after.components :=
    Option.some.inj ((congrArg (fun read : InferredMember ctx.new => formationComponents read.formation)
      after.reads).trans (formationComponents_binder .pi after.components))
  let common := before.across ctx after comparison agrees trace.sites trace.members
  let exactCommon : BinderTraceAcross ctx .pi head tail (ClosedTermCatalogue.ProductHead.components actualFirst)
      (ClosedTermCatalogue.ProductHead.components actualNext) actualFirst.member actualNext.member :=
    common.transport ctx firstExact nextExact (observed_member before.reads) (observed_member after.reads)
  let across : ProductHeadAcross TraceAligned ctx actualFirst next :=
    ⟨actualNext, selected, exactCommon.domainComparison, exactCommon.tailComparison,
      ⟨origin, domain, head, ⟨exactCommon.domainTrace⟩⟩, exactCommon.agrees⟩
  exact ⟨⟨across, exactCommon.domainTrace, exactCommon.tailTrace⟩⟩

/-- Stable sum selection for any common native Sigma trace. The
comparison uses the tail over the compared first projection. -/
theorem FormationTraceAcross.sum {ctx : SubstitutionContext} {origin : Presheaf.{0}}
    {domain : Small origin} {body : Small domain.family.total}
    {head : Derivation origin domain} {tail : Derivation _ body}
    {first : SurfaceReading ctx.source} {next : SurfaceReading ctx.target}
    {comparison : Comparison next.type first.type ctx.geometry.map}
    (trace : FormationTraceAcross ctx (.sigma head tail) ⟨first.type, first.formation⟩
      ⟨next.type, next.formation⟩ comparison)
    (agrees : Section.Compares comparison first.member next.member)
    {actualFirst : SurfaceReading.SumHead ctx.source} (picked : first.sumHead = some actualFirst) :
    Nonempty (SumTraceAcross ctx head tail actualFirst next) := by
  obtain ⟨actualNext, selected⟩ := trace.nextTrace.sumAvailable
  obtain ⟨before⟩ := trace.firstTrace.sumOrigin picked
  obtain ⟨after⟩ := trace.nextTrace.sumOrigin selected
  have firstExact : ClosedTermCatalogue.SumHead.components actualFirst = before.components :=
    Option.some.inj ((congrArg (fun read : InferredMember ctx.old => formationComponents read.formation)
      before.reads).trans (formationComponents_binder .sigma before.components))
  have nextExact : ClosedTermCatalogue.SumHead.components actualNext = after.components :=
    Option.some.inj ((congrArg (fun read : InferredMember ctx.new => formationComponents read.formation)
      after.reads).trans (formationComponents_binder .sigma after.components))
  let common := before.across ctx after comparison agrees trace.sites trace.members
  let exactCommon : BinderTraceAcross ctx .sigma head tail (ClosedTermCatalogue.SumHead.components actualFirst)
      (ClosedTermCatalogue.SumHead.components actualNext) actualFirst.member actualNext.member :=
    common.transport ctx firstExact nextExact (observed_member before.reads) (observed_member after.reads)
  let across : SumHeadAcross ctx actualFirst next :=
    ⟨actualNext, selected, exactCommon.domainComparison, exactCommon.tailComparison, exactCommon.agrees⟩
  exact ⟨⟨across, exactCommon.domainTrace, exactCommon.tailTrace⟩⟩

section Elimination

variable {ctx : SubstitutionContext} {sourceHost targetHost : LexicalHost} {origin : Presheaf.{0}}
variable {domain : Small origin} {body : Small domain.family.total}
variable {head : Derivation origin domain} {tail : Derivation _ body}
variable {principalCode : ctx.SourceTerm} {principal : SurfaceReading ctx.source}
variable (initial : Synthesizes sourceHost ctx.source ctx.sourceDecls principalCode principal)
variable (moved : RecheckedSynthesis targetHost ctx principalCode principal)

include initial

/-- Replay an application and retain its native tail origin after
restriction along the two actual arguments. The result can be used
as the principal operand of another elimination. -/
theorem ProductTraceAcross.application {first : SurfaceReading.ProductHead ctx.source}
    (picked : principal.productHead = some first)
    (heads : ProductTraceAcross ctx head tail first moved.reading)
    {argument : ctx.SourceTerm} {oldArg : SurfaceAt ctx.source first.head}
    {newArg : SurfaceAt ctx.target heads.across.next.head}
    (sourceArgument : Checks sourceHost ctx.source ctx.sourceDecls argument ⟨⟨first.domain, first.head⟩, none⟩ oldArg)
    (targetArgument : Checks targetHost ctx.target ctx.targetDecls (argument.subst ctx.written)
      ⟨⟨heads.across.next.domain, heads.across.next.head⟩, none⟩ newArg)
    (compares : Section.Compares heads.across.domainComparison oldArg.member newArg.member) :
    let result := first.applyExact oldArg.term
    Synthesizes sourceHost ctx.source ctx.sourceDecls (.apply principalCode argument) result ∧
      ∃ replayed : RecheckedSynthesis targetHost ctx (.apply principalCode argument) result,
        Nonempty (FormationTraceAcross ctx tail ⟨result.type, result.formation⟩
          ⟨replayed.reading.type, replayed.reading.formation⟩ replayed.comparison) := by
  let next := heads.across.next
  let headComparison := heads.across.domainComparison
  let tailComparison := heads.across.tailComparison
  let selectedComparison := selectedBody headComparison tailComparison oldArg.member newArg.member compares
  let result := next.applyExact newArg.term
  have sourceRule : Synthesizes sourceHost ctx.source ctx.sourceDecls (.apply principalCode argument)
      (first.applyExact oldArg.term) := .apply initial picked sourceArgument
  have targetRule : Synthesizes targetHost ctx.target ctx.targetDecls ((LexicalTerm.apply principalCode argument).subst ctx.written)
      result := .apply moved.synthesizes heads.across.selected targetArgument
  have agrees : Section.Compares selectedComparison (first.applyExact oldArg.term).member result.member :=
    pi_substitute_apply headComparison tailComparison first.member next.member oldArg.member newArg.member
      heads.across.agrees compares
  exact ⟨sourceRule, ⟨result, targetRule, selectedComparison, agrees⟩,
    ⟨heads.tailTrace.fibre ctx first.head next.head first.tail next.tail headComparison tailComparison
      oldArg.member newArg.member compares⟩⟩

/-- The first projection inherits the selected native domain trace. -/
theorem SumTraceAcross.firstProjection {first : SurfaceReading.SumHead ctx.source}
    (picked : principal.sumHead = some first) (heads : SumTraceAcross ctx head tail first moved.reading) :
    Synthesizes sourceHost ctx.source ctx.sourceDecls (.first principalCode) first.firstExact ∧
      ∃ replayed : RecheckedSynthesis targetHost ctx (.first principalCode) first.firstExact,
        Nonempty (FormationTraceAcross ctx head ⟨first.firstExact.type, first.firstExact.formation⟩
          ⟨replayed.reading.type, replayed.reading.formation⟩ replayed.comparison) := by
  let next := heads.across.next
  have sourceRead : principal.first = some first.firstExact :=
    (SurfaceReading.first_exact _ _).mpr ⟨first, picked, rfl⟩
  have targetRead : moved.reading.first = some next.firstExact :=
    (SurfaceReading.first_exact _ _).mpr ⟨next, heads.across.selected, rfl⟩
  have agrees : Section.Compares heads.across.domainComparison first.firstExact.member next.firstExact.member :=
    sigma_substitute_first heads.across.domainComparison heads.across.tailComparison first.member next.member heads.across.agrees
  exact ⟨.first initial sourceRead, ⟨next.firstExact, .first moved.synthesizes targetRead, _, agrees⟩,
    ⟨heads.domainTrace⟩⟩

/-- The second projection retains the native tail origin restricted
at the first projections actually selected by the two readings. -/
theorem SumTraceAcross.secondProjection {first : SurfaceReading.SumHead ctx.source}
    (picked : principal.sumHead = some first) (heads : SumTraceAcross ctx head tail first moved.reading) :
    Synthesizes sourceHost ctx.source ctx.sourceDecls (.second principalCode) first.secondExact ∧
      ∃ replayed : RecheckedSynthesis targetHost ctx (.second principalCode) first.secondExact,
        Nonempty (FormationTraceAcross ctx tail ⟨first.secondExact.type, first.secondExact.formation⟩
          ⟨replayed.reading.type, replayed.reading.formation⟩ replayed.comparison) := by
  let next := heads.across.next
  let headComparison := heads.across.domainComparison
  let tailComparison := heads.across.tailComparison
  have firstAgrees : Section.Compares headComparison (sigmaFirst first.member) (sigmaFirst next.member) :=
    sigma_substitute_first headComparison tailComparison first.member next.member heads.across.agrees
  let selectedComparison := selectedBody headComparison tailComparison (sigmaFirst first.member) (sigmaFirst next.member) firstAgrees
  have sourceRead : principal.second = some first.secondExact :=
    (SurfaceReading.second_exact _ _).mpr ⟨first, picked, rfl⟩
  have targetRead : moved.reading.second = some next.secondExact :=
    (SurfaceReading.second_exact _ _).mpr ⟨next, heads.across.selected, rfl⟩
  have agrees : Section.Compares selectedComparison first.secondExact.member next.secondExact.member :=
    sigma_substitute_second headComparison tailComparison first.member next.member heads.across.agrees
  exact ⟨.second initial sourceRead, ⟨next.secondExact, .second moved.synthesizes targetRead, _, agrees⟩,
    ⟨heads.tailTrace.fibre ctx first.head next.head first.tail next.tail headComparison tailComparison
      (sigmaFirst first.member) (sigmaFirst next.member) firstAgrees⟩⟩

/-- A nested pair of dependent second projections replays without any
head selection hypothesis for either the original or the compound
operand. Both complete lexical judgements are retained. -/
theorem trace_second_second {nextDomain : Small domain.family.total} {nextBody : Small nextDomain.family.total}
    (nextHead : Derivation _ nextDomain) (nextTail : Derivation _ nextBody)
    (trace : FormationTraceAcross ctx (.sigma head (.sigma nextHead nextTail))
      ⟨principal.type, principal.formation⟩ ⟨moved.reading.type, moved.reading.formation⟩ moved.comparison) :
    ∃ (result : SurfaceReading ctx.source),
      Synthesizes sourceHost ctx.source ctx.sourceDecls (.second (.second principalCode)) result ∧
      ∃ replayed : RecheckedSynthesis targetHost ctx (.second (.second principalCode)) result,
        Nonempty (FormationTraceAcross ctx nextTail ⟨result.type, result.formation⟩
          ⟨replayed.reading.type, replayed.reading.formation⟩ replayed.comparison) := by
  obtain ⟨first, firstPicked⟩ := trace.firstTrace.sumAvailable
  obtain ⟨heads⟩ := trace.sum moved.agrees firstPicked
  obtain ⟨firstRule, firstMoved, ⟨firstTrace⟩⟩ := SumTraceAcross.secondProjection initial moved firstPicked heads
  obtain ⟨second, secondPicked⟩ := firstTrace.firstTrace.sumAvailable
  obtain ⟨secondHeads⟩ := firstTrace.sum firstMoved.agrees secondPicked
  obtain ⟨secondRule, secondMoved, secondTrace⟩ := SumTraceAcross.secondProjection firstRule firstMoved secondPicked secondHeads
  exact ⟨second.secondExact, secondRule, secondMoved, secondTrace⟩

end Elimination

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
