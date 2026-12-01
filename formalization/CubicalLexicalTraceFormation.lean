import CubicalLexicalHeadProvenance
import CubicalLexicalReplay

namespace NatCubical.Glue.Sections.FormationCompiler.Comparison

open ScheduledRussellProducts (Small)

/-- The Cartesian comparison of a formation with itself, retaining
its actual displayed family and chosen Kan operations. -/
def nativeIdentity {context : Presheaf.{0}} (type : Small context) :
    Comparison type type (Map.identityMap context) :=
  ⟨FamilyMap.identityFamily type.family.projection,
    { lift := fun _ value _ => value
      lift_parameter := fun _ _ over => over
      lift_value := fun _ _ _ => rfl
      ext := fun _ same => same },
    FamilyMap.identity_preserves type.kan⟩

theorem nativeIdentity_pi {context : Presheaf.{0}} (domain : Small context) (body : Small domain.family.total) :
    (nativeIdentity domain).pi (nativeIdentity body) = nativeIdentity (domain.pi body) := by
  apply Comparison.equal_of_totalMap
  exact congrArg FamilyMap.value (DependentProduct.productMap_identity (nativeIdentity domain).lift)

theorem nativeIdentity_sigma {context : Presheaf.{0}} (domain : Small context) (body : Small domain.family.total) :
    (nativeIdentity domain).sigma (nativeIdentity body) = nativeIdentity (domain.sigma body) := by
  apply Comparison.equal_of_totalMap
  exact Map.equal_of_apply_eq (fun _ => rfl)

end NatCubical.Glue.Sections.FormationCompiler.Comparison

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small Former)

def readingExpected {context : Presheaf.{0}} {scope : Telescope context count}
    (value : SurfaceReading scope) : ExpectedType context :=
  ⟨value.type, value.formation⟩

/-- An ordinary formation trace relates the literal source formation
to the independently formed target, over their actual parameter map.
Opaque primitive choices can enter as leaves. A visible binder
retains separately the domain and the dependent tail comparisons. -/
inductive NativeFormationTrace : {old new : Presheaf.{0}} → (first : ExpectedType old) →
    (change : Map new old) → (next : ExpectedType new) → Comparison next.type first.type change → Prop
  | native {context : Presheaf.{0}} (first : ExpectedType context) :
      NativeFormationTrace first (Map.identityMap context) first (Comparison.nativeIdentity first.type)
  | primitive {old new : Presheaf.{0}} {first : ExpectedType old} {next : ExpectedType new}
      {change : Map new old} (comparison : Comparison next.type first.type change)
      (firstShape : first.form.ordinaryEtaShape = .opaqueHead)
      (nextShape : next.form.ordinaryEtaShape = .opaqueHead) :
      NativeFormationTrace first change next comparison
  | fromRebuild {old new : Presheaf.{0}} (first : ExpectedType old) (change : Map new old) :
      NativeFormationTrace first change (rebuiltExpected first.form change) (first.form.rebuild change).comparison
  | shared {ctx : SubstitutionContext} {origin : Presheaf.{0}} {original : Small origin}
      {form : Derivation origin original} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
      {comparison : Comparison next.type first.type ctx.geometry.map}
      (trace : FormationTraceAcross ctx form first next comparison) :
      NativeFormationTrace first ctx.geometry.map next comparison
  | binder {old new : Presheaf.{0}} {change : Map new old} (kind : Former)
      {domain : Small old} {nextDomain : Small new}
      {body : Small domain.family.total} {nextBody : Small nextDomain.family.total}
      {head : Derivation old domain} {nextHead : Derivation new nextDomain}
      {tail : Derivation _ body} {nextTail : Derivation _ nextBody}
      {domainCmp : Comparison nextDomain domain change} {tailCmp : Comparison nextBody body domainCmp.map.value}
      (first : NativeFormationTrace ⟨domain, head⟩ change ⟨nextDomain, nextHead⟩ domainCmp)
      (second : NativeFormationTrace ⟨body, tail⟩ domainCmp.map.value ⟨nextBody, nextTail⟩ tailCmp) :
      NativeFormationTrace (binderExpected kind head tail) change (binderExpected kind nextHead nextTail)
        (binderComparison kind domainCmp tailCmp)
  | fibre {old new : Presheaf.{0}} {change : Map new old}
      {domain : Small old} {nextDomain : Small new}
      {body : Small domain.family.total} {nextBody : Small nextDomain.family.total}
      {tail : Derivation _ body} {nextTail : Derivation _ nextBody}
      {domainCmp : Comparison nextDomain domain change} {tailCmp : Comparison nextBody body domainCmp.map.value}
      (trace : NativeFormationTrace ⟨body, tail⟩ domainCmp.map.value ⟨nextBody, nextTail⟩ tailCmp)
      (first : Section domain) (next : Section nextDomain) (agrees : Section.Compares domainCmp first next) :
      NativeFormationTrace ⟨_, .pull tail first.member⟩ change ⟨_, .pull nextTail next.member⟩
        (selectedBody domainCmp tailCmp first next agrees)

def NativeTraceAligned : ExpectedTypesAlong := fun ctx first next comparison =>
  NativeFormationTrace first ctx.geometry.map next comparison

private theorem formationTrace_shape {origin context : Presheaf.{0}} {original : Small origin}
    {form : Derivation origin original} {site : Map context origin} {expected : ExpectedType context}
    {comparison : Comparison expected.type original site}
    (trace : FormationTrace form site expected comparison) :
    expected.form.ordinaryEtaShape = form.ordinaryEtaShape := by
  induction trace with
  | rebuild site => exact form.rebuild_ordinaryEtaShape site
  | pull _ _ same => exact same
  | rebuildStep _ change same => exact (Derivation.rebuild_ordinaryEtaShape _ change).trans same

theorem NativeFormationTrace.ordinaryShape {old new : Presheaf.{0}} {first : ExpectedType old}
    {next : ExpectedType new} {change : Map new old} {comparison : Comparison next.type first.type change}
    (trace : NativeFormationTrace first change next comparison) :
    next.form.ordinaryEtaShape = first.form.ordinaryEtaShape := by
  induction trace with
  | native _ => rfl
  | primitive _ firstShape nextShape => exact nextShape.trans firstShape.symm
  | fromRebuild first change => exact first.form.rebuild_ordinaryEtaShape change
  | shared common => exact (formationTrace_shape common.nextTrace).trans (formationTrace_shape common.firstTrace).symm
  | binder kind _ _ heads tails =>
    cases kind
    · exact congrArg FormationCompiler.OrdinaryEtaShape.function tails
    · rw [show (binderExpected .sigma _ _).form.ordinaryEtaShape =
        FormationCompiler.OrdinaryEtaShape.pair _ _ from rfl]
      exact (congrArg (fun first => FormationCompiler.OrdinaryEtaShape.pair first _) heads).trans
        (congrArg (FormationCompiler.OrdinaryEtaShape.pair _) tails)
  | fibre _ _ _ _ same => exact same

theorem NativeFormationTrace.productAvailable {old new : Presheaf.{0}} {count nextCount : Nat}
    {source : Telescope old count} {target : Telescope new nextCount}
    {first : SurfaceReading source} {next : SurfaceReading target} {change : Map new old}
    {comparison : Comparison next.type first.type change}
    (trace : NativeFormationTrace (readingExpected first) change (readingExpected next) comparison) :
    next.productHead.isSome = first.productHead.isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [next.productHead_available, first.productHead_available]
  exact ⟨fun ⟨body, shaped⟩ => ⟨body, trace.ordinaryShape.symm.trans shaped⟩,
    fun ⟨body, shaped⟩ => ⟨body, trace.ordinaryShape.trans shaped⟩⟩

theorem NativeFormationTrace.sumAvailable {old new : Presheaf.{0}} {count nextCount : Nat}
    {source : Telescope old count} {target : Telescope new nextCount}
    {first : SurfaceReading source} {next : SurfaceReading target} {change : Map new old}
    {comparison : Comparison next.type first.type change}
    (trace : NativeFormationTrace (readingExpected first) change (readingExpected next) comparison) :
    next.sumHead.isSome = first.sumHead.isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [next.sumHead_available, first.sumHead_available]
  exact ⟨fun ⟨head, body, shaped⟩ => ⟨head, body, trace.ordinaryShape.symm.trans shaped⟩,
    fun ⟨head, body, shaped⟩ => ⟨head, body, trace.ordinaryShape.trans shaped⟩⟩

/-- The expected-type checker chooses the literal native binder in a
visible formation. This is the actual option for both head kinds. -/
theorem selectedBinder_direct {context : Presheaf.{0}} (kind : Former)
    {domain : Small context} {body : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation _ body) :
    selectedBinder kind (binderExpected kind head tail) head tail .direct := by
  cases kind <;> rfl

/-- Both exact checking sites are direct for independently formed
literal binders. Their children carry traces under their actual
domain and lifted binder comparisons. -/
def nativeBinderAcross (ctx : SubstitutionContext) (kind : Former)
    {domain : Small ctx.old} {nextDomain : Small ctx.new}
    {body : Small domain.family.total} {nextBody : Small nextDomain.family.total}
    (head : Derivation ctx.old domain) (nextHead : Derivation ctx.new nextDomain)
    (tail : Derivation _ body) (nextTail : Derivation _ nextBody)
    (domainCmp : Comparison nextDomain domain ctx.geometry.map)
    (tailCmp : Comparison nextBody body domainCmp.map.value)
    (domains : NativeTraceAligned ctx ⟨domain, head⟩ ⟨nextDomain, nextHead⟩ domainCmp)
    (tails : NativeTraceAligned (ctx.termBinder head nextHead domainCmp) ⟨body, tail⟩ ⟨nextBody, nextTail⟩ tailCmp) :
    BinderAcross NativeTraceAligned ctx kind
      (binderComparison (nextHead := nextHead) (nextTail := nextTail) kind domainCmp tailCmp) head tail .direct :=
  ⟨nextDomain, nextBody, nextHead, nextTail, .direct, selectedBinder_direct kind nextHead nextTail, domainCmp, tailCmp,
    domains, tails, IntroductionComparison.direct ctx (binderComparison kind domainCmp tailCmp)⟩

/-- The source and target checker actually selected these primitive
formations, with trace evidence over the mixed context. -/
def TracedTypeNamesAlong (sourceHost targetHost : LexicalHost) : Prop :=
  ∀ (ctx : SubstitutionContext) {label : Nat} {first : ExpectedType ctx.old},
    sourceHost.typeName ctx.source label = some first →
    ∃ (next : ExpectedType ctx.new) (comparison : Comparison next.type first.type ctx.geometry.map),
      targetHost.typeName ctx.target label = some next ∧
      NativeFormationTrace first ctx.geometry.map next comparison

theorem TracedTypeNamesAlong.ofOpaque {sourceHost targetHost : LexicalHost}
    (names : TypeNamesAlong sourceHost targetHost)
    (sourceOpaque : ∀ {old : Presheaf.{0}} {count : Nat} {source : Telescope old count}
      {label : Nat} {first : ExpectedType old}, sourceHost.typeName source label = some first →
        first.form.ordinaryEtaShape = .opaqueHead)
    (targetOpaque : ∀ {new : Presheaf.{0}} {count : Nat} {target : Telescope new count}
      {label : Nat} {next : ExpectedType new}, targetHost.typeName target label = some next →
        next.form.ordinaryEtaShape = .opaqueHead) :
    TracedTypeNamesAlong sourceHost targetHost := by
  intro ctx label first supplied
  obtain ⟨next, declared, ⟨compare⟩⟩ := names ctx.geometry supplied
  exact ⟨next, compare, declared, .primitive compare (sourceOpaque supplied) (targetOpaque declared)⟩

structure TracedFormationReplay (host : LexicalHost) (ctx : SubstitutionContext)
    (written : LexicalType ctx.n ctx.source.dimensionCount) (original : TypeReading ctx.old) where
  replay : RecheckedFormation host ctx.target ctx.targetDecls (written.subst ctx.written)
    original.expected.type ctx.geometry.map
  trace : NativeFormationTrace original.expected ctx.geometry.map replay.reading.expected replay.comparison
  metadata : replay.reading.canonicalPath.isSome = false

private theorem traceOrdinaryFormationBelow {sourceHost targetHost : LexicalHost}
    (names : TracedTypeNamesAlong sourceHost targetHost) (fuel : Nat) :
    ∀ (ctx : SubstitutionContext) {written : LexicalType ctx.n ctx.source.dimensionCount} {original : TypeReading ctx.old},
      Forms sourceHost ctx.source ctx.sourceDecls written original → written.weight < fuel → ¬ containsPath written →
      Nonempty (TracedFormationReplay targetHost ctx written original) := by
  induction fuel with
  | zero =>
    intro ctx written original formed size ordinary
    exact (Nat.not_lt_zero _ size).elim
  | succ fuel recursive =>
    intro ctx written original formed size ordinary
    cases formed with
    | name supplied =>
      obtain ⟨next, compare, accepted, trace⟩ := names ctx supplied
      exact ⟨⟨⟨⟨next, none⟩, .name accepted, compare⟩, trace, rfl⟩⟩
    | pi domain codomain =>
      rename_i oldHead oldTail headCode tailCode
      have headSize := Nat.lt_of_le_of_lt (Nat.le_add_right headCode.weight tailCode.weight) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨head⟩ := recursive ctx domain headSize (fun path => ordinary (.inl path))
      let under := ctx.termBinder oldHead.expected.form head.replay.reading.expected.form head.replay.comparison
      have tailSize := Nat.lt_of_le_of_lt (Nat.le_add_left tailCode.weight headCode.weight) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨tail⟩ := recursive under codomain tailSize (fun path => ordinary (.inr path))
      exact ⟨⟨⟨_, .pi head.replay.formed tail.replay.formed, head.replay.comparison.pi tail.replay.comparison⟩,
        .binder .pi head.trace tail.trace, rfl⟩⟩
    | sigma domain codomain =>
      rename_i oldHead oldTail headCode tailCode
      have headSize := Nat.lt_of_le_of_lt (Nat.le_add_right headCode.weight tailCode.weight) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨head⟩ := recursive ctx domain headSize (fun path => ordinary (.inl path))
      let under := ctx.termBinder oldHead.expected.form head.replay.reading.expected.form head.replay.comparison
      have tailSize := Nat.lt_of_le_of_lt (Nat.le_add_left tailCode.weight headCode.weight) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨tail⟩ := recursive under codomain tailSize (fun path => ordinary (.inr path))
      exact ⟨⟨⟨_, .sigma head.replay.formed tail.replay.formed, head.replay.comparison.sigma tail.replay.comparison⟩,
        .binder .sigma head.trace tail.trace, rfl⟩⟩
    | path _ _ _ => exact (ordinary True.intro).elim

/-- Recursively replay a path-free written formation. The actual
target domain comparison supplies the binder context for its tail. -/
theorem traceOrdinaryFormation {sourceHost targetHost : LexicalHost}
    (names : TracedTypeNamesAlong sourceHost targetHost) (ctx : SubstitutionContext)
    {written : LexicalType ctx.n ctx.source.dimensionCount} {original : TypeReading ctx.old}
    (formed : Forms sourceHost ctx.source ctx.sourceDecls written original) (ordinary : ¬ containsPath written) :
    Nonempty (TracedFormationReplay targetHost ctx written original) :=
  traceOrdinaryFormationBelow names (written.weight + 1) ctx formed (Nat.lt_succ_self _) ordinary

/-- An independently accepted target formation is exactly the
target reading in the trace, by determinism of lexical inference. -/
theorem traceOrdinaryFormationAt {sourceHost targetHost : LexicalHost}
    (names : TracedTypeNamesAlong sourceHost targetHost) (ctx : SubstitutionContext)
    {written : LexicalType ctx.n ctx.source.dimensionCount}
    {original : TypeReading ctx.old} {next : TypeReading ctx.new}
    (firstFormed : Forms sourceHost ctx.source ctx.sourceDecls written original) (ordinary : ¬ containsPath written)
    (nextFormed : Forms targetHost ctx.target ctx.targetDecls (written.subst ctx.written) next) :
    ∃ comparison : Comparison next.expected.type original.expected.type ctx.geometry.map,
      NativeTraceAligned ctx original.expected next.expected comparison := by
  obtain ⟨moved⟩ := traceOrdinaryFormation names ctx firstFormed ordinary
  have accepted := (inferType_iff targetHost ctx.target ctx.targetDecls _ next).mpr nextFormed
  have exactTarget := Option.some.inj (moved.replay.accepts.symm.trans accepted)
  subst next
  exact ⟨moved.replay.comparison, moved.trace⟩

/-- A written annotation contributes the trace of its actual checked
formation. The body is checked in each of those two selected formations. -/
theorem TracedFormationReplay.annotation {sourceHost targetHost : LexicalHost} {ctx : SubstitutionContext}
    {written : LexicalType ctx.n ctx.source.dimensionCount} {original : TypeReading ctx.old}
    (formation : Forms sourceHost ctx.source ctx.sourceDecls written original)
    (moved : TracedFormationReplay targetHost ctx written original)
    {body : ctx.SourceTerm} {first : SurfaceAt ctx.source original.expected.form}
    {next : SurfaceAt ctx.target moved.replay.reading.expected.form}
    (firstCheck : Checks sourceHost ctx.source ctx.sourceDecls body original first)
    (nextCheck : Checks targetHost ctx.target ctx.targetDecls (body.subst ctx.written) moved.replay.reading next)
    (agrees : Section.Compares moved.replay.comparison first.member next.member) :
    let result := SurfaceReading.ofDecorated first.term
    Synthesizes sourceHost ctx.source ctx.sourceDecls (.annotate written body) result ∧
      ∃ replayed : RecheckedSynthesis targetHost ctx (.annotate written body) result,
        replayed.reading = .ofDecorated next.term ∧
        NativeTraceAligned ctx (readingExpected result) (readingExpected replayed.reading) replayed.comparison := by
  refine ⟨.annotate formation firstCheck, ⟨.ofDecorated next.term,
    .annotate moved.replay.formed nextCheck, moved.replay.comparison, agrees⟩, rfl, ?_⟩
  have oldFormation := first.formation
  have newFormation := next.formation
  change NativeFormationTrace ⟨_, first.term.read.formation⟩ ctx.geometry.map
    ⟨_, next.term.read.formation⟩ moved.replay.comparison
  rw [oldFormation, newFormation]
  exact moved.trace

/-- The checker accepts the ordinary annotation on both sides,
provided its body rechecks at the actual target formation. This
callback is local to the annotation and may use its native trace. -/
theorem traceOrdinaryAnnotation {sourceHost targetHost : LexicalHost}
    (names : TracedTypeNamesAlong sourceHost targetHost) (ctx : SubstitutionContext)
    {written : LexicalType ctx.n ctx.source.dimensionCount} {original : TypeReading ctx.old}
    (formation : Forms sourceHost ctx.source ctx.sourceDecls written original) (ordinary : ¬ containsPath written)
    {body : ctx.SourceTerm} {first : SurfaceAt ctx.source original.expected.form}
    (checked : Checks sourceHost ctx.source ctx.sourceDecls body original first)
    (replayBody : ∀ (moved : TracedFormationReplay targetHost ctx written original),
      ∃ next : SurfaceAt ctx.target moved.replay.reading.expected.form,
        checkWithDeclarations targetHost ctx.target ctx.targetDecls (body.subst ctx.written) moved.replay.reading = some next ∧
        Section.Compares moved.replay.comparison first.member next.member) :
    let result := SurfaceReading.ofDecorated first.term
    synthesizeWithDeclarations sourceHost ctx.source ctx.sourceDecls (.annotate written body) = some result ∧
      ∃ replayed : RecheckedSynthesis targetHost ctx (.annotate written body) result,
        synthesizeWithDeclarations targetHost ctx.target ctx.targetDecls ((LexicalTerm.annotate written body).subst ctx.written) =
          some replayed.reading ∧
        NativeTraceAligned ctx (readingExpected result) (readingExpected replayed.reading) replayed.comparison := by
  obtain ⟨moved⟩ := traceOrdinaryFormation names ctx formation ordinary
  obtain ⟨next, accepted, agrees⟩ := replayBody moved
  have targetCheck := (check_iff targetHost ctx.target ctx.targetDecls _ moved.replay.reading next).mp accepted
  obtain ⟨sourceSynth, replayed, _, trace⟩ := moved.annotation formation checked targetCheck agrees
  exact ⟨(synthesize_iff sourceHost ctx.source ctx.sourceDecls _ _).mpr sourceSynth, replayed, replayed.accepts, trace⟩

private theorem ordinaryFormation_metadata {host : LexicalHost} {context : Presheaf.{0}}
    {scope : Telescope context count} {declarations : VariableDeclarations scope}
    {written : LexicalType count scope.dimensionCount} {reading : TypeReading context}
    (formed : Forms host scope declarations written reading) (ordinary : ¬ containsPath written) :
    reading.canonicalPath.isSome = false := by
  cases formed
  all_goals first | rfl | exact (ordinary True.intro).elim

/-- The generic term replay supplies the annotation body whenever
its alignment admits the native trace. The annotation contributes
no further check, comparison, or head-selection hypothesis. -/
theorem traceOrdinaryAnnotationWithReplay {sourceHost targetHost : LexicalHost}
    (names : TracedTypeNamesAlong sourceHost targetHost) (rules : CubicalReplayRules sourceHost targetHost)
    (ctx : SubstitutionContext) (allowed : rules.admissible ctx)
    {written : LexicalType ctx.n ctx.source.dimensionCount} {original : TypeReading ctx.old}
    (formation : Forms sourceHost ctx.source ctx.sourceDecls written original) (ordinary : ¬ containsPath written)
    {body : ctx.SourceTerm} {first : SurfaceAt ctx.source original.expected.form}
    (checked : Checks sourceHost ctx.source ctx.sourceDecls body original first)
    (admit : ∀ {next : ExpectedType ctx.new} {change : Comparison next.type original.expected.type ctx.geometry.map},
      NativeTraceAligned ctx original.expected next change → rules.aligned ctx original.expected next change) :
    let result := SurfaceReading.ofDecorated first.term
    synthesizeWithDeclarations sourceHost ctx.source ctx.sourceDecls (.annotate written body) = some result ∧
      ∃ replayed : RecheckedSynthesis targetHost ctx (.annotate written body) result,
        synthesizeWithDeclarations targetHost ctx.target ctx.targetDecls ((LexicalTerm.annotate written body).subst ctx.written) =
          some replayed.reading ∧
        NativeTraceAligned ctx (readingExpected result) (readingExpected replayed.reading) replayed.comparison :=
  traceOrdinaryAnnotation names ctx formation ordinary checked fun moved =>
    recheckTerm rules ctx allowed checked moved.replay.comparison (admit moved.trace)
      ((ordinaryFormation_metadata formation ordinary).trans moved.metadata.symm)

namespace TraceFormationExample

open PresheafNat (terminal fibrantNat)
open BoundSides (Dimension)
open Russell.UATransport (intervalEndpoint)

private def catalogue (label : Nat) : Option (ExpectedType terminal) :=
  if label = 0 then some ⟨fibrantNat, .given fibrantNat⟩ else none

private def reject : LexicalHost where
  conversions := ⟨fun _ _ => none⟩
  typeName _ _ := none
  termName _ _ := none
  pathHead _ := none
  pathBoundary _ := none
  glueBoundary _ := none
  kanBoundary _ _ := none

private def host := ClosedTypeCatalogue.install catalogue reject

private theorem nameOpaque {context : Presheaf.{0}} {scope : Telescope context count}
    {label : Nat} {expected : ExpectedType context} (found : host.typeName scope label = some expected) :
    expected.form.ordinaryEtaShape = .opaqueHead := by
  have accepted : ClosedTypeCatalogue.lookup catalogue scope label = some expected := found
  obtain ⟨closed, selected, rfl⟩ := Option.map_eq_some_iff.mp accepted
  unfold catalogue at selected
  split at selected
  · cases Option.some.inj selected
    rfl
  · contradiction

private abbrev root := Telescope.empty terminal
private abbrev source := Telescope.dimension (.term root fibrantNat)
private abbrev target := Telescope.dimension root

private def seven : Section fibrantNat :=
  ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def negative : Dimension target.dimensionCount := .literal ⟨0, by decide⟩ false

private def signed : LexicalSubstitution 1 source.dimensionCount 0 target.dimensionCount :=
  ⟨fun _ => .name 7, fun _ => negative⟩

private def geometry : LexicalSubstitution.Geometry source target signed :=
  .ofMap (MixedSubstitution.pairDimension
    ⟨fun site => seven.member.apply site.1, fun _ _ => rfl⟩
    (DependentPaths.scopedPosition target negative)) (fun index => by
      change Fin 1 at index
      have zero : index = 0 := Subsingleton.elim _ _
      subst index
      exact Map.equal_of_apply_eq fun _ => rfl)

private def contextChange : SubstitutionContext :=
  ⟨source, target, signed, geometry, .default source, .default target⟩

private def nested : LexicalType 1 source.dimensionCount := .pi (.name 0) (.sigma (.name 0) (.name 0))

private theorem namedNat {context : Presheaf.{0}} {scope : Telescope context count} (decls : VariableDeclarations scope) :
    Forms host scope decls (.name 0) ⟨ClosedTypeCatalogue.instantiate ⟨fibrantNat, .given fibrantNat⟩ context, none⟩ :=
  .name rfl

/-- The nonidentity substitution installs a concrete value into the
term field and reverses the dimension at its lower target vertex. -/
theorem signedCoordinates : geometry.map.apply (d := 0) ((), intervalEndpoint false) =
    (⟨(), (7 : Nat)⟩, intervalEndpoint true) :=
  rfl

/-- A nested written Pi/Sigma formation rechecks over the actual
signed mixed change and carries structural native trace evidence. -/
theorem nestedSignedTrace :
    ∃ original : TypeReading contextChange.old,
      inferTypeWithDeclarations host source contextChange.sourceDecls nested = some original ∧
      ∃ moved : TracedFormationReplay host contextChange nested original,
        inferTypeWithDeclarations host target contextChange.targetDecls (nested.subst signed) = some moved.replay.reading := by
  have initial : ∃ original, Forms host source contextChange.sourceDecls nested original :=
    ⟨_, .pi (namedNat _) (.sigma (namedNat _) (namedNat _))⟩
  obtain ⟨original, formed⟩ := initial
  have names := TracedTypeNamesAlong.ofOpaque
    (ClosedTypeCatalogue.namesAlong catalogue reject reject) (fun accepted => nameOpaque accepted)
    (fun accepted => nameOpaque accepted)
  obtain ⟨moved⟩ := traceOrdinaryFormation names contextChange formed (by simp [nested, containsPath])
  exact ⟨original, (inferType_iff host _ _ _ _).mpr formed, moved, moved.replay.accepts⟩

end TraceFormationExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
