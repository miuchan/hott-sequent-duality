import CubicalCheckedCodeExposureCompletion
import CubicalUnitalPrincipalOrigin

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CodeExposurePrincipalOrigin

open SimpleFunctions (ReductionPath ReductionJoin)
open BoundSides (Dimension)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open RankedOriginCompletion (WrittenSystem SignedReplay NativeJoin emitted WrittenConversion)
open OriginCompletion (compileState canonicalCompiler)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
  {host : Host}

/-- Use the same written presentation checked by the full canonical
compiler, before its last normalization of units and adjacent cuts. -/
def presented (source : CutSource s decls) : CutSource s decls :=
  source.exposeCodePresentations.normalizeAnnotations

theorem compiler_presents (host : Host) (source : CutSource s decls) :
    eliminateCanonicalExposure host (scriptClass source) = canonicalCompiler host (scriptClass (presented source)) :=
  rfl

private theorem compiler_of_fixed_presentation (host : Host) (source : CutSource s decls)
    (fixed : canonicalUnitalClass (scriptClass (presented source)) = scriptClass (presented source)) :
    eliminateCanonicalExposure host (scriptClass source) = eliminateUnital host (presented source) := by
  rw [compiler_presents, canonicalCompiler, fixed]
  rfl

theorem presented_cutFree (source : CutSource s decls) :
    (presented source).SourceCutFree ↔ source.SourceCutFree := by
  induction source <;>
    simp_all only [presented, exposeCodePresentations, normalizeAnnotations, mapAnnotations, SourceCutFree]

/-- The legacy source relation supplies the actual contextual
principal step. Its witness checks both endpoints with the same
compiler as units, annotations and checked code exposures. -/
def PrincipalStep (host : Host) (first next : ScriptClass s decls) : Prop :=
  QuotientScriptStep (principalRules host) first next ∧
    ∃ left right,
      eliminateCanonicalExposure host first = some left ∧ eliminateCanonicalExposure host next = some right ∧
        NativeJoin (emitted left) (emitted right)

/-- One source system with a shared checked compiler and the original
exposure rank. The principal branch decreases its primary component. -/
def system (host : Host) : WrittenSystem s decls ((Nat × Nat) × Nat) where
  moves first next := QuotientScriptStep (checkedCodeExposureRules host) first next ∨ PrincipalStep host first next
  rank := checkedCodeExposureRank
  decreases := by
    intro first next move
    rcases move with exposure | ⟨⟨source,target,principal,rfl,rfl⟩,_⟩
    · exact checkedCodeExposure_rank_lt exposure
    · exact .left _ _ (.left _ _ (principal.decreases (principalRules_decrease host)))

theorem signedReplay (host : Host) :
    SignedReplay (system (s := s) (decls := decls) host) (eliminateCanonicalExposure host) := by
  intro first next read moved checked
  rcases moved with (exposure | ⟨actual,left,right,foundLeft,foundRight,join⟩) |
    (exposure | ⟨actual,left,right,foundLeft,foundRight,join⟩)
  · exact ⟨read,(eliminateCanonicalExposure_step host exposure).symm.trans checked,ReductionJoin.refl _ _⟩
  · exact ⟨right,foundRight,Option.some.inj (foundLeft.symm.trans checked) ▸ join⟩
  · exact ⟨read,(eliminateCanonicalExposure_step host exposure).trans checked,ReductionJoin.refl _ _⟩
  · exact ⟨left,foundLeft,Option.some.inj (foundRight.symm.trans checked) ▸ join.symm⟩

/-- A certified principal computation in the presented programs
can be brought back to the original relation when its original
contextual step is known. -/
theorem principal_of_presented {first next : CutSource s decls}
    (actual : ContextStep (principalRules host) first next)
    (projected : UnitalPrincipalOrigin.CanonicalPrincipalStep host
      (scriptClass (presented first)) (scriptClass (presented next))) :
    PrincipalStep host (scriptClass first) (scriptClass next) := by
  obtain ⟨_,left,right,before,after,joins⟩ := projected
  exact ⟨⟨first,next,actual,rfl,rfl⟩,left,right,
    (compiler_presents host first).trans before,(compiler_presents host next).trans after,joins⟩

private theorem reverseConversion {base : RootRelation} {first next : ScriptClass s decls}
    (path : ScriptClassConversion base first next) : ScriptClassConversion base next first := by
  induction path with
  | refl => exact .refl _
  | more edge _ tail => exact tail.trans (.single (edge.elim Or.inr Or.inl))

/-- Computed Path beta adds a genuine source conversion. Even after
quoting and decoded presentation, the old unit/fusion/annotation/
exposure equations alone cannot turn this normal head into its cut. -/
theorem computedPath_not_administrative {body : CutSource s.dimension decls.dimensionExtension}
    (free : body.SourceCutFree) (position : Dimension s.dimensionCount) :
    ¬ ScriptClassConversion (checkedCodeExposureRules host)
      (scriptClass (.pathApply (.pathAbstract body) position))
      (scriptClass (.cut (Lexical.SubstitutionContext.singleDimension decls position) body)) := by
  intro moves
  have project {first next : ScriptClass s decls}
      (move : QuotientScriptStep (checkedCodeExposureRules host) first next) :
      ScriptClassConversion unitalAnnotationRules (exposeCodeClass first) (exposeCodeClass next) :=
    (checkedCodeExposure_projects move).lift id (fun edge => .single (.inl edge))
  have exposed := moves.lift exposeCodeClass (fun edge => edge.elim project
    (fun backward => reverseConversion (project backward)))
  have normal := canonicalUnitalAnnotationClass_eq_iff_conversion.mpr exposed
  change canonicalUnitalClass (scriptClass (presented (.pathApply (.pathAbstract body) position))) =
    canonicalUnitalClass (scriptClass (presented
      (.cut (Lexical.SubstitutionContext.singleDimension decls position) body))) at normal
  exact UnitalPrincipalOrigin.computedPath_not_unital ((presented_cutFree body).mpr free) position
    (unitalScriptClass_eq_iff_join.mpr (canonicalUnitalClass_eq_iff_join.mp normal))

/-- Computed Path beta is an actual edge of the shared graph.
The original compiler admits the principal root, and the full
presentation may replace code and annotation syntax in its body. -/
theorem computedPath {body : CutSource s.dimension decls.dimensionExtension} {legacy read : SurfaceReading s.dimension}
    (bodyAt : Derives host body legacy) (checked : eliminateUnital host (presented body) = some read)
    (free : body.SourceCutFree) (position : Dimension s.dimensionCount) :
    PrincipalStep host
      (scriptClass (.pathApply (.pathAbstract body) position))
      (scriptClass (.cut (Lexical.SubstitutionContext.singleDimension decls position) body)) := by
  let ctx := Lexical.SubstitutionContext.singleDimension decls position
  let before : CutSource s decls := .pathApply (.pathAbstract body) position
  let after : CutSource s decls := .cut ctx body
  have preparedFree := (presented_cutFree body).mpr free
  have beforeFree : (presented before).SourceCutFree := preparedFree
  have afterFixed : canonicalUnitalClass (scriptClass (presented after)) = scriptClass (presented after) :=
    canonicalUnital_single_nondegenerate_cut preparedFree (by
      rintro ⟨_,same⟩
      change s.dimensionCount + 1 = s.dimensionCount at same
      omega)
  obtain ⟨left,right,firstFound,nextFound,joins⟩ := eliminateUnital_computedPath checked position
  exact ⟨⟨before,after,.root (.path bodyAt position),rfl,rfl⟩,left,right,
    (compiler_of_fixed_presentation host before beforeFree.canonicalUnital_eq).trans firstFound,
    (compiler_of_fixed_presentation host after afterFixed).trans nextFound,joins⟩

/-- For an accepted full-compiler Path redex, extract the presented
body check directly from that acceptance. The compiler needs no
separate witness supplied by a client for the canonical premise. -/
theorem computedPath_of_accepted {body : CutSource s.dimension decls.dimensionExtension}
    {legacy : SurfaceReading s.dimension} {redexRead : SurfaceReading s}
    (old : Derives host body legacy) (free : body.SourceCutFree) (position : Dimension s.dimensionCount)
    (accepted : eliminateCanonicalExposure host (scriptClass (.pathApply (.pathAbstract body) position)) = some redexRead) :
    PrincipalStep host (scriptClass (.pathApply (.pathAbstract body) position))
      (scriptClass (.cut (Lexical.SubstitutionContext.singleDimension decls position) body)) := by
  let redex : CutSource s decls := .pathApply (.pathAbstract body) position
  have redexFree : (presented redex).SourceCutFree := (presented_cutFree body).mpr free
  have canonical := compiler_of_fixed_presentation host redex redexFree.canonicalUnital_eq
  change eliminateCanonicalExposure host (scriptClass redex) = some redexRead at accepted
  rw [canonical] at accepted
  cases bodyCheck : eliminateUnital host (presented body) with
  | none =>
    change eliminateWith host unitalReading (.pathApply (.pathAbstract (presented body)) position) = _ at accepted
    simp only [eliminateWith] at accepted
    change ((((eliminateUnital host (presented body)).map
      (fun read => SurfaceReading.ofDecorated (.pathAbstract read.term))).map unitalReading).bind
        (fun read => read.pathApplyScoped position)).map unitalReading = _ at accepted
    rw [bodyCheck] at accepted
    cases accepted
  | some _ => exact computedPath old bodyCheck free position

/-- The ordinary lambda branch uses the actual argument section
selected at the presented domain. Its equality with the section of
the original rule ensures that both cuts use the same written geometry. -/
theorem lambda {domain : Small c} {head : Derivation c domain}
    {body : CutSource (.term s domain) (decls.termExtension head)} {arg : CutSource s decls}
    {legacyBody : SurfaceReading (.term s domain)} {legacyArg : SurfaceReading s} {legacy : SurfaceAt s head}
    {newBody : SurfaceReading (.term s domain)} {newArg : SurfaceReading s} {used : SurfaceAt s head}
    (oldBody : Derives host body legacyBody) (oldArg : Derives host arg legacyArg)
    (oldSelected : legacyArg.coerce host.lexical.conversions head = some legacy)
    (bodyAt : eliminateUnital host (presented body) = some newBody)
    (argAt : eliminateUnital host (presented arg) = some newArg)
    (selected : newArg.coerce host.lexical.conversions head = some used)
    (agrees : legacy.member = used.member) (fixedDomain : head.unital = head)
    (bodyFree : body.SourceCutFree) (argFree : arg.SourceCutFree) (code : LexicalTerm n s.dimensionCount) :
    PrincipalStep host
      (scriptClass (.apply (.lambda head body) arg))
      (scriptClass (.cut (Lexical.SubstitutionContext.singleTerm decls head code used.member) body)) := by
  let before : CutSource s decls := .apply (.lambda head body) arg
  let cutWith (member : Section domain) : CutSource s decls :=
    .cut (Lexical.SubstitutionContext.singleTerm decls head code member) body
  let after := cutWith used.member
  have beforeFree := (presented_cutFree before).mpr (show before.SourceCutFree from ⟨bodyFree,argFree⟩)
  have afterFixed : canonicalUnitalClass (scriptClass (presented after)) = scriptClass (presented after) :=
    canonicalUnital_single_nondegenerate_cut ((presented_cutFree body).mpr bodyFree) (by
      rintro ⟨same,_⟩
      change n + 1 = n at same
      omega)
  obtain ⟨left,right,firstFound,nextFound,joins⟩ := eliminateUnital_lambda bodyAt argAt selected fixedDomain code
  have step : PrincipalRoot host before (cutWith legacy.member) := .lambda oldBody oldArg oldSelected code
  have same : cutWith legacy.member = after := congrArg cutWith agrees
  exact ⟨⟨before,after,.root (same ▸ step),rfl,rfl⟩,left,right,
    (compiler_of_fixed_presentation host before beforeFree.canonicalUnital_eq).trans firstFound,
    (compiler_of_fixed_presentation host after afterFixed).trans nextFound,joins⟩

/-- A mixed signed path rechecks the other written origin in the
same compiler and supplies the actual native proof comparison. -/
theorem replay_conversion {first next : ScriptClass s decls}
    (path : WrittenConversion (system host) first next) {read : SurfaceReading s}
    (checked : eliminateCanonicalExposure host first = some read) :
    ∃ result, eliminateCanonicalExposure host next = some result ∧ NativeJoin (emitted read) (emitted result) := by
  let start := compileState checked
  obtain ⟨finish,written,native,_⟩ := RankedOriginCompletion.lift_writtenConversion (signedReplay host)
    (input := start) path
  obtain ⟨result,accepted,joined⟩ := finish.fits
  rw [native] at joined
  exact ⟨result,written ▸ accepted,joined.symm⟩

theorem emissions_join_iff_written {first next : CutSource s decls} {left right : SurfaceReading s}
    (before : eliminateCanonicalExposure host (scriptClass first) = some left)
    (after : eliminateCanonicalExposure host (scriptClass next) = some right) :
    ReductionJoin RankedOriginCompletion.Step
      (RankedOriginCompletion.complete (system host) (compileState before))
      (RankedOriginCompletion.complete (system host) (compileState after)) ↔
      WrittenConversion (system host) (scriptClass first) (scriptClass next) :=
  RankedOriginCompletion.join_iff_written (signedReplay host)

/-- The common graph emits a literal cut-free proof at its terminal
state and reads back the full canonical presentation at any receiver. -/
theorem normalizes_input {written : CutSource s decls} {read : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host (scriptClass written) = some read) :
    ∃ (normal : OriginCompletion.State (eliminateCanonicalExposure host)) (output : ParameterSurface s),
      ReductionPath RankedOriginCompletion.Step
        (RankedOriginCompletion.complete (system host) (compileState accepted))
        (RankedOriginCompletion.complete (system host) normal) ∧
      (∀ next, ¬ RankedOriginCompletion.Step (RankedOriginCompletion.complete (system host) normal) next) ∧
      (∀ next, ¬ (system host).moves normal.written next) ∧ output.CutFreeSyntax ∧
      ∀ receiver : Conversions, output.infer receiver = observeUnital host (presented written) := by
  have reads := eliminateCanonicalExposure_exact host written
  rw [accepted] at reads
  have observed : observeUnital host (presented written) = some read.inferredMember := reads.symm
  have fixed := observeUnital_fixed host (presented written)
  rw [observed] at fixed
  obtain ⟨normal,output,path,terminal,sourceTerminal,isFree,rechecks⟩ :=
    RankedOriginCompletion.compile_reaches_cutFree (signedReplay host) accepted
  exact ⟨normal,output,path,terminal,sourceTerminal,isFree,fun receiver =>
    (rechecks receiver).trans ((congrArg some (Option.some.inj fixed)).trans observed.symm)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CodeExposurePrincipalOrigin

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CodeExposurePrincipalOrigin.CheckedMixedExample

open PresheafNat (terminal fibrantNat)
open RankedOriginCompletion (NativeJoin emitted WrittenConversion)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

private abbrev site := Telescope.empty terminal
private abbrev ds := VariableDeclarations.default site
private abbrev lineSite := site.dimension
private abbrev lineDecls := ds.dimensionExtension

private def carrier (base : Presheaf.{0}) : Small base :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def typeReading (base : Presheaf.{0}) : Lexical.TypeReading base :=
  ⟨⟨carrier base, .given (carrier base)⟩,none⟩

private def leafReading {base : Presheaf.{0}} {count : Nat} (scope : Telescope base count) : SurfaceReading scope :=
  .ofDecorated (.given (typeReading base).expected.form ⟨⟨fun site => ⟨site,(7 : Nat)⟩,fun _ _ => rfl⟩,fun _ => rfl⟩)

private noncomputable def literalRegistry : Conversions where
  query {context} {before after} _ _ := by
    classical
    exact if same : before = after then some (same ▸ FibrantIso.identity before) else none

private noncomputable def fixture : Host :=
  { NamedReflection.separatingHost with lexical :=
    { NamedReflection.separatingHost.lexical with
      conversions := literalRegistry
      typeName := fun {c} {_} _ _ => some (typeReading c).expected
      termName := fun scope _ => some (leafReading scope) } }

private abbrev lineForm := typeReading (Russell.UATransport.intervalProduct terminal)
private abbrev plain : CutSource lineSite lineDecls := .name 7
private abbrev codeText : Expr .code 0 lineSite.dimensionCount := .quote (.name 0)
private abbrev built : CutSource lineSite lineDecls := .ascribeBuiltCode codeText plain
private abbrev exposed : CutSource lineSite lineDecls := .ascribeBuilt (.decode codeText) plain
private abbrev annotated : CutSource lineSite lineDecls := .ascribeBuilt (.name 0) plain
private abbrev chosenCode := LexicalRussell.Reading.fromFormation lineForm

private theorem formed : Forms fixture lineSite lineDecls codeText chosenCode :=
  .quote (.typeName rfl)

private theorem plainAt : Derives fixture plain (leafReading lineSite) := .name rfl

private theorem selectsIdentity {base : Presheaf.{0}} {a : Small base}
    (first next : FormationCompiler.Derivation base a) :
    literalRegistry.query first next = some (FibrantIso.identity a) := by
  classical
  change (if same : a = a then some (same ▸ FibrantIso.identity a) else none) = _
  rw [dite_eq_left rfl]

private theorem selectsAlong {base : Presheaf.{0}} {a b : Small base}
    (first : FormationCompiler.Derivation base a) (next : FormationCompiler.Derivation base b) (same : a = b) :
    literalRegistry.query first next = some (cast (congrArg (FibrantIso a) same) (FibrantIso.identity a)) := by
  subst b
  exact selectsIdentity first next

private theorem selectsDecode :
    literalRegistry.query (leafReading lineSite).formation chosenCode.asType.form =
      some (decodedTarget chosenCode (FibrantIso.identity lineForm.expected.type)) :=
  selectsAlong _ _ chosenCode.decodes.symm

private theorem exposureStep : CodeAscriptionExposureRoot fixture built exposed :=
  .expose formed plainAt (selectsIdentity _ _) selectsDecode

private noncomputable def normalLeaf := unitalReading (leafReading lineSite)
private noncomputable def offered : SurfaceAt lineSite lineForm.expected.form :=
  ⟨_,.convert lineForm.expected.form (FibrantIso.identity _) normalLeaf.term,rfl⟩

private theorem offeredAt : normalLeaf.coerce fixture.lexical.conversions lineForm.expected.form = some offered :=
  (normalLeaf.coerce_exact _ _ offered).mpr ⟨_,selectsIdentity _ _,rfl⟩

private theorem checkedAnnotated :
    ∃ read, eliminateUnital fixture annotated = some read := by
  refine ⟨unitalReading (.ofDecorated offered.term),?_⟩
  have annotationAt : Forms fixture lineSite lineDecls (.name 0 : Expr .formation 0 lineSite.dimensionCount) lineForm :=
    .typeName rfl
  change eliminateWith fixture unitalReading (.ascribeBuilt (.name 0) plain) = _
  simp only [eliminateWith]
  change ((do
    let form ← infer fixture lineSite lineDecls (.name 0 : Expr .formation 0 lineSite.dimensionCount)
    let read ← eliminateUnital fixture plain
    let actual ← read.coerce fixture.lexical.conversions form.expected.form
    return SurfaceReading.ofDecorated actual.term) : Option _).map unitalReading = _
  rw [annotationAt.accepts]
  have plainResult : eliminateUnital fixture plain = some normalLeaf := rfl
  rw [plainResult]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [offeredAt]
  rfl

private def redex (body : CutSource lineSite lineDecls) : CutSource site ds :=
  .pathApply (.pathAbstract body) .bottom

private def substituted (body : CutSource lineSite lineDecls) : CutSource site ds :=
  .cut (Lexical.SubstitutionContext.singleDimension ds .bottom) body

private theorem directBeta : PrincipalStep fixture (scriptClass (redex built)) (scriptClass (substituted built)) := by
  obtain ⟨computation⟩ := exposureStep.exact
  obtain ⟨read,presentedChecked⟩ := checkedAnnotated
  exact computedPath (body := built) computation.sourceAt presentedChecked True.intro .bottom

private theorem annotationStep : QuotientScriptStep (checkedCodeExposureRules fixture)
    (scriptClass (redex exposed)) (scriptClass (redex annotated)) :=
  ⟨redex exposed,redex annotated,
    .pathApply .bottom (.pathAbstract (.root (.inl (.inr (.ascribeBuilt plain (.decodeQuote (.name 0))))))),rfl,rfl⟩

private theorem exposedStep : QuotientScriptStep (checkedCodeExposureRules fixture)
    (scriptClass (redex built)) (scriptClass (redex exposed)) :=
  ⟨redex built,redex exposed,.pathApply .bottom (.pathAbstract (.root (.inr exposureStep))),rfl,rfl⟩

private abbrev unit := identityCutContext ds
private abbrev nested := CutSource.cut unit (.cut unit (redex built))
private abbrev fused := CutSource.cut (unit.thenDo site ds unit.geometry) (redex built)

private theorem fusedStep : QuotientScriptStep (checkedCodeExposureRules fixture)
    (scriptClass nested) (scriptClass fused) :=
  ⟨nested,fused,.root (.inl (.inl (.fuse (first := unit) site ds unit.geometry (redex built)))),rfl,rfl⟩

private theorem unitStep : QuotientScriptStep (checkedCodeExposureRules fixture)
    (scriptClass fused) (scriptClass (redex built)) := by
  have recoded : ScriptEquivalent (.cut unit (redex built)) fused :=
    .cut unit _ _ (Map.equal_of_apply_eq fun _ => rfl) (.refl _)
  exact ⟨.cut unit (redex built),redex built,.root (.inl (.inl (.identity _))),
    Quotient.sound (s := scriptSetoid site ds) recoded,rfl⟩

private theorem finalBeta : PrincipalStep fixture (scriptClass (redex annotated)) (scriptClass (substituted annotated)) := by
  let raw := leafReading lineSite
  let selected : SurfaceAt lineSite lineForm.expected.form :=
    ⟨_,.convert lineForm.expected.form (FibrantIso.identity _) raw.term,rfl⟩
  have old : Derives fixture annotated (.ofDecorated selected.term) :=
    .ascribeBuilt (.typeName rfl) plainAt
      ((raw.coerce_exact _ _ selected).mpr ⟨_,selectsIdentity _ _,rfl⟩)
  obtain ⟨read,accepted⟩ := checkedAnnotated
  exact computedPath (body := annotated) old accepted True.intro .bottom

/-- One checked host and one signed conversion use fusion, unit erasure,
code exposure, annotation contraction and computed Path beta. -/
theorem checked_mixed_conversion :
    WrittenConversion (system fixture) (scriptClass nested) (scriptClass (substituted annotated)) ∧
    ∃ before after,
    eliminateCanonicalExposure fixture (scriptClass nested) = some before ∧
    eliminateCanonicalExposure fixture (scriptClass (substituted annotated)) = some after ∧
    NativeJoin (emitted before) (emitted after) := by
  have forward : WrittenConversion (system fixture) (scriptClass nested) (scriptClass (substituted annotated)) :=
    .more (.inl (.inl fusedStep)) <|
    .more (.inl (.inl unitStep)) <|
    .more (.inl (.inl exposedStep)) <|
    .more (.inl (.inl annotationStep)) <|
    .single (.inl (.inr finalBeta))
  have reverse {source target : ScriptClass site ds} (path : WrittenConversion (system fixture) source target) :
      WrittenConversion (system fixture) target source := by
    induction path with
    | refl => exact .refl _
    | more edge _ tail => exact tail.trans (.single (edge.elim Or.inr Or.inl))
  obtain ⟨_,after,_,checked,_⟩ := finalBeta.2
  obtain ⟨before,original,joins⟩ := replay_conversion (reverse forward) checked
  exact ⟨forward,before,after,original,checked,joins.symm⟩

theorem checked_path_conversion_needs_principal : ¬ ScriptClassConversion (checkedCodeExposureRules fixture)
    (scriptClass (redex built)) (scriptClass (substituted built)) :=
  computedPath_not_administrative (body := built) True.intro .bottom

theorem checked_path_from_accepted_redex {read : SurfaceReading site}
    (accepted : eliminateCanonicalExposure fixture (scriptClass (redex built)) = some read) :
    PrincipalStep fixture (scriptClass (redex built)) (scriptClass (substituted built)) := by
  obtain ⟨computation⟩ := exposureStep.exact
  exact computedPath_of_accepted (body := built) computation.sourceAt True.intro .bottom accepted

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CodeExposurePrincipalOrigin.CheckedMixedExample
