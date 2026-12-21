import CubicalLexicalConversionRequirements
import CubicalLexicalSourceFormationBridge

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open FormationCompiler (Derivation)
open DependentPaths (Ambient)

/-- Preserve the answers visible to the rules. Path selection is
tested after the priority between a direct head and a rebuilt head
has been resolved. -/
structure PreservesInputs (source target : LexicalHost) : Prop where
  conversions : source.conversions.Extends target.conversions
  typeName : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {name : Nat} {answer : ExpectedType context}, source.typeName scope name = some answer →
      target.typeName scope name = some answer
  termName : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {name : Nat} {answer : SurfaceReading scope}, source.termName scope name = some answer →
      target.termName scope name = some answer
  pathChoice : ∀ {context : Presheaf.{0}} {goal : TypeReading context}
    {answer : Introduction ExpectedType.StandardPathHead goal.expected}, choosePath source goal = some answer →
      choosePath target goal = some answer
  pathBoundary : ∀ {context : Presheaf.{0}} {family : Ambient context}
    {answer : DependentPaths.BoundaryCheck family}, source.pathBoundary family = some answer →
      target.pathBoundary family = some answer
  glueBoundary : ∀ {context : Presheaf.{0}} {input : DisplayedGlueInput.{0} context}
    {answer : DependentGlue.BoundaryCheck input}, source.glueBoundary input = some answer →
      target.glueBoundary input = some answer
  kanBoundary : ∀ {context : Presheaf.{0}} {arity : Nat} {faces : Fin arity → DependentKan.Exterior context}
    {family : Ambient context} {answer : DependentKan.BoundaryCheck faces family},
    source.kanBoundary faces family = some answer → target.kanBoundary faces family = some answer

/-- Even when raw head answers are preserved, adding a previously
absent direct answer shadows a successful rebuilt choice. -/
theorem choosePath_preserved_iff {source target : LexicalHost} {context : Presheaf.{0}}
    (goal : TypeReading context)
    (lookup : ∀ (atType : ExpectedType context) {head : ExpectedType.StandardPathHead atType},
      source.pathHead atType = some head → target.pathHead atType = some head) :
    (∀ {answer}, choosePath source goal = some answer → choosePath target goal = some answer) ↔
      (goal.canonicalPath = none → source.pathHead goal.expected = none →
        (source.pathHead ⟨goal.expected.rebuilt.type, goal.expected.rebuilt.form⟩).isSome →
        target.pathHead goal.expected = none) := by
  let rebuilt : ExpectedType context := ⟨goal.expected.rebuilt.type, goal.expected.rebuilt.form⟩
  constructor
  · intro preserves noMetadata oldAbsent oldAvailable
    obtain ⟨oldHead, oldFound⟩ := Option.isSome_iff_exists.mp oldAvailable
    cases newQuery : target.pathHead goal.expected with
    | none => rfl
    | some newHead =>
      have oldChoice : choosePath source goal = some ⟨rebuilt, .rebuilt, oldHead⟩ := by
        simp [choosePath, noMetadata, oldAbsent, oldFound, rebuilt]
      have newChoice : choosePath target goal = some ⟨goal.expected, .direct, newHead⟩ := by
        rw [choosePath, noMetadata, newQuery]
      have same := (preserves oldChoice).symm.trans newChoice
      have site := congrArg
        (Option.map fun choice : Introduction ExpectedType.StandardPathHead goal.expected =>
          match choice.source, choice.site with
          | _, .direct => true
          | _, .rebuilt => false) same
      change some false = some true at site
      contradiction
  · intro noShadow answer accepted
    cases metadata : goal.canonicalPath with
    | some head =>
      simpa only [choosePath, metadata] using accepted
    | none =>
      cases old : source.pathHead goal.expected with
      | some head =>
        rw [choosePath, metadata, lookup _ old]
        simpa only [choosePath, metadata, old] using accepted
      | none =>
        cases oldRebuilt : source.pathHead rebuilt with
        | none =>
          have rejected : choosePath source goal = none := by
            simp [choosePath, metadata, old, oldRebuilt, rebuilt]
          rw [rejected] at accepted
          contradiction
        | some head =>
          have available : (source.pathHead rebuilt).isSome := by rw [oldRebuilt]; rfl
          have newAbsent := noShadow metadata old available
          have nextRebuilt := lookup _ oldRebuilt
          simpa [choosePath, metadata, old, oldRebuilt, rebuilt, newAbsent, nextRebuilt] using accepted

section PathHeadFallback

variable (base : LexicalHost)
variable (extra : ∀ {context : Presheaf.{0}} (type : ExpectedType context),
  Option (ExpectedType.StandardPathHead type))

/-- Offer a new direct answer only when neither of the old head
queries would already give a successful Path selection. -/
def withPathHeadFallback : LexicalHost :=
  { base with pathHead := fun type =>
      match base.pathHead type with
      | some head => some head
      | none =>
        match base.pathHead ⟨type.rebuilt.type, type.rebuilt.form⟩ with
        | some _ => none
        | none => extra type }

theorem withPathHeadFallback_exact {context : Presheaf.{0}} (type : ExpectedType context)
    (noDirect : base.pathHead type = none)
    (noRebuilt : base.pathHead ⟨type.rebuilt.type, type.rebuilt.form⟩ = none) :
    (withPathHeadFallback base extra).pathHead type = extra type := by
  simp [withPathHeadFallback, noDirect, noRebuilt]

theorem withPathHeadFallback_preserves_inputs : PreservesInputs base (withPathHeadFallback base extra) := by
  refine ⟨fun _ {_} found => found, id, id, ?_, id, id, id⟩
  intro context goal
  apply (choosePath_preserved_iff goal ?_).mpr
  · intro _ noDirect available
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp available
    simp [withPathHeadFallback, noDirect, found]
  · intro type head found
    simp [withPathHeadFallback, found]

end PathHeadFallback

/-- All four lexical relations transfer at the same scope with their
original result, including every native term and its rule tree. -/
structure PreservesJudgments (source target : LexicalHost) : Prop where
  formation : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : LexicalType count scope.dimensionCount}
    {reading : TypeReading context}, Forms source scope decls written reading → Forms target scope decls written reading
  synthesis : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : LexicalTerm count scope.dimensionCount}
    {reading : SurfaceReading scope}, Synthesizes source scope decls written reading →
      Synthesizes target scope decls written reading
  checking : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : LexicalTerm count scope.dimensionCount}
    {goal : TypeReading context} {reading : SurfaceAt scope goal.expected.form},
    Checks source scope decls written goal reading → Checks target scope decls written goal reading
  walls : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {family : Ambient context} {form : Derivation _ family}
    {written : LexicalWalls count scope.dimensionCount} {reading : WallReadings scope form},
    ChecksWalls source scope decls form written reading → ChecksWalls target scope decls form written reading

theorem PreservesInputs.judgments {source target : LexicalHost}
    (inputs : PreservesInputs source target) : PreservesJudgments source target := by
  let formation := fun {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    decls written reading (_ : Forms source scope decls written reading) => Forms target scope decls written reading
  let synthesis := fun {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    decls written reading (_ : Synthesizes source scope decls written reading) => Synthesizes target scope decls written reading
  let checking := fun {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    decls written goal reading (_ : Checks source scope decls written goal reading) => Checks target scope decls written goal reading
  let walls := fun {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    decls {family : Ambient context} (form : Derivation _ family)
    written reading (_ : ChecksWalls source scope decls form written reading) => ChecksWalls target scope decls form written reading
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first
    | apply Forms.rec (motive_1 := formation) (motive_2 := synthesis) (motive_3 := checking) (motive_4 := walls)
    | apply Synthesizes.rec (motive_1 := formation) (motive_2 := synthesis) (motive_3 := checking) (motive_4 := walls)
    | apply Checks.rec (motive_1 := formation) (motive_2 := synthesis) (motive_3 := checking) (motive_4 := walls)
    | apply ChecksWalls.rec (motive_1 := formation) (motive_2 := synthesis) (motive_3 := checking) (motive_4 := walls)
  all_goals
    intros
    dsimp only [formation, synthesis, checking, walls] at *
    first
    | exact Forms.name (inputs.typeName (by assumption))
    | (apply Forms.pi <;> assumption)
    | (apply Forms.sigma <;> assumption)
    | (apply Forms.path <;> assumption)
    | exact Synthesizes.name (inputs.termName (by assumption))
    | (apply Synthesizes.variable)
    | (apply Synthesizes.apply <;> assumption)
    | (apply Synthesizes.first <;> assumption)
    | (apply Synthesizes.second <;> assumption)
    | (apply Synthesizes.pathApply <;> assumption)
    | (apply Synthesizes.unglue <;> assumption)
    | (apply Synthesizes.annotate <;> assumption)
    | apply Synthesizes.compose <;> first | assumption | exact inputs.kanBoundary (by assumption)
    | (apply Checks.lambda <;> assumption)
    | (apply Checks.pair <;> assumption)
    | apply Checks.pathAbstract <;> first
      | assumption
      | exact inputs.pathChoice (by assumption)
      | exact inputs.pathBoundary (by assumption)
    | apply Checks.glue <;> first | assumption | exact inputs.glueBoundary (by assumption)
    | (apply ChecksWalls.empty)
    | (apply ChecksWalls.extend <;> assumption)
    | apply Checks.convert
      · assumption
      · exact inputs.conversions ⟨_, _, _, _, _⟩ (by assumption)

theorem registry_extension_preserves_judgments (source : LexicalHost) (registry : Conversions)
    (preserves : source.conversions.Extends registry) :
    PreservesJudgments source { source with conversions := registry } :=
  (show PreservesInputs source { source with conversions := registry } from
    ⟨preserves, id, id, id, id, id, id⟩).judgments

namespace PreservesJudgments

variable {source target : LexicalHost}
variable (keeps : PreservesJudgments source target)
variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope}

include keeps

theorem inferType {written : LexicalType count scope.dimensionCount} {reading : TypeReading context}
    (accepted : inferTypeWithDeclarations source scope decls written = some reading) :
    inferTypeWithDeclarations target scope decls written = some reading :=
  (inferType_iff target _ _ _ _).mpr (keeps.formation ((inferType_iff source _ _ _ _).mp accepted))

theorem synthesize {written : LexicalTerm count scope.dimensionCount} {reading : SurfaceReading scope}
    (accepted : synthesizeWithDeclarations source scope decls written = some reading) :
    synthesizeWithDeclarations target scope decls written = some reading :=
  (synthesize_iff target _ _ _ _).mpr (keeps.synthesis ((synthesize_iff source _ _ _ _).mp accepted))

theorem check {written : LexicalTerm count scope.dimensionCount} {goal : TypeReading context}
    {reading : SurfaceAt scope goal.expected.form}
    (accepted : checkWithDeclarations source scope decls written goal = some reading) :
    checkWithDeclarations target scope decls written goal = some reading :=
  (check_iff target _ _ _ _ _).mpr (keeps.checking ((check_iff source _ _ _ _ _).mp accepted))

theorem checkWalls {family : Ambient context} {form : Derivation _ family}
    {written : LexicalWalls count scope.dimensionCount} {reading : WallReadings scope form}
    (accepted : checkWallsWithDeclarations source scope decls form written = some reading) :
    checkWallsWithDeclarations target scope decls form written = some reading :=
  (checkWalls_iff target _ _ _ _ _).mpr (keeps.walls ((checkWalls_iff source _ _ _ _ _).mp accepted))

end PreservesJudgments

/-- A previous mixed recheck has the same chosen comparison and
native result after adding successful host answers. -/
def RecheckedSynthesis.extendHost {source target : LexicalHost} {ctx : SubstitutionContext}
    {written : ctx.SourceTerm} {original : SurfaceReading ctx.source}
    (moved : RecheckedSynthesis source ctx written original) (keeps : PreservesJudgments source target) :
    RecheckedSynthesis target ctx written original :=
  ⟨moved.reading, keeps.synthesis moved.synthesizes, moved.comparison, moved.agrees⟩

section CheckedConversion

variable {I : Type u} (observations : I → ConversionObservation)
variable {base source : LexicalHost} {ctx : SubstitutionContext}
variable {written : ctx.SourceTerm} {original : SurfaceReading ctx.source}

/-- A single extension retains every already accepted judgment and
checks the transported results for all covered observations. The
observations can be generated from successful syntheses of the base
host, before the additional conversion certificates are installed. -/
theorem check_after_augmentation
    (compatible : ConversionObservation.Compatible observations)
    (oldAnswers : ConversionObservation.OldAnswersAgree observations base.conversions)
    (moved : RecheckedSynthesis base ctx written original)
    {first : TypeReading ctx.old} {goal : TypeReading ctx.new}
    (comparison : FormationCompiler.Comparison goal.expected.type first.expected.type ctx.geometry.map)
    (iso : FibrantIso original.type first.expected.type)
    (i : I) (covered : observations i = transportedObservation moved first.expected goal.expected comparison iso)
    (initial : Synthesizes source ctx.source ctx.sourceDecls written original)
    (oldQuery : source.conversions.query original.formation first.expected.form = some iso) :
    let registry := ConversionObservation.augment observations base.conversions compatible
    let target := { base with conversions := registry }
    PreservesJudgments base target ∧
      ∃ (sourceResult : SurfaceAt ctx.source first.expected.form)
        (targetResult : SurfaceAt ctx.target goal.expected.form),
        checkWithDeclarations source ctx.source ctx.sourceDecls written first = some sourceResult ∧
        checkWithDeclarations target ctx.target ctx.targetDecls (written.subst ctx.written) goal = some targetResult ∧
        Section.Compares comparison sourceResult.member targetResult.member := by
  let registry := ConversionObservation.augment observations base.conversions compatible
  let target := { base with conversions := registry }
  have keeps : PreservesJudgments base target := registry_extension_preserves_judgments base registry
    (ConversionObservation.augment_extends observations base.conversions compatible)
  let replayed := moved.extendHost keeps
  have solved := ConversionObservation.augment_satisfies observations base.conversions compatible oldAnswers
  obtain ⟨actualIso, newQuery, computes⟩ :=
    replayed_conversion_observation solved replayed first.expected goal.expected comparison iso i covered
  let sourceResult : SurfaceAt ctx.source first.expected.form :=
    ⟨convert iso original.member, .convert first.expected.form iso original.term, rfl⟩
  let targetResult : SurfaceAt ctx.target goal.expected.form :=
    ⟨convert actualIso replayed.reading.member, .convert goal.expected.form actualIso replayed.reading.term, rfl⟩
  refine ⟨keeps, sourceResult, targetResult, ?_, ?_, ?_⟩
  · exact (check_iff source _ _ _ _ _).mpr (Checks.convert initial oldQuery)
  · exact (check_iff target _ _ _ _ _).mpr (Checks.convert replayed.synthesizes newQuery)
  · change Section.Compares comparison (convert iso original.member) (convert actualIso replayed.reading.member)
    rw [computes]
    exact reindexCheckingIso_compares ctx.geometry replayed.comparison comparison iso replayed.agrees

end CheckedConversion

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.CodeNames

/-- Installing checked Russell code names is conservative for the
entire existing lexical checker precisely when every collision with
an accepted old name has the identical decoded formation. -/
theorem install_conservative_iff (catalogue : CodeNames) (host : Host) (policy : DeclarationPolicy) :
    Lexical.PreservesJudgments host.lexical (catalogue.install host policy) ↔
      ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {label : Nat} {code : Code count scope.dimensionCount} {answer : ExpectedType context},
        catalogue scope label = some code → host.lexical.typeName scope label = some answer →
        ∃ reading, FormsCode host scope (policy scope) code reading ∧ reading.asType = answer := by
  constructor
  · intro preserves context count scope label code answer introduced old
    let decls := policy scope
    have formation : Lexical.Forms host.lexical scope decls (.name label) ⟨answer, none⟩ := .name old
    obtain ⟨reading, formed, equalReading⟩ :=
      (forms_iff catalogue host policy decls introduced ⟨answer, none⟩).mp (preserves.formation formation)
    exact ⟨reading, formed, congrArg Lexical.TypeReading.expected equalReading⟩
  · intro coherent
    apply Lexical.PreservesInputs.judgments
    refine ⟨fun _ {_} found => found, ?_, id, id, id, id, id⟩
    intro context count scope label answer old
    cases introduced : catalogue scope label with
    | none =>
      unfold install
      change (match catalogue scope label with
        | some code => (synthesize host scope (policy scope) code).map Reading.asType
        | none => host.lexical.typeName scope label) = some answer
      rw [introduced]
      exact old
    | some code =>
      obtain ⟨reading, formed, equalAnswer⟩ := coherent introduced old
      have installed := (forms_iff catalogue host policy (policy scope) introduced ⟨answer, none⟩).mpr
        ⟨reading, formed, by rw [equalAnswer]⟩
      cases installed with
      | name accepted => exact accepted

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.CodeNames
