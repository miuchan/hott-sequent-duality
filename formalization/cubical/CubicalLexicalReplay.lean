import CubicalLexicalReplayRules
import CubicalSurfaceOrdinaryEliminationBaseChange

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open DependentPaths (endpointSite endpointComparison declaredPathComparison)

private def asSum {context : Presheaf.{0}} {scope : Telescope context count} (head : SurfaceReading.SumHead scope) :
    SurfaceAt scope (.sigma head.head head.tail) :=
  ⟨head.member, head.term, head.formation⟩

private def FormationBelow {sourceHost targetHost : LexicalHost}
    (rules : CubicalReplayRules sourceHost targetHost) (weight : Nat) : Prop :=
  ∀ (ctx : SubstitutionContext), rules.admissible ctx →
    ∀ {written : LexicalType ctx.n ctx.source.dimensionCount} {original : TypeReading ctx.old},
      Forms sourceHost ctx.source ctx.sourceDecls written original →
      written.weight < weight →
      ∃ moved : RecheckedFormation targetHost ctx.target ctx.targetDecls
          (written.subst ctx.written) original.expected.type ctx.geometry.map,
        rules.aligned ctx original.expected moved.reading.expected moved.comparison ∧
        original.canonicalPath.isSome = moved.reading.canonicalPath.isSome

private def SynthesisBelow {sourceHost targetHost : LexicalHost}
    (rules : CubicalReplayRules sourceHost targetHost) (weight : Nat) : Prop :=
  ∀ (ctx : SubstitutionContext), rules.admissible ctx →
    ∀ {written : ctx.SourceTerm} {original : SurfaceReading ctx.source},
      Synthesizes sourceHost ctx.source ctx.sourceDecls written original →
      written.weight < weight →
      Nonempty (RecheckedSynthesis targetHost ctx written original)

private def CheckingBelow {sourceHost targetHost : LexicalHost}
    (rules : CubicalReplayRules sourceHost targetHost) (weight : Nat) : Prop :=
  ∀ (ctx : SubstitutionContext), rules.admissible ctx →
    ∀ {written : ctx.SourceTerm} {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
      {original : SurfaceAt ctx.source goal.expected.form},
      Checks sourceHost ctx.source ctx.sourceDecls written goal original →
      written.weight < weight →
      (comparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map) →
      rules.aligned ctx goal.expected nextGoal.expected comparison →
      goal.canonicalPath.isSome = nextGoal.canonicalPath.isSome →
      ∃ next : SurfaceAt ctx.target nextGoal.expected.form,
        Checks targetHost ctx.target ctx.targetDecls (written.subst ctx.written) nextGoal next ∧
        Section.Compares comparison original.member next.member

private theorem replayBelow {sourceHost targetHost : LexicalHost}
    (rules : CubicalReplayRules sourceHost targetHost) (weight : Nat) :
    FormationBelow rules weight ∧ SynthesisBelow rules weight ∧ CheckingBelow rules weight := by
  induction weight with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro ctx allowed written original proof size
      exact (Nat.not_lt_zero _ size).elim
    · intro ctx allowed written original proof size
      exact (Nat.not_lt_zero _ size).elim
    · intro ctx allowed written goal nextGoal original proof size comparison aligned metadata
      exact (Nat.not_lt_zero _ size).elim
  | succ weight ih =>
    obtain ⟨formChild, synthChild, checkChild⟩ := ih
    have formHere : FormationBelow rules (weight + 1) := by
      intro ctx allowed written original proof size
      cases proof with
      | name assigned =>
        obtain ⟨next, compare, declared, aligned⟩ := rules.typeName ctx allowed assigned
        exact ⟨⟨⟨next, none⟩, .name declared, compare⟩, aligned, rfl⟩
      | pi domain codomain =>
        rename_i head tail headCode tailCode
        have domainSize := Nat.lt_of_le_of_lt (Nat.le_add_right headCode.weight tailCode.weight) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨first, firstAligns, _⟩ := formChild ctx allowed domain domainSize
        let localCtx := ctx.termBinder head.expected.form first.reading.expected.form first.comparison
        have tailSize := Nat.lt_of_le_of_lt (Nat.le_add_left tailCode.weight headCode.weight) (Nat.lt_of_succ_lt_succ size)
        have localAllowed := rules.extend ctx allowed head.expected.form first.reading.expected.form first.comparison firstAligns
        obtain ⟨last, lastAligns, _⟩ := formChild localCtx localAllowed codomain tailSize
        exact ⟨⟨_, .pi first.formed last.formed, first.comparison.pi last.comparison⟩,
          rules.binderFormation ctx allowed .pi first.comparison last.comparison firstAligns lastAligns, rfl⟩
      | sigma domain codomain =>
        rename_i head tail headCode tailCode
        have domainSize := Nat.lt_of_le_of_lt (Nat.le_add_right headCode.weight tailCode.weight) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨first, firstAligns, _⟩ := formChild ctx allowed domain domainSize
        let localCtx := ctx.termBinder head.expected.form first.reading.expected.form first.comparison
        have tailSize := Nat.lt_of_le_of_lt (Nat.le_add_left tailCode.weight headCode.weight) (Nat.lt_of_succ_lt_succ size)
        have localAllowed := rules.extend ctx allowed head.expected.form first.reading.expected.form first.comparison firstAligns
        obtain ⟨last, lastAligns, _⟩ := formChild localCtx localAllowed codomain tailSize
        exact ⟨⟨_, .sigma first.formed last.formed, first.comparison.sigma last.comparison⟩,
          rules.binderFormation ctx allowed .sigma first.comparison last.comparison firstAligns lastAligns, rfl⟩
      | path family lower upper =>
        rename_i ambient familyCode lowerCode upperCode oldLow oldHigh
        have familySize := Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_add_right familyCode.weight lowerCode.weight)
            (Nat.le_add_right (familyCode.weight + lowerCode.weight) upperCode.weight))
          (Nat.lt_of_succ_lt_succ size)
        obtain ⟨moved, aligned, _⟩ := formChild ctx.dimensionBinder (rules.dimension ctx allowed) family familySize
        let movedForm := moved.reading.expected.form
        let lowerGoal : TypeReading ctx.new := ⟨⟨_, .pull movedForm (endpointSite ctx.new false)⟩, none⟩
        let upperGoal : TypeReading ctx.new := ⟨⟨_, .pull movedForm (endpointSite ctx.new true)⟩, none⟩
        have lowerSize := Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_add_left lowerCode.weight familyCode.weight)
            (Nat.le_add_right (familyCode.weight + lowerCode.weight) upperCode.weight)) (Nat.lt_of_succ_lt_succ size)
        have upperSize := Nat.lt_of_le_of_lt
          (Nat.le_add_left upperCode.weight (familyCode.weight + lowerCode.weight)) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨newLow, lowAt, lowAgrees⟩ := checkChild ctx allowed (nextGoal := lowerGoal) lower lowerSize
          (endpointComparison ctx.geometry.map moved.comparison false)
          (rules.endpoint ctx allowed ambient.expected.form movedForm moved.comparison false aligned) rfl
        obtain ⟨newHigh, highAt, highAgrees⟩ := checkChild ctx allowed (nextGoal := upperGoal) upper upperSize
          (endpointComparison ctx.geometry.map moved.comparison true)
          (rules.endpoint ctx allowed ambient.expected.form movedForm moved.comparison true aligned) rfl
        let ends := checkedEndpoints ambient.expected.form oldLow oldHigh
        let nextEnds := checkedEndpoints movedForm newLow newHigh
        have compareEnds : ∀ side, Section.Compares (endpointComparison ctx.geometry.map moved.comparison side)
            (ends side) (nextEnds side)
          | false => lowAgrees
          | true => highAgrees
        exact ⟨⟨_, .path moved.formed lowAt highAt,
          declaredPathComparison ctx.geometry.map moved.comparison ends nextEnds compareEnds⟩,
          rules.pathFormation ctx allowed ambient.expected.form movedForm moved.comparison ends nextEnds compareEnds aligned, rfl⟩
    have synthHere : SynthesisBelow rules (weight + 1) := by
      intro ctx allowed written original proof size
      cases proof with
      | name assigned => exact rules.name ctx allowed assigned
      | «variable» _ index => exact rules.variable ctx allowed index
      | apply principal selected operand =>
        have principalSize := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨moved⟩ := synthChild ctx allowed principal principalSize
        obtain ⟨heads⟩ := rules.product ctx allowed principal selected moved
        have operandSize := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨argument, accepted, agrees⟩ := checkChild ctx allowed
          (nextGoal := ⟨⟨heads.next.domain, heads.next.head⟩, none⟩)
          operand operandSize heads.domainComparison heads.domainAligned rfl
        let selectedFibre := selectedBody heads.domainComparison heads.tailComparison _ argument.member agrees
        exact ⟨⟨_, .apply moved.synthesizes heads.selected accepted, selectedFibre,
          pi_substitute_apply heads.domainComparison heads.tailComparison _ _ _ _ heads.agrees agrees⟩⟩
      | first principal projected =>
        obtain ⟨head, selected, rfl⟩ := SurfaceReading.first_exact _ _ |>.mp projected
        have smaller := Nat.lt_of_succ_lt_succ size
        obtain ⟨moved⟩ := synthChild ctx allowed principal smaller
        obtain ⟨heads⟩ := rules.sum ctx allowed principal selected moved
        exact ⟨⟨_, .first moved.synthesizes ((SurfaceReading.first_exact _ _).mpr ⟨heads.next, heads.selected, rfl⟩),
          heads.domainComparison,
          SurfaceAt.firstChecked_compares heads.domainComparison heads.tailComparison
            (asSum head) (asSum heads.next) heads.agrees⟩⟩
      | second principal projected =>
        obtain ⟨head, selected, rfl⟩ := SurfaceReading.second_exact _ _ |>.mp projected
        have smaller := Nat.lt_of_succ_lt_succ size
        obtain ⟨moved⟩ := synthChild ctx allowed principal smaller
        obtain ⟨heads⟩ := rules.sum ctx allowed principal selected moved
        let selectedFibre := SurfaceAt.secondComparison heads.domainComparison heads.tailComparison
          (asSum head) (asSum heads.next) heads.agrees
        exact ⟨⟨_, .second moved.synthesizes ((SurfaceReading.second_exact _ _).mpr ⟨heads.next, heads.selected, rfl⟩),
          selectedFibre, SurfaceAt.secondChecked_compares heads.domainComparison heads.tailComparison
            (asSum head) (asSum heads.next) heads.agrees⟩⟩
      | annotate formed checked =>
        have typeSize := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨localType, typeAligned, metadata⟩ := formChild ctx allowed formed typeSize
        have smaller := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨localBody, accepted, agrees⟩ := checkChild ctx allowed checked smaller localType.comparison typeAligned metadata
        exact ⟨⟨_, .annotate localType.formed accepted, localType.comparison, agrees⟩⟩
      | pathApply principal projected =>
        rename_i operand position reading
        obtain ⟨moved⟩ := synthChild ctx allowed principal (Nat.lt_of_succ_lt_succ size)
        obtain ⟨first, next, same, picked, ⟨across⟩⟩ := rules.pathApplication ctx allowed principal moved position projected
        rw [← same]
        exact ⟨across.rebuild moved position picked⟩
      | unglue principal projected =>
        obtain ⟨moved⟩ := synthChild ctx allowed principal (Nat.lt_of_succ_lt_succ size)
        obtain ⟨across⟩ := rules.unglue ctx allowed principal moved projected
        exact across.rebuild moved
      | compose sourceFormed sourceCap sourceWalls available fits =>
        rename_i ambient family capCode walls firstCap firstWalls boundary
        have familySize := Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_add_right family.weight capCode.weight)
            (Nat.le_add_right (family.weight + capCode.weight) walls.weight)) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨moved, ambientAligned, _⟩ :=
          formChild ctx.dimensionBinder (rules.dimension ctx allowed) sourceFormed familySize
        let targetForm := moved.reading.expected.form
        let capGoal : TypeReading ctx.new := ⟨⟨_, .pull targetForm (endpointSite ctx.new false)⟩, none⟩
        have capSize := Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_add_left capCode.weight family.weight)
            (Nat.le_add_right (family.weight + capCode.weight) walls.weight)) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨nextCap, nextCapAt, capAgrees⟩ := checkChild ctx allowed (nextGoal := capGoal)
          sourceCap capSize (endpointComparison ctx.geometry.map moved.comparison false)
          (rules.endpoint ctx allowed ambient.expected.form targetForm moved.comparison false ambientAligned) rfl
        have wallsSize := Nat.lt_of_le_of_lt
          (Nat.le_add_left walls.weight (family.weight + capCode.weight)) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨movedWalls⟩ := recheckKanWalls rules.walls checkChild ctx allowed ambient.expected.form targetForm
          moved.comparison ambientAligned sourceWalls wallsSize
        obtain ⟨nextTest, nextOffers⟩ := rules.kanBoundary ctx allowed movedWalls ambientAligned available
        exact recheckKanFromWalls ctx sourceFormed moved.formed moved.comparison sourceCap nextCapAt
          sourceWalls movedWalls capAgrees fits available nextOffers
    refine ⟨formHere, synthHere, ?_⟩
    intro ctx allowed written goal nextGoal original proof size comparison aligned metadata
    cases proof with
    | lambda selected inside =>
      rename_i domain range head tail body oldBody site
      obtain ⟨binder⟩ := rules.binder ctx allowed .pi comparison aligned selected
      let scope := ctx.termBinder head binder.nextHead binder.domainComparison
      have admissible := rules.extend ctx allowed head binder.nextHead binder.domainComparison binder.domainAligned
      have smaller := Nat.lt_of_succ_lt_succ size
      obtain ⟨nextBody, checked, agrees⟩ := checkChild scope admissible
        (nextGoal := ⟨⟨binder.nextBody, binder.nextTail⟩, none⟩) inside smaller binder.tailComparison binder.tailAligned rfl
      let target := ExpectedType.lambdaResult binder.nextHead nextBody
      refine ⟨binder.nextSite.finish target, .lambda binder.selected checked, ?_⟩
      exact IntroductionComparison.finish_compares ctx binder.finishSquare
        (SurfaceAt.lambdaChecked_compares binder.domainComparison binder.tailComparison _ _ _ _ agrees)
    | pair selected first second =>
      obtain ⟨binder⟩ := rules.binder ctx allowed .sigma comparison aligned selected
      have firstSize := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨localFirst, firstAt, firstAgrees⟩ := checkChild ctx allowed
        (nextGoal := ⟨⟨binder.nextDomain, binder.nextHead⟩, none⟩)
        first firstSize binder.domainComparison binder.domainAligned rfl
      let selectedFibre := selectedBody binder.domainComparison binder.tailComparison _ localFirst.member firstAgrees
      have secondSize := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨localSecond, secondAt, secondAgrees⟩ := checkChild ctx allowed
        (nextGoal := ⟨⟨_, .pull binder.nextTail localFirst.member.member⟩, none⟩)
        second secondSize selectedFibre
        (rules.fibre ctx allowed _ _ _ _ binder.domainComparison binder.tailComparison _ localFirst.member firstAgrees
          binder.tailAligned) rfl
      let target := ExpectedType.pairResult binder.nextTail localFirst localSecond
      refine ⟨binder.nextSite.finish target, .pair binder.selected firstAt secondAt, ?_⟩
      exact IntroductionComparison.finish_compares ctx binder.finishSquare
        (sigma_substitute_pair binder.domainComparison binder.tailComparison _ _ _ _ firstAgrees secondAgrees)
    | convert synthesized query =>
      rename_i reading sourceIso
      obtain ⟨moved⟩ := synthHere ctx allowed synthesized size
      obtain ⟨iso, replayed, agrees⟩ := rules.conversion ctx allowed synthesized moved comparison aligned query
      let result : SurfaceAt ctx.target nextGoal.expected.form :=
        ⟨convert iso moved.reading.member, .convert nextGoal.expected.form iso moved.reading.term, rfl⟩
      refine ⟨result, .convert moved.synthesizes replayed, ?_⟩
      change Section.Compares comparison (convert sourceIso reading.member) (convert iso moved.reading.member)
      rw [agrees]
      exact reindexCheckingIso_compares ctx.geometry moved.comparison comparison sourceIso moved.agrees
    | pathAbstract picked bodyAt sourceOffers fits =>
      rename_i family form ends body inside boundary site
      obtain ⟨across, bodyAligned⟩ := rules.pathIntroduction ctx allowed comparison aligned metadata picked sourceOffers
      obtain ⟨next, checked, agrees⟩ := checkChild ctx.dimensionBinder (rules.dimension ctx allowed)
        (nextGoal := ⟨⟨across.nextFamily, across.nextForm⟩, none⟩)
        bodyAt (Nat.lt_of_succ_lt_succ size) across.ambient bodyAligned rfl
      exact across.rebuild checked agrees fits
    | glue picked baseAt partAt sourceOffers fits =>
      rename_i formed boundary base part whole onFace site
      obtain ⟨across⟩ := rules.glueIntroduction ctx allowed comparison aligned picked sourceOffers
      have baseSize := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_succ_lt_succ size)
      have partSize := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨newBase, checkedBase, baseAgrees⟩ := checkChild ctx allowed
        (nextGoal := ⟨⟨_, across.formation.baseForm⟩, none⟩)
        baseAt baseSize across.formation.baseComparison across.baseAligned rfl
      obtain ⟨newPart, checkedPart, partAgrees⟩ := checkChild (ctx.faceBinder formed.input.face) (rules.face ctx allowed _)
        (nextGoal := ⟨⟨_, across.formation.partForm⟩, none⟩)
        partAt partSize across.formation.partOnFace across.partAligned rfl
      exact across.rebuild checkedBase checkedPart baseAgrees partAgrees fits

/-- Recheck each formation after substitution, recursively checking
the actual Path endpoint terms when the formation has them. -/
theorem recheckCubicalFormation {sourceHost targetHost : LexicalHost} (rules : CubicalReplayRules sourceHost targetHost)
    (ctx : SubstitutionContext) (allowed : rules.admissible ctx)
    {written : LexicalType ctx.n ctx.source.dimensionCount} {original : TypeReading ctx.old}
    (proof : Forms sourceHost ctx.source ctx.sourceDecls written original) :
    ∃ moved : RecheckedFormation targetHost ctx.target ctx.targetDecls
        (written.subst ctx.written) original.expected.type ctx.geometry.map,
      rules.aligned ctx original.expected moved.reading.expected moved.comparison ∧
        original.canonicalPath.isSome = moved.reading.canonicalPath.isSome :=
  (replayBelow rules (written.weight + 1)).1 ctx allowed proof (Nat.lt_succ_self _)

/-- Re-synthesize a substituted lexical term. Every selected
head and dependent result is the one used by the target checker. -/
theorem recheckSynthesis {sourceHost targetHost : LexicalHost} (rules : CubicalReplayRules sourceHost targetHost)
    (ctx : SubstitutionContext) (allowed : rules.admissible ctx)
    {written : ctx.SourceTerm} {original : SurfaceReading ctx.source}
    (proof : Synthesizes sourceHost ctx.source ctx.sourceDecls written original) :
    Nonempty (RecheckedSynthesis targetHost ctx written original) :=
  (replayBelow rules (written.weight + 1)).2.1 ctx allowed proof (Nat.lt_succ_self _)

/-- Recheck a lexical term after mixed substitution at an
independently compared expected formation. -/
theorem recheckTerm {sourceHost targetHost : LexicalHost} (rules : CubicalReplayRules sourceHost targetHost)
    (ctx : SubstitutionContext) (allowed : rules.admissible ctx)
    {written : ctx.SourceTerm} {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
    {original : SurfaceAt ctx.source goal.expected.form}
    (proof : Checks sourceHost ctx.source ctx.sourceDecls written goal original)
    (comparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map)
    (aligned : rules.aligned ctx goal.expected nextGoal.expected comparison)
    (metadata : goal.canonicalPath.isSome = nextGoal.canonicalPath.isSome) :
    ∃ next : SurfaceAt ctx.target nextGoal.expected.form,
      checkWithDeclarations targetHost ctx.target ctx.targetDecls (written.subst ctx.written) nextGoal = some next ∧
      Section.Compares comparison original.member next.member := by
  obtain ⟨next, accepted, agrees⟩ :=
    (replayBelow rules (written.weight + 1)).2.2 ctx allowed proof (Nat.lt_succ_self _) comparison aligned metadata
  exact ⟨next, (check_iff targetHost ctx.target ctx.targetDecls _ nextGoal next).mpr accepted, agrees⟩

/-- Recheck the ordered whole-wall family at its actual restricted
telescopes. The body of each wall uses the same term theorem. -/
theorem recheckWallFamily {sourceHost targetHost : LexicalHost} (rules : CubicalReplayRules sourceHost targetHost)
    (ctx : SubstitutionContext) (allowed : rules.admissible ctx)
    {original : DependentPaths.Ambient ctx.old} {next : DependentPaths.Ambient ctx.new}
    (originalForm : Derivation _ original) (nextForm : Derivation _ next)
    (comparison : Comparison next original ctx.dimensionBinder.geometry.map)
    (aligned : rules.aligned ctx.dimensionBinder ⟨original, originalForm⟩ ⟨next, nextForm⟩ comparison)
    {walls : LexicalWalls ctx.n ctx.source.dimensionCount} {reading : WallReadings ctx.source originalForm}
    (checked : ChecksWalls sourceHost ctx.source ctx.sourceDecls originalForm walls reading) :
    Nonempty (RecheckedKanWalls targetHost ctx nextForm comparison walls reading) :=
  recheckKanWalls rules.walls (replayBelow rules (walls.weight + 1)).2.2 ctx allowed
    originalForm nextForm comparison aligned checked (Nat.lt_succ_self _)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
