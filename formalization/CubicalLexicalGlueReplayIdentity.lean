import CubicalLexicalGlueReplay
import CubicalLexicalOrdinaryReplayIdentity
import CubicalDisplayedGlueBaseChangeCoherence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.OrdinaryReplayIdentity

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}}

private def identityOn (type : Small context) : Comparison type type (Map.identityMap context) :=
  ⟨FamilyMap.identityFamily type.family.projection,
    FamilyMap.identityLift type.family.projection, FamilyMap.identity_preserves type.kan⟩

private theorem identityGlueInput (input : DisplayedGlueInput.{0} context) :
    Comparison.glueInput input (Map.identityMap context) (identityOn input.base) (identityOn input.part) = input := by
  cases input
  rfl

private theorem rawIdentity (input : DisplayedGlueInput.{0} context) :
    HEq (Comparison.glueRawComparison input (Map.identityMap context) (identityOn input.base) (identityOn input.part))
      (Data.GlueComparison.identity input.glueData) := by
  cases input
  rfl

private theorem extensionIdentity {input : DisplayedGlueInput.{0} context}
    {target : DisplayedGlueInput.{0} context} (sameInput : target = input)
    {raw : Data.GlueComparison target.glueData input.glueData (Map.identityMap context)}
    (sameRaw : HEq raw (Data.GlueComparison.identity input.glueData))
    (old : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
    (next : Data.FibreExtension (data := target.glueData) (cof := Cofibrations.original))
    (preserves : raw.PreservesFibreExtension next old) : HEq next old := by
  subst target
  have same := eq_of_heq sameRaw
  subst raw
  exact heq_of_eq ((Data.GlueComparison.identity input.glueData).extension_unique
    (FamilyMap.identityLift _) (FamilyMap.identityLift _) old preserves (Data.GlueComparison.identity_preservesExtension old))

private theorem formationExt {left right : DependentGlue.Formation context}
    (inputEq : left.input = right.input) (baseEq : HEq left.base right.base)
    (partEq : HEq left.part right.part) (keeps : HEq left.extension right.extension) : left = right := by
  cases left
  cases right
  cases inputEq
  cases baseEq
  cases partEq
  cases keeps
  rfl

/-- The literal identity comparisons on the base and partial family
reproduce the entire selected formation, including the chosen extension. -/
theorem comparedGlueFormation_identity (formed : DependentGlue.Formation context) :
    comparedGlueFormation (change := Map.identityMap context) formed formed.base formed.part (identityOn formed.input.base) (identityOn formed.input.part) =
      formed := by
  apply formationExt (identityGlueInput formed.input) HEq.rfl HEq.rfl
  exact extensionIdentity (identityGlueInput formed.input) (rawIdentity formed.input) _ _
    (Comparison.glueExtension_preserves formed.input (Map.identityMap context)
      (identityOn formed.input.base) (identityOn formed.input.part) formed.extension)

private theorem normalizedAcrossIdentity (input : DisplayedGlueInput.{0} context)
    {target : DisplayedGlueInput.{0} context} (sameInput : target = input)
    (raw : Data.GlueComparison target.glueData input.glueData (Map.identityMap context))
    (sameRaw : HEq raw (Data.GlueComparison.identity input.glueData)) :
    HEq (DisplayedGlueInput.normalizedComparison raw).value (Map.identityMap input.normalizedGlueFamily.total) := by
  subst target
  have same := eq_of_heq sameRaw
  subst raw
  exact heq_of_eq (congrArg FamilyMap.value (DisplayedGlueInput.normalizedComparison_identity input))

/-- The complete comparison on normalized values is the identity after
identifying the reformed input. This includes the whole face section. -/
theorem comparedGlue_map_identity (formed : DependentGlue.Formation context) :
    HEq (comparedGlue (change := Map.identityMap context) formed formed.base formed.part (identityOn formed.input.base) (identityOn formed.input.part)).map.value
      (Map.identityMap formed.type.family.total) :=
  normalizedAcrossIdentity formed.input (identityGlueInput formed.input) _ (rawIdentity formed.input)

private theorem alignedGoal {ctx : SubstitutionContext} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
    {comparison : Comparison next.type first.type ctx.geometry.map} (aligned : Aligned ctx first next comparison) :
    HEq first next := by
  cases aligned
  rfl

private theorem alignedMap {ctx : SubstitutionContext} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
    {comparison : Comparison next.type first.type ctx.geometry.map} (aligned : Aligned ctx first next comparison) :
    HEq comparison.map.value (Map.identityMap first.type.family.total) := by
  cases aligned
  rename_i fixed
  exact heq_of_eq (Map.equal_of_apply_eq fixed)

open LexicalSubstitution (Geometry)

/-- A same-host Glue introduction replays under identity with exactly
its original direct or rebuilt presentation and boundary test. -/
theorem glueIntroduction (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
    (comparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map)
    {formed : DependentGlue.Formation ctx.old} {site : IntroductionSite goal.expected ⟨formed.type, formed.tree⟩}
    {test : DependentGlue.BoundaryCheck formed.input}
    (aligned : Aligned ctx goal.expected nextGoal.expected comparison)
    (picked : chooseGlue goal.expected = some ⟨_, site, .formed formed⟩)
    (offered : host.glueBoundary formed.input = some test) :
    Nonempty (GlueIntroductionAcross host ctx Aligned comparison formed site) := by
  cases allowed with
  | same scope declarations written geometry syntaxEq mapEq =>
    cases geometry with
    | mk map code coordinates =>
      change map = Map.identityMap _ at mapEq
      subst map
      let geometry : Geometry scope scope written := ⟨Map.identityMap _, code, coordinates⟩
      let ctx := sameContext scope declarations written geometry
      let frame : GlueFormationAcross ctx formed :=
        ⟨_, _, formed.base, formed.part, identityOn formed.input.base, identityOn formed.input.part⟩
      have goalEq : goal.expected = nextGoal.expected := eq_of_heq (alignedGoal aligned)
      have goalMap := alignedMap aligned
      let extensionData (target : DependentGlue.Formation ctx.new) (targetEq : target = formed)
          (map : Comparison target.type formed.type ctx.geometry.map)
          (fixed : HEq map.map.value (Map.identityMap formed.type.family.total)) :
          ∃ targetSite : IntroductionSite nextGoal.expected ⟨target.type, target.tree⟩,
            chooseGlue nextGoal.expected = some ⟨_, targetSite, .formed target⟩ ∧
            IntroductionComparison ctx site targetSite map comparison ∧
            ∃ targetTest : DependentGlue.BoundaryCheck target.input, host.glueBoundary target.input = some targetTest := by
        subst target
        cases goal with
        | mk goalExpected goalHead =>
          cases nextGoal with
          | mk nextExpected nextHead =>
            change goalExpected = nextExpected at goalEq
            subst nextExpected
            refine ⟨site, picked, ?_, test, offered⟩
            intro d value
            have goalMapEq : comparison.map.value = Map.identityMap goalExpected.type.family.total := eq_of_heq goalMap
            have localMapEq : map.map.value = Map.identityMap formed.type.family.total := eq_of_heq fixed
            exact (congrArg (fun f => f.apply (site.conversion.forward.value.apply value)) goalMapEq).trans
              (congrArg (fun f => site.conversion.forward.value.apply (f.apply value)) localMapEq).symm
      obtain ⟨targetSite, selected, square, targetTest, targetOffers⟩ := extensionData frame.target
        (comparedGlueFormation_identity formed) frame.comparison (comparedGlue_map_identity formed)
      have baseAligned : Aligned ctx ⟨_, formed.base⟩ ⟨_, frame.baseForm⟩ frame.baseComparison :=
        .same scope declarations written geometry ⟨_, formed.base⟩ frame.baseComparison rfl (fun _ => rfl)
      have partAligned : Aligned (ctx.faceBinder formed.input.face)
          ⟨_, formed.part⟩ ⟨_, frame.partForm⟩ frame.partOnFace :=
        .same (.face scope formed.input.face) (declarations.faceExtension formed.input.face) written
          (geometry.underFaceOf formed.input.face formed.input.face rfl) ⟨_, formed.part⟩ frame.partOnFace rfl (fun _ => rfl)
      exact ⟨⟨frame, targetSite, selected, baseAligned, partAligned, square, targetTest, targetOffers⟩⟩

/-- The actual unglue selector reveals the normalized Glue formation
and checked operand from the direct or rebuilt presentation it used. -/
theorem unglue_selected_of_success {context : Presheaf.{0}} {scope : Telescope context count}
    (operand : SurfaceReading scope) {result : SurfaceReading scope}
    (accepted : operand.unglue = some result) :
    ∃ (formed : DependentGlue.Formation context) (member : SurfaceAt scope formed.tree),
      result = SurfaceReading.ofDecorated (.unglue formed member.term) := by
  unfold SurfaceReading.unglue at accepted
  generalize hExpose : operand.expose = exposed at accepted
  cases operand
  rename_i firstType firstMember firstTerm
  cases exposed
  rename_i secondType secondMember secondTerm
  dsimp only [SurfaceReading.formation] at accepted
  generalize hDirect : firstTerm.read.formation = direct at accepted
  generalize hRebuilt : secondTerm.read.formation = rebuilt at accepted
  cases direct
  case glue input base part extension =>
    let formed : DependentGlue.Formation context := ⟨input, base, part, extension⟩
    exact ⟨formed, ⟨firstMember, firstTerm, hDirect⟩, (Option.some.inj accepted).symm⟩
  all_goals
    cases rebuilt <;> try contradiction
  all_goals
    rename_i input base part extension
    let formed : DependentGlue.Formation context := ⟨input, base, part, extension⟩
    exact ⟨formed, ⟨secondMember, secondTerm, hRebuilt⟩, (Option.some.inj accepted).symm⟩


/-- Replay all successful same-host unglue queries under identity,
including those whose actual head was first rebuilt by the checker. -/
theorem unglue (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {written : ctx.SourceTerm} {operand result : SurfaceReading ctx.source}
    (original : Synthesizes host ctx.source ctx.sourceDecls written operand)
    (moved : RecheckedSynthesis host ctx written operand)
    (picked : operand.unglue = some result) : Nonempty (UnglueAcross ctx result moved.reading) := by
  cases allowed with
  | same scope declarations sigma geometry syntaxEq mapEq =>
    subst sigma
    cases geometry with
    | mk map code coordinates =>
      change map = Map.identityMap _ at mapEq
      subst map
      let geometry : Geometry scope scope LexicalSubstitution.identity := ⟨Map.identityMap _, code, coordinates⟩
      let ctx := sameContext scope declarations LexicalSubstitution.identity geometry
      have checked := moved.accepts
      change synthesizeWithDeclarations host scope declarations (written.subst LexicalSubstitution.identity) = some moved.reading at checked
      have writtenEq := LexicalTerm.subst_identity (show LexicalTerm _ scope.dimensionCount from written)
      have accepted := (synthesize_iff host scope declarations written operand).mpr original
      have same := Option.some.inj (checked.symm.trans
        ((congrArg (synthesizeWithDeclarations host scope declarations) writtenEq).trans accepted))
      obtain ⟨formed, first, originalResult⟩ := unglue_selected_of_success operand picked
      let frame : GlueFormationAcross ctx formed :=
        ⟨_, _, formed.base, formed.part, identityOn formed.input.base, identityOn formed.input.part⟩
      have typed (target : DependentGlue.Formation ctx.new) (targetEq : target = formed)
          (map : Comparison target.type formed.type ctx.geometry.map)
          (fixed : HEq map.map.value (Map.identityMap formed.type.family.total)) :
          ∃ next : SurfaceAt ctx.target target.tree,
            moved.reading.unglue = some (SurfaceReading.ofDecorated (.unglue target next.term)) ∧
            Section.Compares map first.member next.member := by
        subst target
        refine ⟨first, (congrArg SurfaceReading.unglue same).trans (picked.trans (congrArg some originalResult)), ?_⟩
        intro d point
        have mapEq : map.map.value = Map.identityMap formed.type.family.total := eq_of_heq fixed
        exact congrArg (fun f => f.apply (first.member.member.apply point)) mapEq
      obtain ⟨next, selected, agrees⟩ := typed frame.target (comparedGlueFormation_identity formed)
        frame.comparison (comparedGlue_map_identity formed)
      exact ⟨⟨formed, frame, first, next, originalResult, selected, agrees⟩⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.OrdinaryReplayIdentity
