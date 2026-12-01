import CubicalCheckedRussellComposition
import CubicalCheckedKanJudgement

namespace NatCubical.Glue.Sections.CheckedRussellSynthesis

open BoundSides (CubeSub)
open AnnotatedJudgementCheck (Language CodedMap RawBox terminalLanguage)
open ScheduledRussellProducts (Small)
open JudgementCompiler (JudgementResult)

variable {context : Presheaf.{0}} (inputType : ReadyCuts.Rooted (Small.{0} context))
  {codomain : Small.{0} inputType.canonical.family.total}
  (formation : FormationCompiler.Derivation inputType.canonical.family.total codomain)

/-- A scheduled type-producing judgement can itself be the domain
premise of a dependent constructor. The second graph lives over its
actual selected domain. -/
def formationFields : ScheduledRussellProducts.Fields.{0} context :=
  ⟨inputType, formation.prepare.compile.map Subtype.val⟩

def formed : ReadyCuts.Rooted (Small.{0} context) :=
  ScheduledRussellProducts.decodedGraph .sigma (formationFields inputType formation)

theorem formed_canonical :
    (formed inputType formation).canonical = inputType.canonical.sigma codomain := by
  rw [formed, ScheduledRussellProducts.decodedGraph_canonical]
  change inputType.canonical.sigma (formation.prepare.compile.map Subtype.val).canonical = _
  rw [ReadyCuts.Rooted.canonical_map, formation.prepare.compile.canonical.property]

theorem formed_pull {new : Presheaf.{0}} (change : Map new context) :
    (ScheduledRussellProducts.decodedGraph .sigma ((formationFields inputType formation).pull change)).canonical =
      (inputType.canonical.sigma codomain).reindex change := by
  rw [ScheduledRussellProducts.decodedSigma_pull]
  exact congrArg (fun family : Small.{0} context => family.reindex change) (formed_canonical inputType formation)

variable {source target : Language} {coded : CodedMap source target}
  {parameter : Map target.family context}
  (model : FamilyMap coded.map (inputType.canonical.sigma codomain).family.projection parameter)
  {raw : RawBox source target d} (box : RawBox.Checked coded raw)

private abbrev pairType := inputType.canonical.sigma codomain

private def chosenPair : (pairType inputType (codomain := codomain)).family.total.At d :=
  (CheckedKanJudgement.output model box).val

private theorem chosenAt :
    (pairType inputType (codomain := codomain)).family.projection.apply (chosenPair inputType model box) =
      (CheckedKanJudgement.actualBox model box).upper :=
  (CheckedKanJudgement.output model box).property

private abbrev pairResult :=
  JudgementResult (CheckedKanJudgement.actualBox model box).upper (chosenPair inputType model box)

private def assemble (typeRead : FormationCompiler.Selected (pairType inputType (codomain := codomain)))
    (memberRead : JudgementCompiler.ValueAt (chosenPair inputType model box)) : pairResult inputType model box :=
  let member := cast (congrArg (fun type : Small.{0} context => type.family.total.At d) typeRead.property.symm)
    memberRead.val
  ⟨typeRead.val, member, by
    obtain ⟨_, rfl⟩ := typeRead
    obtain ⟨_, rfl⟩ := memberRead
    exact chosenAt inputType model box,
   typeRead.property, by
    obtain ⟨_, rfl⟩ := typeRead
    obtain ⟨_, rfl⟩ := memberRead
    rfl⟩

private theorem assemble_exact (typeRead : FormationCompiler.Selected (pairType inputType (codomain := codomain)))
    (memberRead : JudgementCompiler.ValueAt (chosenPair inputType model box)) :
    assemble inputType model box typeRead memberRead =
      ⟨pairType inputType (codomain := codomain), chosenPair inputType model box,
        chosenAt inputType model box, rfl, HEq.rfl⟩ := by
  obtain ⟨_, rfl⟩ := typeRead
  obtain ⟨_, rfl⟩ := memberRead
  rfl

/-- The checked Kan graph supplies the interpreted member while the
selected type is read from its own checked formation graph. -/
def compiledPair : ReadyCuts.Rooted (pairResult inputType model box) :=
  (formed inputType formation).certified.map₂ (CheckedKanJudgement.derive model box).compile.lift
    (fun read member => assemble inputType model box ⟨read.val, read.property.trans (formed_canonical inputType formation)⟩
      member.down)

theorem compiledPair_canonical :
    (compiledPair inputType formation model box).canonical =
      ⟨pairType inputType (codomain := codomain), chosenPair inputType model box,
        chosenAt inputType model box, rfl, HEq.rfl⟩ := by
  unfold compiledPair
  rw [ReadyCuts.Rooted.canonical_map₂, ReadyCuts.Rooted.canonical_lift]
  exact assemble_exact inputType model box _ _

private def recover (result : pairResult inputType model box) :
    JudgementCompiler.ValueAt (chosenPair inputType model box) := by
  let typeEq := result.atType
  refine ⟨cast (congrArg (fun type : Small.{0} context => type.family.total.At d) typeEq) result.member, ?_⟩
  rcases result with ⟨actual, member, named, rfl, same⟩
  exact eq_of_heq same

def secondValue : codomain.family.total.At d :=
  (inputType.canonical.family.sigmaNested codomain.family).value.apply (chosenPair inputType model box)

def firstValue : inputType.canonical.family.total.At d :=
  codomain.family.projection.apply (secondValue inputType model box)

private abbrev secondResult :=
  JudgementResult (firstValue inputType model box) (secondValue inputType model box)

private def projectSecond (result : pairResult inputType model box) : secondResult inputType model box :=
  let pair := recover inputType model box result
  let project := (inputType.canonical.family.sigmaNested codomain.family).value
  let value := project.apply pair.val
  have exactValue : value = secondValue inputType model box := congrArg project.apply pair.property
  ⟨codomain, value, congrArg codomain.family.projection.apply exactValue, rfl, heq_of_eq exactValue⟩

/-- The second projection consumes the fully compiled dependent pair.
Its result retains the first member as its actual fibre index. -/
def synthesize : ReadyCuts.Rooted (secondResult inputType model box) :=
  (compiledPair inputType formation model box).map (projectSecond inputType model box)

theorem synthesize_canonical :
    (synthesize inputType formation model box).canonical =
      ⟨codomain, secondValue inputType model box, rfl, rfl, HEq.rfl⟩ := by
  unfold synthesize
  rw [ReadyCuts.Rooted.canonical_map, compiledPair_canonical]
  rfl

theorem synthesize_terminal
    {state : ReadyCuts.State (synthesize inputType formation model box).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (synthesize inputType formation model box).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let job := synthesize inputType formation model box
    (state.values job.root).map (cast job.resultType) =
      some ⟨codomain, secondValue inputType model box, rfl, rfl, HEq.rfl⟩ :=
  ((synthesize inputType formation model box).terminal_value reaches terminal).trans
    (congrArg some (synthesize_canonical inputType formation model box))

theorem second_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    codomain.family.total.restrict (secondValue inputType model box) sub =
      secondValue inputType model pulled := by
  let projection := (inputType.canonical.family.sigmaNested codomain.family).value
  exact (projection.natural (chosenPair inputType model box) sub).trans
    (congrArg projection.apply (CheckedKanJudgement.output_reindex model box sub pulled))

theorem first_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    inputType.canonical.family.total.restrict (firstValue inputType model box) sub =
      firstValue inputType model pulled := by
  unfold firstValue
  rw [codomain.family.projection.natural, second_reindex]

section Pullback

variable {new : Presheaf.{0}} (change : Map new context) (newParameter : Map target.family new)
  (oldModel : FamilyMap coded.map (inputType.canonical.sigma codomain).family.projection
    (newParameter.thenMap change))

private def transportModel {left right : Small.{0} new} (same : left = right)
    (value : FamilyMap coded.map right.family.projection newParameter) :
    FamilyMap coded.map left.family.projection newParameter :=
  cast (congrArg (fun family : Small.{0} new =>
    FamilyMap coded.map family.family.projection newParameter) same.symm) value

private theorem transportModel_value {left right : Small.{0} new} (same : left = right)
    (value : FamilyMap coded.map right.family.projection newParameter) (arg : source.family.At d) :
    HEq ((transportModel newParameter same value).value.apply arg) (value.value.apply arg) := by
  cases same
  rfl

private theorem total_coordinates {left right : Small.{0} new} (same : left = right)
    {first : left.family.total.At d} {next : right.family.total.At d} (exactValue : HEq first next) :
    first.1 = next.1 ∧ HEq first.2 next.2 := by
  cases same
  cases exactValue
  exact ⟨rfl, HEq.rfl⟩

/-- Lift the interpretation to the recomputed dependent sum using the
canonical reindexing equality of the actual chosen fibrant families. -/
def pullPairInterpretation :
    FamilyMap coded.map (inputType.canonical.reindexedSigma codomain change).family.projection newParameter :=
  transportModel newParameter (inputType.canonical.sigma_reindex codomain change)
    (CheckedKanJudgement.pullInterpretation change newParameter oldModel)

theorem pullPairInterpretation_projects :
    (pullPairInterpretation inputType change newParameter oldModel).thenFamily
      (inputType.canonical.family.reindexedSigmaMap codomain.family change) = oldModel := by
  apply FamilyMap.equal_of_value_eq
  intro d value
  let original := inputType.canonical.sigma codomain
  let pulled := CheckedKanJudgement.pullInterpretation change newParameter oldModel
  have coordinates := total_coordinates (inputType.canonical.sigma_reindex codomain change)
    (transportModel_value newParameter (inputType.canonical.sigma_reindex codomain change) pulled value)
  have same : (inputType.canonical.family.reindexedSigmaMap codomain.family change).value.apply
      ((pullPairInterpretation inputType change newParameter oldModel).value.apply value) =
      (original.family.reindexFamilyMap change).value.apply (pulled.value.apply value) := by
    exact Sigma.ext (congrArg change.apply coordinates.1) coordinates.2
  exact same.trans (congrArg (fun interpretation => interpretation.value.apply value)
    (CheckedKanJudgement.pullInterpretation_projects change newParameter oldModel))

/-- Projection of the second result across ambient pullback includes
the simultaneous pullback of the selected domain and the tail over
its total space. This equation holds for the actual chosen Kan result. -/
theorem second_pullback :
    (codomain.family.reindexFamilyMap (inputType.canonical.family.reindexFamilyMap change).value).value.apply
      (((inputType.canonical.reindex change).family.sigmaNested
        (codomain.reindex (inputType.canonical.family.reindexFamilyMap change).value).family).value.apply
          (CheckedKanJudgement.output (pullPairInterpretation inputType change newParameter oldModel) box).val) =
      secondValue inputType oldModel box := by
  let head := inputType.canonical
  let projection := (head.family.sigmaNested codomain.family).value
  let model := pullPairInterpretation inputType change newParameter oldModel
  let transportPair := head.family.reindexedSigmaMap codomain.family change
  have chosen : transportPair.value.apply (CheckedKanJudgement.output model box).val =
      (CheckedKanJudgement.output oldModel box).val := by
    refine (head.reindexedSigma_preserves codomain change (CheckedKanJudgement.actualBox model box)
      box.allowed).trans ?_
    apply (head.sigma codomain).kan.compose_equal _ box.allowed box.allowed
    exact (FamilyMap.mapBox_then model transportPair box.box).trans
      (congrArg (fun interpretation => interpretation.mapBox box.box)
        (pullPairInterpretation_projects inputType change newParameter oldModel))
  exact congrArg projection.apply chosen

end Pullback

section Russell

variable {codes : Language} {codeMap : CodedMap codes terminalLanguage}
  (interpret : CheckedRussellComposition.Interpretation.{0} codes)
  {rawCode : RawBox codes terminalLanguage n} (checkedCode : RawBox.Checked codeMap rawCode)

/-- Use the actual decoded result of checking and composing a Russell
box as the input for the generic synthesis pipeline above. -/
def domainGraph : ReadyCuts.Rooted (Small.{0} (representable n)) :=
  (CheckedRussellComposition.compile interpret checkedCode).map ScheduledRussell.DecodedOutput.decoded

theorem domainGraph_canonical :
    (domainGraph interpret checkedCode).canonical =
      Russell.universeKan.compose (CheckedRussellComposition.interpretedBox interpret checkedCode) checkedCode.allowed := by
  rw [domainGraph, ReadyCuts.Rooted.canonical_map]
  exact (CheckedRussellComposition.compile interpret checkedCode).canonical.decodedCode.trans
    (CheckedRussellComposition.compile interpret checkedCode).canonical.selected

theorem domainGraph_reindex (sub : CubeSub n m) (pulled : RawBox.Checked codeMap (rawCode.reindex sub)) :
    (domainGraph interpret checkedCode).canonical.reindex (cubeMap sub) =
      (domainGraph interpret pulled).canonical := by
  simp only [domainGraph, ReadyCuts.Rooted.canonical_map]
  exact CheckedRussellComposition.compile_decoded_reindex interpret checkedCode sub pulled

/-- A later stage is typed over the decoded output, including the
interpretation of its written value codes in the resulting sum. -/
structure LaterStage {context : Presheaf.{0}} (domain : Small.{0} context)
    {source target : Language} (coded : CodedMap source target) (parameter : Map target.family context) where
  codomain : Small.{0} domain.family.total
  formation : FormationCompiler.Derivation domain.family.total codomain
  model : FamilyMap coded.map (domain.sigma codomain).family.projection parameter

/-- Check and synthesize both stages. The second stage receives the
first certified box through its actual decoded type, and the output
retains the first component of the selected pair as its fibre base. -/
structure Accepted (context : Presheaf.{0}) (d : Nat) where
  domain : Small.{0} context
  codomain : Small.{0} domain.family.total
  first : domain.family.total.At d
  second : codomain.family.total.At d
  result : ReadyCuts.Rooted (JudgementResult first second)

def checkAndSynthesize (rawCode : RawBox codes terminalLanguage n)
    {source target : Language} (coded : CodedMap source target)
    (parameter : Map target.family (representable n)) (rawValue : RawBox source target d)
    (later : (checked : RawBox.Checked codeMap rawCode) →
      LaterStage (domainGraph interpret checked).canonical coded parameter) :
    Option (Accepted (representable n) d) :=
  (rawCode.checkBox codeMap).bind fun first =>
    let stage := later first
    let domain := domainGraph interpret first
    (rawValue.checkBox coded).map fun value =>
      ⟨domain.canonical, stage.codomain, firstValue domain stage.model value, secondValue domain stage.model value,
        synthesize domain stage.formation stage.model value⟩

theorem checkAndSynthesize_accepted (rawCode : RawBox codes terminalLanguage n)
    {source target : Language} (coded : CodedMap source target)
    (parameter : Map target.family (representable n)) (rawValue : RawBox source target d)
    (later : (checked : RawBox.Checked codeMap rawCode) →
      LaterStage (domainGraph interpret checked).canonical coded parameter) :
    (checkAndSynthesize interpret rawCode coded parameter rawValue later).isSome = true ↔
      RawBox.Valid codeMap rawCode ∧ RawBox.Valid coded rawValue := by
  have first := (RawBox.checkBox_accepted codeMap rawCode).trans (RawBox.check_iff codeMap rawCode)
  have next := (RawBox.checkBox_accepted coded rawValue).trans (RawBox.check_iff coded rawValue)
  unfold checkAndSynthesize
  cases checked : rawCode.checkBox codeMap with
  | none =>
    rw [checked] at first
    simp [← first]
  | some value =>
    rw [checked] at first
    simp [← first, ← next]

end Russell

namespace Example

open AnnotatedJudgementCheck (natLanguage natOver)
open PresheafNat (terminal fibrantNat discreteMotive)

private def unitCodes : CodedMap terminalLanguage terminalLanguage :=
  ⟨Map.identityMap terminal, fun _ => (), fun _ => rfl⟩

private def codeBox : RawBox terminalLanguage terminalLanguage 1 :=
  ⟨(), (), [⟨.top, ()⟩]⟩

private def codeChecked : RawBox.Checked unitCodes codeBox :=
  codeBox.certify unitCodes rfl

private abbrev codeInterpretation : CheckedRussellComposition.Interpretation.{0} terminalLanguage :=
  fibrantNat.classify

private abbrev fixtureDomain : Small.{0} (representable 1) :=
  fibrantNat.reindex (nameMap (context := terminal) (d := 1) ())

private theorem codeSelectsNat (checked : RawBox.Checked unitCodes codeBox) :
    (domainGraph codeInterpretation checked).canonical = fixtureDomain := by
  rw [domainGraph_canonical]
  have active : checked.box.extent.holds (CubeSub.identity : CubeSub 1 1) :=
    (checked.extent_exact _).mpr ⟨⟨.top, ()⟩, List.mem_singleton_self _, rfl⟩
  refine (Russell.universeKan.full (CheckedRussellComposition.interpretedBox codeInterpretation checked)
    checked.allowed active).trans ?_
  change russellUniverse.restrict
    (codeInterpretation.apply (checked.box.side.value CubeSub.identity active)) (CubeSub.close true) = fixtureDomain
  have selected : checked.box.side.value CubeSub.identity active = () := Unit.ext _ _
  rw [selected]
  exact codeInterpretation.natural () (CubeSub.close true)

private def numeralOf : Map fixtureDomain.family.total PresheafNat.naturals :=
  ⟨fun value => value.2, fun _ _ => rfl⟩

private abbrev finiteFibre : Small.{0} fixtureDomain.family.total :=
  (discreteMotive (fun n => Fin (n+1))).reindex numeralOf

private def fixedVertex : Map terminal (representable 1) where
  apply _ := Quot.mk _ (fun _ => .bottom)
  natural _ _ := rfl

private def pairInterpretation :
    FamilyMap natOver.map (fixtureDomain.sigma finiteFibre).family.projection fixedVertex where
  value := {
    apply := fun n => ⟨fixedVertex.apply (), ⟨n.2, ⟨n.2, Nat.lt_succ_self _⟩⟩⟩
    natural := fun _ _ => rfl }
  over := fun _ => rfl

private def typedStage : LaterStage fixtureDomain natOver fixedVertex :=
  ⟨finiteFibre, .given finiteFibre, pairInterpretation⟩

private def later (checked : RawBox.Checked unitCodes codeBox) :
    LaterStage (domainGraph codeInterpretation checked).canonical natOver fixedVertex :=
  (codeSelectsNat checked).symm ▸ typedStage

private abbrev fixtureStage := later codeChecked

private def valueBox : RawBox natLanguage terminalLanguage 1 :=
  ⟨(), .numeral 3, [⟨.top, .next (.numeral 2)⟩]⟩

private def valueChecked : RawBox.Checked natOver valueBox :=
  valueBox.certify natOver rfl

private def suppliedPoint {domain : Small.{0} (representable 1)}
    (stage : LaterStage domain natOver fixedVertex) : stage.codomain.family.total.At 1 :=
  (domain.family.sigmaNested stage.codomain.family).value.apply
    (stage.model.value.apply (natLanguage.denote (.numeral 3)))

private theorem suppliedPoint_label {domain : Small.{0} (representable 1)} (agree : fixtureDomain = domain) :
    HEq (suppliedPoint (agree ▸ typedStage)).2 (⟨3, by decide⟩ : Fin 4) := by
  cases agree
  rfl

private theorem selectedPoint :
    secondValue (domainGraph codeInterpretation codeChecked) fixtureStage.model valueChecked =
      suppliedPoint fixtureStage := by
  have onRow := CheckedKanJudgement.output_onRow fixtureStage.model valueChecked
    ⟨.top, .next (.numeral 2)⟩ (List.mem_singleton_self _) (CubeSub.identity : CubeSub 1 1) rfl
  rw [cube_lift_identity] at onRow
  let pairFamily := ((domainGraph codeInterpretation codeChecked).canonical.sigma fixtureStage.codomain).family.total
  let upperCode := natLanguage.denote (d := 2) (.next (.numeral 2))
  have actual : chosenPair (domainGraph codeInterpretation codeChecked) fixtureStage.model valueChecked =
      fixtureStage.model.value.apply (natLanguage.denote (d := 1) (.numeral 3)) := by
    calc
      _ = pairFamily.restrict (CheckedKanJudgement.output fixtureStage.model valueChecked).val CubeSub.identity :=
        (pairFamily.identity _).symm
      _ = pairFamily.restrict (pairFamily.restrict (fixtureStage.model.value.apply upperCode) CubeSub.identity)
          (CubeSub.close true) := onRow
      _ = pairFamily.restrict (fixtureStage.model.value.apply upperCode) (CubeSub.close true) :=
        congrArg (fun line => pairFamily.restrict line (CubeSub.close true)) (pairFamily.identity _)
      _ = _ := fixtureStage.model.value.natural upperCode (CubeSub.close true)
  exact congrArg ((domainGraph codeInterpretation codeChecked).canonical.family.sigmaNested fixtureStage.codomain.family).value.apply
    actual

/-- The composite code actually selects Nat, and the second compiled
judgement selects the last inhabitant of the four-element fibre at 3. -/
theorem fixture_terminal_label
    {state : ReadyCuts.State (synthesize (domainGraph codeInterpretation codeChecked)
      fixtureStage.formation fixtureStage.model valueChecked).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial
      (synthesize (domainGraph codeInterpretation codeChecked)
        fixtureStage.formation fixtureStage.model valueChecked).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let job := synthesize (domainGraph codeInterpretation codeChecked)
      fixtureStage.formation fixtureStage.model valueChecked
    ∃ result, (state.values job.root).map (cast job.resultType) = some result ∧
      HEq result.member.2 (⟨3, by decide⟩ : Fin 4) := by
  have selected := synthesize_terminal (domainGraph codeInterpretation codeChecked)
    fixtureStage.formation fixtureStage.model valueChecked reaches terminal
  refine ⟨_, selected, ?_⟩
  change HEq (secondValue (domainGraph codeInterpretation codeChecked) fixtureStage.model valueChecked).2 _
  have dependentSnd {A : Type} {B : A → Type} {left right : Sigma B} (same : left = right) :
      HEq left.2 right.2 := by cases same; rfl
  exact (dependentSnd selectedPoint).trans (suppliedPoint_label (codeSelectsNat codeChecked).symm)

#guard (checkAndSynthesize codeInterpretation (codeMap := unitCodes) codeBox
  natOver fixedVertex valueBox later).isSome

private def invalidValueBox : RawBox natLanguage terminalLanguage 1 :=
  ⟨(), .numeral 3, [⟨.top, .numeral 4⟩]⟩

#guard !(checkAndSynthesize codeInterpretation (codeMap := unitCodes) codeBox
  natOver fixedVertex invalidValueBox later).isSome

end Example

end NatCubical.Glue.Sections.CheckedRussellSynthesis
