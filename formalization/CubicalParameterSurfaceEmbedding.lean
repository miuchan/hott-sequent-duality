import CubicalParameterSurfaceInference
import CubicalParameterSurfaceTree

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open ParameterRaw (RawScope)

private theorem replaySurfaceConversion {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {registry : Conversions} {surface : SurfaceReading scope} {old : Typed scope}
    {form : Derivation context type} {picked : TypedAt scope type}
    (same : surface.inferredMember = old.inferredMember) (selected : old.coerceTo registry form = some picked) :
    ∃ (term : ParameterDecorated scope picked.member) (recorded : term.read.formation = form),
      surface.coerce registry form = some ⟨picked.member, term, recorded⟩ := by
  obtain ⟨surfaceType, surfaceMember, surfaceTerm⟩ := surface
  obtain ⟨oldType, ⟨oldMember, oldProof⟩⟩ := old
  simp only [SurfaceReading.inferredMember, Typed.inferredMember, InferredMember.mk.injEq] at same
  obtain ⟨rfl, sameMember, sameForm⟩ := same
  cases (eq_of_heq sameMember)
  obtain ⟨iso, queried, rfl⟩ := (Typed.coerceTo_exact _ registry form _).mp selected
  have actual := (congrArg (fun tree => registry.query tree form) (eq_of_heq sameForm)).trans queried
  exact ⟨.convert form iso surfaceTerm, rfl, (SurfaceReading.coerce_exact _ registry form _).mpr ⟨iso, actual, rfl⟩⟩

private theorem embeddedNode {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {raw : ParameterRaw scope} {head : ParameterRaw.Operator (.of scope)}
    {operands : head.Operands} (written : raw.layer = ⟨head, operands⟩)
    {children : (SurfaceHead.annotated head).Readings} {result : SurfaceReading scope}
    (premises : ∀ i, SurfaceElaborates registry (SurfaceTerm.embed (operands i)) (children i))
    (checked : (SurfaceHead.annotated head).check registry children = some result) :
    SurfaceElaborates registry (SurfaceTerm.embed raw) result := by
  rw [SurfaceTerm.embed, written]
  exact .node _ premises checked

/-- Every accepted annotated derivation replays in the independent
surface syntax, retaining the complete inferred member and formation. -/
theorem ParameterElaborates.surfaceEmbedding {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {raw : ParameterRaw scope} {typed : Typed scope}
    (read : ParameterElaborates registry raw typed) :
    ∃ output : SurfaceReading scope, SurfaceElaborates registry (SurfaceTerm.embed raw) output ∧
      output.inferredMember = typed.inferredMember := by
  induction read with
  | given form member =>
    exact ⟨_, embeddedNode (raw := .given form member) (head := .given form member) rfl (children := fun i => i.elim0) (fun i => i.elim0) rfl, rfl⟩
  | «variable» scope index =>
    exact ⟨_, embeddedNode (raw := .variable scope index) (head := .variable scope index) rfl (children := fun i => i.elim0) (fun i => i.elim0) rfl, rfl⟩
  | lambda head prior ih =>
    rename_i actualScope domain rawBody original
    obtain ⟨body, bodyRead, same⟩ := ih
    exact ⟨_, embeddedNode (scope := actualScope) (raw := .lambda head _) (head := .lambda head) rfl (children := fun _ => body) (fun _ => bodyRead) rfl,
      congrArg (fun seen : InferredMember _ => (Typed.lambda head (seen.restore (.term actualScope _))).inferredMember) same⟩
  | apply head tail priorFn priorArg fnFits argFits fnIH argIH =>
    rename_i actualScope domain codomain rawFn rawArg givenFn givenArg checkedFn checkedArg
    obtain ⟨fn, fnRead, sameFn⟩ := fnIH
    obtain ⟨arg, argRead, sameArg⟩ := argIH
    obtain ⟨function, formedFn, fnFitsSurface⟩ := replaySurfaceConversion sameFn fnFits
    obtain ⟨actual, formedArg, argFitsSurface⟩ := replaySurfaceConversion sameArg argFits
    refine ⟨SurfaceReading.ofDecorated (.apply tail function actual),
      embeddedNode (scope := actualScope) (raw := .apply head tail _ _) (head := .apply head tail) rfl (children := Fin.cases fn (fun _ => arg))
        (fun i => Fin.cases fnRead (fun _ => argRead) i) ?_, rfl⟩
    change SurfaceReading.annotatedApply registry head tail fn arg = _
    simp only [SurfaceReading.annotatedApply, fnFitsSurface, argFitsSurface, Option.bind_eq_bind, Option.bind_some, pure]
  | pair head tail priorFirst priorSecond fstFits sndFits fstIH sndIH =>
    rename_i actualScope domain codomain rawFirst rawSecond givenFirst givenSecond checkedFirst checkedSecond
    obtain ⟨left, leftRead, sameLeft⟩ := fstIH
    obtain ⟨right, rightRead, sameRight⟩ := sndIH
    obtain ⟨first, formedFirst, firstFits⟩ := replaySurfaceConversion sameLeft fstFits
    obtain ⟨second, formedSecond, secondFits⟩ := replaySurfaceConversion sameRight sndFits
    refine ⟨SurfaceReading.ofDecorated (.pair tail first second),
      embeddedNode (scope := actualScope) (raw := .pair head tail _ _) (head := .pair head tail) rfl (children := Fin.cases left (fun _ => right))
        (fun i => Fin.cases leftRead (fun _ => rightRead) i) ?_, ?_⟩
    · change SurfaceReading.pair registry head tail left right = _
      simp only [SurfaceReading.pair, firstFits, secondFits, Option.bind_eq_bind, Option.bind_some, pure]
    · change InferredMember.mk _ _ (.sigma first.read.formation tail) = _
      rw [formedFirst]
      change _ = InferredMember.mk _ _ (.sigma _ tail)
      rw [Typed.selected_formation fstFits]
      rfl
  | first head tail prior fits ih =>
    rename_i actualScope domain codomain rawPair givenPair checkedPair
    obtain ⟨operand, operandRead, same⟩ := ih
    obtain ⟨pair, recorded, chosen⟩ := replaySurfaceConversion same fits
    refine ⟨SurfaceReading.ofDecorated (.first head pair), embeddedNode (scope := actualScope) (raw := .first head tail _) (head := .first head tail) rfl (children := fun _ => operand)
      (fun _ => operandRead) ?_, rfl⟩
    change SurfaceReading.annotatedFirst registry head tail operand = _
    simp only [SurfaceReading.annotatedFirst, chosen, Option.bind_eq_bind, Option.bind_some, pure]
  | second head tail prior fits ih =>
    rename_i actualScope domain codomain rawPair givenPair checkedPair
    obtain ⟨operand, operandRead, same⟩ := ih
    obtain ⟨pair, recorded, chosen⟩ := replaySurfaceConversion same fits
    refine ⟨SurfaceReading.ofDecorated (.second tail pair), embeddedNode (scope := actualScope) (raw := .second head tail _) (head := .second head tail) rfl (children := fun _ => operand)
      (fun _ => operandRead) ?_, rfl⟩
    change SurfaceReading.annotatedSecond registry head tail operand = _
    simp only [SurfaceReading.annotatedSecond, chosen, Option.bind_eq_bind, Option.bind_some, pure]
  | substitute target written _ ih =>
    obtain ⟨body, bodyRead, same⟩ := ih
    refine ⟨_, embeddedNode (scope := target) (raw := .substitute target written _) (head := .substitute target written) rfl (children := fun _ => body) (fun _ => bodyRead) rfl, ?_⟩
    refine (body.pull_reading target _).trans ?_
    exact congrArg (fun seen : InferredMember _ => (Typed.substitute target written (seen.restore _)).inferredMember) same
  | ascribe form prior fits ih =>
    rename_i actualScope target rawOperand givenOperand checkedOperand
    obtain ⟨operand, operandRead, same⟩ := ih
    obtain ⟨term, recorded, chosen⟩ := replaySurfaceConversion same fits
    refine ⟨SurfaceReading.ofDecorated term, embeddedNode (scope := actualScope) (raw := .ascribe form _) (head := .ascribe form) rfl (children := fun _ => operand)
      (fun _ => operandRead) ?_, ?_⟩
    · change (operand.coerce registry form).map (fun checked => SurfaceReading.ofDecorated checked.term) = _
      rw [chosen]
      rfl
    · exact congrArg (InferredMember.mk _ _) (recorded.trans (Typed.selected_formation fits).symm)
  | pathAbstract prior ih =>
    rename_i actualScope rawBody givenBody
    obtain ⟨body, bodyRead, same⟩ := ih
    exact ⟨_, embeddedNode (scope := actualScope) (raw := .pathAbstract _) (head := .pathAbstract actualScope) rfl (children := fun _ => body) (fun _ => bodyRead) rfl,
      congrArg (fun seen : InferredMember _ => (Typed.pathAbstract (scope := actualScope) (seen.restore (.dimension actualScope))).inferredMember) same⟩
  | pathAbstractAt written priorLower priorUpper priorBody lowerFits upperFits bodyFits boundary lowerIH upperIH bodyIH =>
    rename_i actualScope lowerRaw upperRaw bodyRaw rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
    obtain ⟨lower, lowerRead, sameLower⟩ := lowerIH
    obtain ⟨upper, upperRead, sameUpper⟩ := upperIH
    obtain ⟨body, bodyRead, sameBody⟩ := bodyIH
    obtain ⟨low, lowForm, lowFits⟩ := replaySurfaceConversion sameLower lowerFits
    obtain ⟨high, highForm, highFits⟩ := replaySurfaceConversion sameUpper upperFits
    obtain ⟨middle, middleForm, middleFits⟩ := replaySurfaceConversion sameBody bodyFits
    let ends : (side : Bool) → ParameterDecorated _ (written.endpoints lowerChecked.member upperChecked.member side) :=
      fun side => match side with | false => low | true => high
    refine ⟨SurfaceReading.ofDecorated (.pathAbstractAt ends middle ((written.boundary.exact _ _).mp boundary)),
      embeddedNode (scope := actualScope) (raw := .pathAbstractAt written _ _ _) (head := .pathAbstractAt actualScope written) rfl (children := Fin.cases lower (Fin.cases upper (fun _ => body)))
        (fun i => Fin.cases lowerRead (Fin.cases upperRead (fun _ => bodyRead)) i) ?_, ?_⟩
    · change SurfaceReading.declaredPath registry written lower upper body = _
      simp only [SurfaceReading.declaredPath, lowFits, highFits, middleFits, Option.bind_eq_bind, Option.bind_some,
        dite_eq_left boundary]
      rfl
    · change InferredMember.mk _ _ (DependentPaths.formPath middle.read.formation _) = _
      rw [middleForm]
      rfl
  | pathApply position prior selected ih =>
    rename_i actualScope rawPath givenPath resultTyped
    obtain ⟨path, pathRead, same⟩ := ih
    obtain ⟨result, found, exactRead⟩ := Option.map_eq_some_iff.mp
      ((path.pathApply_recheck position same).trans (congrArg (Option.map Typed.inferredMember) selected))
    exact ⟨result, embeddedNode (scope := actualScope) (raw := .pathApply _ position) (head := .pathApply position) rfl (children := fun _ => path) (fun _ => pathRead) found, exactRead⟩
  | glue formed agreement priorBase priorPart baseFits partFits boundary baseIH partIH =>
    rename_i actualScope baseRaw partRaw givenBase givenPart baseChecked partChecked
    obtain ⟨base, baseRead, sameBase⟩ := baseIH
    obtain ⟨part, partRead, samePart⟩ := partIH
    obtain ⟨whole, formedWhole, wholeFits⟩ := replaySurfaceConversion sameBase baseFits
    obtain ⟨narrow, formedPart, narrowFits⟩ := replaySurfaceConversion samePart partFits
    refine ⟨SurfaceReading.ofDecorated (.glue formed whole narrow ((agreement.exact _ _).mp boundary)),
      embeddedNode (scope := actualScope) (raw := .glue formed agreement _ _) (head := .glue formed agreement) rfl (children := Fin.cases base (fun _ => part))
        (fun i => Fin.cases baseRead (fun _ => partRead) i) ?_, rfl⟩
    change SurfaceReading.glue registry formed agreement base part = _
    simp only [SurfaceReading.glue, wholeFits, narrowFits, Option.bind_eq_bind, Option.bind_some, dite_eq_left boundary]
  | unglue prior selected ih =>
    rename_i actualScope rawOperand givenOperand resultTyped
    obtain ⟨operand, operandRead, same⟩ := ih
    obtain ⟨result, found, exactRead⟩ := Option.map_eq_some_iff.mp
      ((operand.unglue_recheck same).trans (congrArg (Option.map Typed.inferredMember) selected))
    exact ⟨result, embeddedNode (scope := actualScope) (raw := .unglue _) (head := .unglue actualScope) rfl (children := fun _ => operand) (fun _ => operandRead) found, exactRead⟩
  | ascribeRussell formed meaning priorCode priorValue codeFits selected codeIH valueIH =>
    rename_i actualScope carrier codeRaw valueRaw givenCode givenValue resultTyped checkedOldCode
    obtain ⟨code, codeRead, sameCode⟩ := codeIH
    obtain ⟨value, valueRead, sameValue⟩ := valueIH
    obtain ⟨checkedCode, codeForm, foundCode⟩ := replaySurfaceConversion sameCode codeFits
    obtain ⟨oldValue, valueFits, rfl⟩ := Option.map_eq_some_iff.mp selected
    obtain ⟨checkedValue, valueForm, foundValue⟩ := replaySurfaceConversion sameValue valueFits
    refine ⟨SurfaceReading.ofDecorated (.ascribeRussell meaning checkedCode checkedValue),
      embeddedNode (scope := actualScope) (raw := .ascribeRussell formed meaning _ _) (head := .ascribeRussell formed meaning) rfl (children := Fin.cases code (fun _ => value))
        (fun i => Fin.cases codeRead (fun _ => valueRead) i) ?_, ?_⟩
    · change SurfaceReading.ascribeRussell registry formed meaning code value = _
      simp only [SurfaceReading.ascribeRussell, foundCode, foundValue, Option.bind_eq_bind, Option.bind_some, pure]
    · exact congrArg (InferredMember.mk _ _) (Typed.selected_formation valueFits).symm
  | compose written priorCap priorWalls capFits wallFits boundary capIH wallIH =>
    rename_i actualScope arity capRaw walls rawCap capChecked rawWalls wallChecks
    obtain ⟨cap, capRead, sameCap⟩ := capIH
    obtain ⟨lower, lowerForm, foundCap⟩ := replaySurfaceConversion sameCap capFits
    let surfaces := fun i => Classical.choose (wallIH i)
    have surfaceReads : ∀ i, SurfaceElaborates registry (SurfaceTerm.embed (walls i)) (surfaces i) :=
      fun i => (Classical.choose_spec (wallIH i)).1
    have wallFound := fun i => replaySurfaceConversion (Classical.choose_spec (wallIH i)).2 (wallFits i)
    let sides := fun i => Classical.choose (wallFound i)
    let annotations := fun i => Classical.choose (Classical.choose_spec (wallFound i))
    have checkedWalls : ∀ i, (surfaces i).coerce registry (written.sideFormation i) =
        some ⟨(wallChecks i).member, sides i, annotations i⟩ :=
      fun i => Classical.choose_spec (Classical.choose_spec (wallFound i))
    refine ⟨SurfaceReading.ofDecorated (.compose written.faces written.guards rfl written.formed lower sides
        ((written.boundary.exact _ _).mp boundary)),
      embeddedNode (scope := actualScope) (raw := .compose written _ _) (head := .compose written) rfl (children := Fin.cases cap surfaces)
        (fun i => Fin.cases capRead surfaceReads i) ?_, rfl⟩
    change SurfaceReading.compose registry written cap surfaces = _
    simp only [SurfaceReading.compose, foundCap, allTable_complete _ _ checkedWalls, Option.bind_eq_bind,
      Option.bind_some, dite_eq_left boundary]

private theorem replayOldConversion {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {registry : Conversions} {surface : SurfaceReading scope} {old : Typed scope}
    {form : Derivation context type} {picked : SurfaceAt scope form}
    (same : surface.inferredMember = old.inferredMember) (selected : surface.coerce registry form = some picked) :
    ∃ proof : Judgement scope picked.member,
      old.coerceTo registry form = some ⟨picked.member, proof⟩ ∧ proof.formation = form := by
  obtain ⟨surfaceType, surfaceMember, surfaceTerm⟩ := surface
  obtain ⟨oldType, ⟨oldMember, oldProof⟩⟩ := old
  simp only [SurfaceReading.inferredMember, Typed.inferredMember, InferredMember.mk.injEq] at same
  obtain ⟨rfl, sameMember, sameForm⟩ := same
  cases (eq_of_heq sameMember)
  obtain ⟨iso, queried, rfl⟩ := (SurfaceReading.coerce_exact _ registry form _).mp selected
  have actual := (congrArg (fun tree => registry.query tree form) (eq_of_heq sameForm)).symm.trans queried
  exact ⟨.convert form iso oldProof, (Typed.coerceTo_exact _ registry form _).mpr ⟨iso, actual, rfl⟩, rfl⟩

/-- Reverse the checking equation of one annotated node. Every chosen
conversion is replayed on the corresponding checked old operand. -/
private theorem reverseAnnotated {registry : Conversions} {scope : RawScope}
    (head : ParameterRaw.Operator scope) (operands : head.Operands)
    {children : (SurfaceHead.annotated head).Readings}
    {old : (i : Fin head.arity) → Typed (head.operandScope i).telescope}
    {result : SurfaceReading scope.telescope}
    (checked : (SurfaceHead.annotated head).check registry children = some result)
    (premises : ∀ i, ParameterElaborates registry (operands i) (old i))
    (same : ∀ i, (children i).inferredMember = (old i).inferredMember) :
    ∃ typed, ParameterElaborates registry (head.build operands) typed ∧ result.inferredMember = typed.inferredMember := by
  cases head with
  | given form member =>
    cases Option.some.inj checked
    exact ⟨_, .given form member, rfl⟩
  | «variable» scope index =>
    cases Option.some.inj checked
    exact ⟨_, .variable scope index, rfl⟩
  | lambda form =>
    cases Option.some.inj checked
    have observed := same 0
    refine ⟨_, .lambda form (premises 0), ?_⟩
    exact congrArg (fun (seen : InferredMember _) =>
      InferredMember.mk _ (DependentPiSigma.lambda seen.member) (.pi form seen.formation)) observed
  | apply head tail =>
    change SurfaceReading.annotatedApply registry head tail (children 0) (children 1) = some result at checked
    obtain ⟨function, findsFn, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨argument, findsArg, exactRead⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj exactRead
    obtain ⟨fnProof, oldFn, _⟩ := replayOldConversion (same 0) findsFn
    obtain ⟨argProof, oldArg, _⟩ := replayOldConversion (same 1) findsArg
    exact ⟨_, .apply head tail (premises 0) (premises 1) oldFn oldArg, rfl⟩
  | pair head tail =>
    change SurfaceReading.pair registry head tail (children 0) (children 1) = some result at checked
    obtain ⟨first, findsFirst, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨second, findsSecond, exactRead⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj exactRead
    obtain ⟨firstProof, oldFirst, firstForm⟩ := replayOldConversion (same 0) findsFirst
    obtain ⟨secondProof, oldSecond, _⟩ := replayOldConversion (same 1) findsSecond
    refine ⟨_, .pair head tail (premises 0) (premises 1) oldFirst oldSecond, ?_⟩
    change InferredMember.mk _ _ (.sigma first.term.read.formation tail) =
      InferredMember.mk _ _ (.sigma firstProof.formation tail)
    rw [first.formation, firstForm]
    rfl
  | first head tail =>
    change SurfaceReading.annotatedFirst registry head tail (children 0) = some result at checked
    obtain ⟨pair, finds, exactRead⟩ := Option.bind_eq_some_iff.mp checked
    cases Option.some.inj exactRead
    obtain ⟨_, selected, _⟩ := replayOldConversion (same 0) finds
    exact ⟨_, .first head tail (premises 0) selected, rfl⟩
  | second head tail =>
    change SurfaceReading.annotatedSecond registry head tail (children 0) = some result at checked
    obtain ⟨pair, finds, exactRead⟩ := Option.bind_eq_some_iff.mp checked
    cases Option.some.inj exactRead
    obtain ⟨_, selected, _⟩ := replayOldConversion (same 0) finds
    exact ⟨_, .second head tail (premises 0) selected, rfl⟩
  | substitute target written =>
    cases Option.some.inj checked
    refine ⟨_, .substitute target written (premises 0), ((children 0).pull_reading target _).trans ?_⟩
    exact congrArg (fun (seen : InferredMember _) =>
      (Typed.substitute target written (seen.restore _)).inferredMember) (same 0)
  | ascribe form =>
    obtain ⟨selected, finds, rfl⟩ := Option.map_eq_some_iff.mp checked
    obtain ⟨_, oldPick, oldForm⟩ := replayOldConversion (same 0) finds
    exact ⟨_, .ascribe form (premises 0) oldPick,
      congrArg (InferredMember.mk _ selected.member) (selected.formation.trans oldForm.symm)⟩
  | pathAbstract actualScope =>
    cases Option.some.inj checked
    exact ⟨_, .pathAbstract (premises 0),
      congrArg (fun (seen : InferredMember _) =>
        (Typed.pathAbstract (scope := actualScope) (seen.restore (.dimension actualScope))).inferredMember) (same 0)⟩
  | pathAbstractAt scope written =>
    change SurfaceReading.declaredPath registry written (children 0) (children 1) (children 2) = some result at checked
    obtain ⟨lower, lowFound, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨upper, highFound, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨body, bodyFound, rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    split at rest
    · rename_i good
      cases Option.some.inj rest
      obtain ⟨_, oldLower, _⟩ := replayOldConversion (same 0) lowFound
      obtain ⟨_, oldUpper, _⟩ := replayOldConversion (same 1) highFound
      obtain ⟨_, oldBody, _⟩ := replayOldConversion (same 2) bodyFound
      refine ⟨_, .pathAbstractAt written (premises 0) (premises 1) (premises 2)
        oldLower oldUpper oldBody good, ?_⟩
      change InferredMember.mk _ _ (DependentPaths.formPath body.term.read.formation _) = _
      rw [body.formation]
      rfl
    · cases rest
  | pathApply position =>
    have read := ((children 0).pathApply_recheck position (same 0)).symm
    change (children 0).pathApply position = some result at checked
    obtain ⟨typed, selected, exactRead⟩ := Option.map_eq_some_iff.mp
      (read.trans (congrArg (Option.map SurfaceReading.inferredMember) checked))
    exact ⟨typed, .pathApply position (premises 0) selected, exactRead.symm⟩
  | glue formed agreement =>
    change SurfaceReading.glue registry formed agreement (children 0) (children 1) = some result at checked
    obtain ⟨base, baseFound, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨part, partFound, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · rename_i good
      cases Option.some.inj rest
      obtain ⟨_, oldBase, _⟩ := replayOldConversion (same 0) baseFound
      obtain ⟨_, oldPart, _⟩ := replayOldConversion (same 1) partFound
      exact ⟨_, .glue formed agreement (premises 0) (premises 1) oldBase oldPart good, rfl⟩
    · cases rest
  | unglue =>
    have read := ((children 0).unglue_recheck (same 0)).symm
    change (children 0).unglue = some result at checked
    obtain ⟨typed, selected, exactRead⟩ := Option.map_eq_some_iff.mp
      (read.trans (congrArg (Option.map SurfaceReading.inferredMember) checked))
    exact ⟨typed, .unglue (premises 0) selected, exactRead.symm⟩
  | ascribeRussell formed meaning =>
    change SurfaceReading.ascribeRussell registry formed meaning (children 0) (children 1) = some result at checked
    obtain ⟨code, codeFound, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨value, valueFound, exactRead⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj exactRead
    obtain ⟨codeProof, oldCode, _⟩ := replayOldConversion (same 0) codeFound
    obtain ⟨valueProof, oldValue, valueForm⟩ := replayOldConversion (same 1) valueFound
    refine ⟨⟨_, ⟨value.member, valueProof⟩⟩, .ascribeRussell formed meaning (premises 0) (premises 1) oldCode ?_,
      congrArg (InferredMember.mk _ value.member) valueForm.symm⟩
    exact congrArg (Option.map fun atForm => (⟨_, atForm⟩ : Typed _)) oldValue
  | compose written =>
    change SurfaceReading.compose registry written (children 0) (fun i => children i.succ) = some result at checked
    obtain ⟨cap, capFound, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨sides, wallsFound, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · rename_i good
      cases Option.some.inj rest
      obtain ⟨_, oldCap, _⟩ := replayOldConversion (same 0) capFound
      have exactWall := fun i => replayOldConversion (same i.succ) (allTable_get wallsFound i)
      let rebuiltWalls := fun i => Classical.choose (exactWall i)
      let oldWalls := fun i => (Classical.choose_spec (exactWall i)).1
      exact ⟨_, .compose written (premises 0) (fun i => premises i.succ) oldCap oldWalls good, rfl⟩
    · cases rest

private theorem embeddedReverseAtSize {registry : Conversions} :
    ∀ size, ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {raw : ParameterRaw scope} {result : SurfaceReading scope}, raw.reductionSize = size →
      SurfaceElaborates registry (SurfaceTerm.embed raw) result →
      ∃ typed, ParameterElaborates registry raw typed ∧ result.inferredMember = typed.inferredMember := by
  intro size
  induction size using Nat.strongRecOn with
  | ind size earlier =>
    intro _ _ _ raw result sized accepted
    rw [SurfaceTerm.embed] at accepted
    cases accepted with
    | node head premises selected =>
      have restored : ∀ i : Fin raw.layer.1.arity,
          ∃ typed, ParameterElaborates registry (raw.layer.2 i) typed ∧
            (‹(SurfaceHead.annotated raw.layer.1).Readings› i).inferredMember = typed.inferredMember := by
        intro i
        exact earlier _ (sized ▸ ParameterRaw.operand_reductionSize_lt raw i) rfl (premises i)
      let originals := fun i => Classical.choose (restored i)
      have readable := fun i => (Classical.choose_spec (restored i)).1
      have observed := fun i => (Classical.choose_spec (restored i)).2
      have rebuilt := reverseAnnotated raw.layer.1 raw.layer.2 (old := originals) selected readable observed
      simpa only [ParameterRaw.layer_build_back] using rebuilt

theorem SurfaceElaborates.parameterEmbedding {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {raw : ParameterRaw scope} {result : SurfaceReading scope}
    (read : SurfaceElaborates registry (SurfaceTerm.embed raw) result) :
    ∃ typed, ParameterElaborates registry raw typed ∧ result.inferredMember = typed.inferredMember :=
  embeddedReverseAtSize raw.reductionSize rfl read

namespace SurfaceTerm

theorem synthesize_embed_success {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {raw : ParameterRaw scope} {typed : Typed scope}
    (checked : raw.infer registry = some typed) :
    ((embed raw).synthesize registry).map SurfaceReading.inferredMember = some typed.inferredMember := by
  obtain ⟨output, accepted, exactRead⟩ := (ParameterRaw.infer_sound checked).surfaceEmbedding
  rw [((embed raw).synthesize_iff registry output).mpr accepted, Option.map_some, exactRead]

/-- Exact compatibility of the independent surface compiler with the
original annotated checker, including rejection and literal formation. -/
theorem synthesize_embed_exact {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (raw : ParameterRaw scope) :
    ((embed raw).synthesize registry).map SurfaceReading.inferredMember =
      (raw.infer registry).map Typed.inferredMember := by
  cases original : raw.infer registry with
  | some typed => exact synthesize_embed_success original
  | none =>
    cases elaborated : (embed raw).synthesize registry with
    | none => rfl
    | some reading =>
      obtain ⟨typed, accepted, _⟩ := ((synthesize_iff registry (embed raw) reading).mp elaborated).parameterEmbedding
      have found := (ParameterRaw.infer_iff registry raw typed).mpr accepted
      rw [original] at found
      contradiction

end SurfaceTerm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
