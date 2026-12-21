import CubicalScheduledKanBox
import CubicalRussellUniverseKan
import CubicalPresheafSigmaBaseChange

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

namespace ScheduledGlue

open Data (EndpointExtension FibreExtension approximation unglueBox upperExtent)

universe u

variable {context : Presheaf.{0}} {face : Face context} {data : Data.{0,u} context face}

section Glue

variable (baseKan : Kan Cofibrations.original data.baseOver) (partKan : Kan Cofibrations.original data.partFaceOver)
variable (test : face.Test)
variable (presented : ∀ {d} (parameter : context.At d),
  ∃ guard : Dimension d, Extent.atParameter face parameter = Extent.formula guard)
variable (extension : FibreExtension (data := data) (cof := Cofibrations.original))
variable (box : Box data.contextMap d) (allowed : Cofibrations.original.allows box.extent)

/-- The base approximation is the shared Kan graph on the actual
    unglued projections of the incoming cap and whole side. -/
def approximationGraph (fields : ScheduledKanBox.Fields box) :
    ReadyCuts.Rooted { value : data.Base.At d // value = approximation baseKan box allowed } :=
  let projected := fields.project data.unglue (fun value => value.2.base_at)
  let graph := ScheduledKanBox.compile projected baseKan allowed
  graph.certified.map fun value => ⟨value.val.val,
    (congrArg Subtype.val value.property).trans
      (congrArg Subtype.val (ScheduledKanBox.compile_canonical projected baseKan allowed))⟩

abbrev chosenExtension :=
  (Data.cchmEndpointExtension baseKan partKan test presented extension).choose box allowed

abbrev chosenUpperAllowed :=
  (Data.cchmEndpointExtension baseKan partKan test presented extension).upperAllowed box allowed

/-- Whole-line preservation and the chosen fibre operation are
    independent checked inputs to the actual endpoint extension. -/
def endpointGraph :
    ReadyCuts.Rooted { value : EndpointExtension baseKan box allowed //
      value = chosenExtension baseKan partKan test presented extension box allowed } :=
  let preserve := Data.derivePreservation baseKan partKan.cchmFilling (fun _ => ⟨.literal 0 true, rfl⟩)
  let admissible := Data.original_fibre_admissibility (data := data) presented
  let first : ReadyCuts.Rooted { value // value = preserve } := .atom ⟨preserve, rfl⟩
  let next : ReadyCuts.Rooted { value // value = extension } := .atom ⟨extension, rfl⟩
  first.map₂ next fun whole fibre =>
    ⟨whole.val.endpointExtension box allowed test admissible fibre.val, by
      rcases whole with ⟨_, rfl⟩
      rcases fibre with ⟨_, rfl⟩
      rfl⟩

/-- At an exposed upper parameter the actual fibre extension can also
    be consumed directly. Its base member is read from the shared Kan
    graph, and the moving partial boundary is a separate dependency. -/
def fibrePointGraph (fields : ScheduledKanBox.Fields box) (active : face.holds box.upper) :
    ReadyCuts.Rooted (Data.FibrePoint (data := data) (approximation baseKan box allowed)) :=
  let preserve := Data.derivePreservation baseKan partKan.cchmFilling (fun _ => ⟨.literal 0 true, rfl⟩)
  let admitted := Data.original_fibre_admissibility (data := data) presented
  let boundary := Data.glueFibreBoundary baseKan partKan box allowed test preserve
  let boundaryGraph : ReadyCuts.Rooted { moved // moved = boundary } := .atom ⟨boundary, rfl⟩
  (approximationGraph baseKan box allowed fields).map₂ boundaryGraph fun approx side =>
    let lower := approx.property.symm ▸ (Data.approximation_at baseKan box allowed).symm ▸ active
    let named := approx.property.symm ▸ side.val
    let result := extension.extend approx.val (Data.fibreBoundaryExtent box) lower
      (admitted.boundaryAllowed box allowed) named
    approx.property ▸ result

theorem fibrePointGraph_canonical (fields : ScheduledKanBox.Fields box) (active : face.holds box.upper) :
    (fibrePointGraph baseKan partKan test presented extension box allowed fields active).canonical =
      (Data.derivePreservation baseKan partKan.cchmFilling (fun _ => ⟨.literal 0 true, rfl⟩)).extendHere
        box allowed test (Data.original_fibre_admissibility (data := data) presented) extension active := by
  unfold fibrePointGraph
  rw [ReadyCuts.Rooted.canonical_map₂, ReadyCuts.Rooted.canonical_atom]
  rcases (approximationGraph baseKan box allowed fields).canonical with ⟨_, rfl⟩
  rfl

def correctionFields (fields : ScheduledKanBox.Fields box) :
    ScheduledKanBox.Fields ((chosenExtension baseKan partKan test presented extension box allowed).correctedBox test) :=
  ⟨approximationGraph baseKan box allowed fields,
    (endpointGraph baseKan partKan test presented extension box allowed).map fun value =>
      ⟨value.val.correctionWall test,
        congrArg (fun endData : EndpointExtension baseKan box allowed => endData.correctionWall test) value.property⟩⟩

def correctedBaseGraph (fields : ScheduledKanBox.Fields box) :
    ReadyCuts.Rooted { value : data.Base.At d // value =
      ((chosenExtension baseKan partKan test presented extension box allowed).resultValue test
        (chosenUpperAllowed baseKan partKan test presented extension box allowed)).base } :=
  let boundary := correctionFields baseKan partKan test presented extension box allowed fields
  let active := Cofibrations.original.union (chosenUpperAllowed baseKan partKan test presented extension box allowed) allowed
  (ScheduledKanBox.compile boundary baseKan active).certified.map fun value =>
    ⟨value.val.val, (congrArg Subtype.val value.property).trans
      (congrArg Subtype.val (ScheduledKanBox.compile_canonical boundary baseKan active))⟩

def partialGraph :
    ReadyCuts.Rooted {piece : Partial data.Part (upperExtent box) //
      piece = (chosenExtension baseKan partKan test presented extension box allowed).piece} :=
  (endpointGraph baseKan partKan test presented extension box allowed).map fun value =>
    ⟨value.val.piece, congrArg EndpointExtension.piece value.property⟩

private def assemble (base : { value : data.Base.At d // value =
      ((chosenExtension baseKan partKan test presented extension box allowed).resultValue test
        (chosenUpperAllowed baseKan partKan test presented extension box allowed)).base })
    (part : {piece : Partial data.Part (upperExtent box) //
      piece = (chosenExtension baseKan partKan test presented extension box allowed).piece}) :
    ScheduledKanBox.UpperMember box :=
  let old := (chosenExtension baseKan partKan test presented extension box allowed).resultValue test
    (chosenUpperAllowed baseKan partKan test presented extension box allowed)
  let value : data.Value box.upper :=
    { base := base.val
      base_at := base.property.symm ▸ old.base_at
      pieces := part.val.value
      natural := part.val.natural
      congruent := part.val.congruent
      agrees := by
        intro e sub active
        rw [base.property, part.property]
        exact old.agrees sub active }
  ⟨⟨box.upper, value⟩, rfl⟩

/-- The final Glue value reads the corrected base and partial piece
    graph. Its kernel certificate checks the relation between them. -/
def compile (fields : ScheduledKanBox.Fields box) : ReadyCuts.Rooted (ScheduledKanBox.UpperMember box) :=
  (correctedBaseGraph baseKan partKan test presented extension box allowed fields).map₂
    (partialGraph baseKan partKan test presented extension box allowed)
    (assemble baseKan partKan test presented extension box allowed)

theorem compile_canonical (fields : ScheduledKanBox.Fields box) :
    (compile baseKan partKan test presented extension box allowed fields).canonical =
      ScheduledKanBox.chosen (Data.cchmGlueKan baseKan partKan test presented extension) box allowed := by
  unfold compile
  rw [ReadyCuts.Rooted.canonical_map₂]
  rcases (correctedBaseGraph baseKan partKan test presented extension box allowed fields).canonical with ⟨_, rfl⟩
  rcases (partialGraph baseKan partKan test presented extension box allowed).canonical with ⟨_, rfl⟩
  rfl

def cut (fields : ScheduledKanBox.Fields box)
    (body : ReadyCuts.Rooted (ScheduledKanBox.UpperMember box → result)) : ReadyCuts.Rooted result :=
  (compile baseKan partKan test presented extension box allowed fields).map₂ body (fun value finish => finish value)

theorem cut_canonical (fields : ScheduledKanBox.Fields box)
    (body : ReadyCuts.Rooted (ScheduledKanBox.UpperMember box → result)) :
    (cut baseKan partKan test presented extension box allowed fields body).canonical =
      body.canonical (ScheduledKanBox.chosen (Data.cchmGlueKan baseKan partKan test presented extension) box allowed) := by
  simp only [cut, ReadyCuts.Rooted.canonical_map₂, compile_canonical]

theorem cut_terminal (fields : ScheduledKanBox.Fields box)
    (body : ReadyCuts.Rooted (ScheduledKanBox.UpperMember box → result))
    {graph : ReadyCuts.Rooted result} (compiled : graph = cut baseKan partKan test presented extension box allowed fields body)
    {state : ReadyCuts.State graph.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial graph.program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values graph.root).map (cast graph.resultType) =
      some (body.canonical (ScheduledKanBox.chosen (Data.cchmGlueKan baseKan partKan test presented extension) box allowed)) :=
  (graph.terminal_value reached terminal).trans (congrArg some
    ((congrArg ReadyCuts.Rooted.canonical compiled).trans
      (cut_canonical baseKan partKan test presented extension box allowed fields body)))

end Glue
end ScheduledGlue

namespace ScheduledRussell

open Russell

universe u

section

variable {d : Nat} (box : Box universeProjection.{u} d)
  (allowed : Cofibrations.original.allows box.extent)
  (testDecision : ∀ {e} (sub : CubeSub d e), Decidable (box.extent.holds sub))

/-- The actual composition input reads the checked cap and whole code
    wall. In particular the derived line is not supplied as an
    independent input code. -/
def inputGraph (fields : ScheduledKanBox.Fields box) :
    ReadyCuts.Rooted { input : CompositionInput.{u} d // input = compositionInputWithTest box allowed testDecision } :=
  fields.cap.map₂ fields.side fun lower whole =>
    ⟨{ cap := lower.val
       extent := box.extent
       allowed := allowed
       test := testDecision
       side := whole.val
       lower := by intro e sub active; rw [whole.property, lower.property]; exact box.lower sub active },
      by
        rcases lower with ⟨_, rfl⟩
        rcases whole with ⟨_, rfl⟩
        rfl⟩

/-- Strict chart naming consumes the actual compiled composition data. -/
def chartsGraph (fields : ScheduledKanBox.Fields box) :
    ReadyCuts.Rooted.{u+1} (ULift.{u+1} { charts : (compositionInputWithTest box allowed testDecision).LocalRawCharts //
      charts = (compositionInputWithTest box allowed testDecision).rawCharts }) :=
  (inputGraph box allowed testDecision fields).map fun located =>
    ⟨⟨located.property ▸ located.val.rawCharts, by
      rcases located with ⟨_, rfl⟩
      rfl⟩⟩

/-- The reversed-line fibre extension is a separate dependency of the
    strict code assembly. -/
def lineFibreGraph (fields : ScheduledKanBox.Fields box) :
    ReadyCuts.Rooted.{u+1} (ULift.{u+1} { value : Data.FibreExtension
      (data := (compositionInputWithTest box allowed testDecision).glueData) (cof := Cofibrations.original) //
      value = (compositionInputWithTest box allowed testDecision).fibreExtension }) :=
  (inputGraph box allowed testDecision fields).map fun located =>
    ⟨⟨located.property ▸ located.val.fibreExtension, by
      rcases located with ⟨_, rfl⟩
      rfl⟩⟩

def codeGraph (fields : ScheduledKanBox.Fields box) : ReadyCuts.Rooted (RussellCode.{u} d) :=
  (chartsGraph box allowed testDecision fields).map₂ (lineFibreGraph box allowed testDecision fields) fun charts fibres =>
    (compositionInputWithTest box allowed testDecision).strictGlueCode charts.down.val fibres.down.val

theorem codeGraph_canonical (fields : ScheduledKanBox.Fields box) :
    (codeGraph box allowed testDecision fields).canonical = universeKan.compose box allowed := by
  unfold codeGraph
  rw [ReadyCuts.Rooted.canonical_map₂]
  rcases (chartsGraph box allowed testDecision fields).canonical.down with ⟨_, rfl⟩
  rcases (lineFibreGraph box allowed testDecision fields).canonical.down with ⟨_, rfl⟩
  exact congrArg CompositionInput.strictComposeCode (compositionInputWithTest_eq box allowed testDecision)

theorem codeGraph_restrict (fields : ScheduledKanBox.Fields box) (sub : CubeSub d e)
    (pulled : ScheduledKanBox.Fields (box.pull sub))
    (afterTest : ∀ {f} (next : CubeSub e f), Decidable ((box.pull sub).extent.holds next)) :
    russellUniverse.restrict (codeGraph box allowed testDecision fields).canonical sub =
      (codeGraph (box.pull sub) (Cofibrations.original.pull allowed sub) afterTest pulled).canonical := by
  exact (congrArg (fun code => russellUniverse.restrict code sub) (codeGraph_canonical box allowed testDecision fields)).trans
    ((universeKan.natural box allowed sub).trans
      (codeGraph_canonical (box.pull sub) (Cofibrations.original.pull allowed sub) afterTest pulled).symm)

structure DecodedOutput (box : Box universeProjection.{u} d)
    (allowed : Cofibrations.original.allows box.extent) where
  code : RussellCode.{u} d
  selected : code = universeKan.compose box allowed
  decoded : Fibrant.{0,u} (representable d)
  exactDecode : decoded = decodeFibrant code.classify
  decodedCode : decoded = code

/-- Read the exact chosen code and apply the actual universal decoding
    operation, retaining both the code and the decoded fibrant family. -/
def decodedGraph (fields : ScheduledKanBox.Fields box) : ReadyCuts.Rooted (DecodedOutput box allowed) :=
  (codeGraph box allowed testDecision fields).certified.map fun selected =>
    ⟨selected.val, selected.property.trans (codeGraph_canonical box allowed testDecision fields),
      decodeFibrant selected.val.classify, rfl, decodeFibrant_classify selected.val⟩

noncomputable def chosenDecoded : DecodedOutput box allowed :=
  let code := universeKan.compose box allowed
  ⟨code, rfl, decodeFibrant code.classify, rfl, decodeFibrant_classify code⟩

private theorem decodedChoice_eq (code : RussellCode.{u} d) (selected : code = universeKan.compose box allowed) :
    (⟨code, selected, decodeFibrant code.classify, rfl, decodeFibrant_classify code⟩ : DecodedOutput box allowed) =
      chosenDecoded box allowed := by
  subst code
  rfl

theorem decodedGraph_canonical (fields : ScheduledKanBox.Fields box) :
    (decodedGraph box allowed testDecision fields).canonical = chosenDecoded box allowed := by
  unfold decodedGraph
  rw [ReadyCuts.Rooted.canonical_map]
  exact decodedChoice_eq box allowed _ _

def decodedCut (fields : ScheduledKanBox.Fields box)
    (body : ReadyCuts.Rooted (DecodedOutput box allowed → result)) : ReadyCuts.Rooted result :=
  (decodedGraph box allowed testDecision fields).map₂ body (fun output continuation => continuation output)

theorem decodedCut_canonical (fields : ScheduledKanBox.Fields box)
    (body : ReadyCuts.Rooted (DecodedOutput box allowed → result)) :
    (decodedCut box allowed testDecision fields body).canonical = body.canonical (chosenDecoded box allowed) := by
  simp only [decodedCut, ReadyCuts.Rooted.canonical_map₂, decodedGraph_canonical]

theorem decodedCut_terminal (fields : ScheduledKanBox.Fields box)
    (body : ReadyCuts.Rooted (DecodedOutput box allowed → result))
    {graph : ReadyCuts.Rooted result} (compiled : graph = decodedCut box allowed testDecision fields body)
    {state : ReadyCuts.State graph.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial graph.program) state) (terminal : ReadyCuts.Terminal state) :
    (state.values graph.root).map (cast graph.resultType) = some (body.canonical (chosenDecoded box allowed)) :=
  (graph.terminal_value reached terminal).trans
    (congrArg some ((congrArg ReadyCuts.Rooted.canonical compiled).trans (decodedCut_canonical box allowed testDecision fields body)))

end
namespace Example

private def unitDisplay : Displayed.{0,0} terminalContext where
  fibre _ := Unit
  restrict value _ := value
  identity value := HEq.rfl
  compose value first next := HEq.rfl
  congruent := by intros; exact HEq.rfl

private theorem unitTotal_eq (a b : unitDisplay.total.At d) : a = b := by
  rcases a with ⟨parameter, value⟩
  rcases b with ⟨nextParameter, nextValue⟩
  cases parameter
  cases nextParameter
  cases value
  cases nextValue
  rfl

private def unitFamily : Fibrant.{0,0} terminalContext where
  family := unitDisplay
  kan := {
    compose := fun box _ => ⟨box.upper, ()⟩
    atUpper := fun _ _ => rfl
    natural := fun _ _ _ => unitTotal_eq _ _
    full := fun _ _ _ => unitTotal_eq _ _ }

private def constantCode (d : Nat) : RussellCode.{0} d := unitFamily.classify.apply ()

private theorem constantCode_natural (sub : CubeSub d e) :
    russellUniverse.restrict (constantCode d) sub = constantCode e :=
  unitFamily.classify.natural () sub

private def proper : Extent 1 := Extent.newest 0 false

private def wholeCodeWall : Wall russellUniverse.{0} proper where
  value {e} _ _ := constantCode (e+1)
  natural _ next _ _ := constantCode_natural next.lift
  congruent _ _ _ := rfl

private def box : Box universeProjection.{0} 1 where
  parameter := ()
  extent := proper
  cap := constantCode 1
  side := wholeCodeWall
  capAt := rfl
  sideAt _ _ := rfl
  lower sub _ := (constantCode_natural (CubeSub.close false)).trans (constantCode_natural sub).symm

private theorem allowed : Cofibrations.original.allows box.extent :=
  Extent.newest_allowed 0 false

private def liveSide : CubeSub 1 0 := CubeSub.close false

private def testSide {e : Nat} (sub : CubeSub 1 e) : Decidable (box.extent.holds sub) :=
  presentationTest box (.literal 0 false) rfl sub

#guard @decide (box.extent.holds liveSide) (testSide liveSide)
#guard !(@decide (box.extent.holds CubeSub.identity) (testSide CubeSub.identity))

theorem actualProperExtent :
    box.extent.holds liveSide ∧ ¬box.extent.holds CubeSub.identity := by
  refine ⟨Extent.newest_close_active 0 false, ?_⟩
  intro full
  have impossible := (Extent.newest_holds false (CubeSub.identity : CubeSub 1 1)).mp full
  change false = true at impossible
  cases impossible

private def pairWithUnit (type : RussellCode.{0} d) : RussellCode.{0} d :=
  type.sigma (unitFamily.reindex ⟨fun _ => (), fun _ _ => rfl⟩)

private def continuation : ReadyCuts.Rooted (DecodedOutput box allowed → RussellCode.{0} 0) :=
  .atom fun output => pairWithUnit (output.decoded.reindex (cubeMap liveSide))

private def program : ReadyCuts.Rooted (RussellCode.{0} 0) :=
  decodedCut box allowed testSide (ScheduledKanBox.Fields.ofBox box) continuation

/-- The proper exterior composition is actually decoded, restricted
    onto the retained wall, and combined with a second fibrant type
    by the chosen dependent sum operation. -/
theorem composedCode_thenSigma : program.canonical = pairWithUnit (constantCode 0) := by
  unfold program
  rw [decodedCut_canonical]
  unfold continuation
  rw [ReadyCuts.Rooted.canonical_atom]
  change pairWithUnit ((decodeFibrant ((compositionInput box allowed).strictComposeCode.classify)).reindex
    (cubeMap liveSide)) = _
  rw [decodeFibrant_classify]
  have output := (compositionInput box allowed).strictComposeCode_onSide liveSide actualProperExtent.1
  exact congrArg pairWithUnit (output.trans (constantCode_natural (CubeSub.close true)))

theorem example_terminal {state : ReadyCuts.State program.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial program.program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values program.root).map (cast program.resultType) = some (pairWithUnit (constantCode 0)) :=
  (program.terminal_value reached terminal).trans (congrArg some composedCode_thenSigma)

end Example

end ScheduledRussell
end NatCubical.Glue.Sections
