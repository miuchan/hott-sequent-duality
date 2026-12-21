import CubicalFullFaceGlueKernel
import CubicalRussellEquivPathPatch

namespace NatCubical.Glue.Sections.ProperFaceGlueKernel

open BoundSides (CubeSub Dimension)

variable {context : Presheaf.{0}} {face : Face context} {data : Data.{0,0} context face}

/-- A strict inverse of the forward map wherever the genuine inner
face is active. The base presheaf need not be supported on that face. -/
structure Inverse (data : Data.{0,0} context face) where
  restore : ∀ {d} (base : data.Base.At d), face.holds (data.baseOver.apply base) → data.Part.At d
  roundtrip : ∀ {d} (base : data.Base.At d) (active : face.holds (data.baseOver.apply base)),
    data.forward.apply (restore base active) = base
  injective : ∀ {d} {first next : data.Part.At d}, data.forward.apply first = data.forward.apply next → first = next

variable (inverse : Inverse data)

/-- The base coordinate determines the whole stored Glue member, even
at a parameter where the face becomes true only on a further pullback. -/
theorem unglue_injective (recover : Inverse data) {d : Nat} {first next : data.glued.At d}
    (same : data.unglue.apply first = data.unglue.apply next) : first = next := by
  have parameters := first.2.base_at.symm.trans ((congrArg data.baseOver.apply same).trans next.2.base_at)
  apply Sigma.ext parameters
  apply Data.Value.heq_components parameters same
  intro e sub before after
  apply recover.injective
  exact (first.2.agrees sub before).trans
    ((congrArg (fun base => data.Base.restrict base sub) same).trans (next.2.agrees sub after).symm)

private def packValue (base : data.Base.At d) : data.Value (data.baseOver.apply base) where
  base := base
  base_at := rfl
  pieces sub active := inverse.restore (data.Base.restrict base sub) ((data.baseOver.natural base sub).symm ▸ active)
  natural sub next _ _ := by
    apply inverse.injective
    rw [← data.forward.natural, inverse.roundtrip, inverse.roundtrip, data.Base.compose]
  congruent same _ _ := inverse.injective
    ((inverse.roundtrip _ _).trans ((data.Base.congruent base same).trans (inverse.roundtrip _ _).symm))
  agrees _ _ := inverse.roundtrip _ _

/-- Pack all partial restrictions by applying the given inverse wherever
the face is visible. The packing commutes with every signed substitution. -/
def pack : Map data.Base data.glued where
  apply base := ⟨data.baseOver.apply base, packValue inverse base⟩
  natural _ _ := unglue_injective inverse rfl

theorem unglue_pack (base : data.Base.At d) : data.unglue.apply ((pack inverse).apply base) = base := rfl

theorem pack_unglue (value : data.glued.At d) : (pack inverse).apply (data.unglue.apply value) = value :=
  unglue_injective inverse rfl

private abbrev idData := Data.identityFibreData data.baseOver

private def projectBoundary {d : Nat} {base : data.Base.At d} {extent : Extent d}
    (boundary : Data.FibreBoundary (data := data) base extent) :
    Data.FibreBoundary (data := idData) base extent where
  piece :=
    { value := fun sub side => data.forward.apply (boundary.piece.value sub side)
      natural := fun sub next before after => (data.forward.natural _ next).trans
        (congrArg data.forward.apply (boundary.piece.natural sub next before after))
      congruent := fun same before after => congrArg data.forward.apply (boundary.piece.congruent same before after) }
  path := boundary.path
  pathAt := boundary.pathAt
  lower := boundary.lower
  upper := boundary.upper

private theorem project_pull {base : data.Base.At d} {extent : Extent d}
    (boundary : Data.FibreBoundary (data := data) base extent) (sub : CubeSub d e) :
    projectBoundary (boundary.pull sub) = (projectBoundary boundary).pull sub := by
  apply eq_of_heq
  exact Data.FibreBoundary.heq_fields rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)

private def liftPoint {base : data.Base.At d} (active : face.holds (data.baseOver.apply base))
    (point : Data.FibrePoint (data := idData) base) : Data.FibrePoint (data := data) base where
  piece := inverse.restore point.piece (point.piece_parameter.symm ▸ active)
  path := point.path
  pathAt := point.pathAt
  lower := point.lower
  upper := point.upper.trans (inverse.roundtrip _ _).symm

variable (baseKan : Kan Cofibrations.original data.baseOver)

private abbrev identityExtension := Data.identityFibreExtension baseKan.cchmFilling

/-- First fill the base path using the existing identity-fibre
extension, then recover its far endpoint in the partial family. -/
def fibreExtension : Data.FibreExtension (data := data) (cof := Cofibrations.original) where
  extend base extent active allowed boundary :=
    liftPoint inverse active ((identityExtension baseKan).extend base extent True.intro allowed (projectBoundary boundary))
  pieceBoundary base extent active allowed boundary sub visible := by
    apply inverse.injective
    rw [← data.forward.natural]
    let filled := (identityExtension baseKan).extend base extent True.intro allowed (projectBoundary boundary)
    change data.Base.restrict (data.forward.apply (liftPoint inverse active filled).piece) sub = _
    exact (congrArg (fun value => data.Base.restrict value sub) (inverse.roundtrip filled.piece _)).trans
      ((identityExtension baseKan).pieceBoundary base extent True.intro allowed (projectBoundary boundary) sub visible)
  pathBoundary base extent _ allowed boundary sub visible :=
    (identityExtension baseKan).pathBoundary base extent True.intro allowed (projectBoundary boundary) sub visible
  pieceNatural base extent active allowed boundary sub after := by
    apply inverse.injective
    rw [← data.forward.natural]
    let first := (identityExtension baseKan).extend base extent True.intro allowed (projectBoundary boundary)
    let moved := data.Base.restrict base sub
    let permitted := Cofibrations.original.pull allowed sub
    let next := (identityExtension baseKan).extend moved (extent.pull sub) True.intro permitted
      (projectBoundary (boundary.pull sub))
    change data.Base.restrict (data.forward.apply (liftPoint inverse active first).piece) sub =
      data.forward.apply (liftPoint inverse after next).piece
    refine (congrArg (fun value => data.Base.restrict value sub) (inverse.roundtrip first.piece _)).trans ?_
    refine ((identityExtension baseKan).pieceNatural base extent True.intro allowed (projectBoundary boundary)
      sub True.intro).trans ?_
    exact (congrArg (fun bound => ((identityExtension baseKan).extend moved (extent.pull sub) True.intro
      permitted bound).piece) (project_pull boundary sub).symm).trans (inverse.roundtrip next.piece _).symm
  pathNatural base extent _ allowed boundary sub _ := by
    change data.Base.restrict ((identityExtension baseKan).extend base extent True.intro allowed
      (projectBoundary boundary)).path sub.lift =
        ((identityExtension baseKan).extend (data.Base.restrict base sub) (extent.pull sub) True.intro
          (Cofibrations.original.pull allowed sub) (projectBoundary (boundary.pull sub))).path
    rw [project_pull]
    exact (identityExtension baseKan).pathNatural base extent True.intro allowed (projectBoundary boundary)
      sub True.intro

/-- At a closed cube this law says that base boxes without an exterior
side keep their cap when both endpoint parameters coincide. -/
abbrev EmptyKeepsCap {source target : Presheaf.{0}} {over : Map source target}
    (kan : Kan Cofibrations.original over) : Prop :=
  ∀ (box : Box over 0) (allowed : Cofibrations.original.allows box.extent),
    (¬ box.extent.holds CubeSub.identity) → over.apply box.cap = box.upper →
    kan.compose box allowed = box.cap

theorem fibre_empty (keeps : EmptyKeepsCap baseKan) {base : data.Base.At 0} {extent : Extent 0}
    (active : face.holds (data.baseOver.apply base)) (allowed : Cofibrations.original.allows extent)
    (boundary : Data.FibreBoundary (data := data) base extent) (quiet : ¬ extent.holds CubeSub.identity) :
    data.forward.apply ((fibreExtension inverse baseKan).extend base extent active allowed boundary).piece = base := by
  let box := Data.IdentityFibre.box data.baseOver (projectBoundary boundary)
  refine (inverse.roundtrip _ _).trans ((baseKan.cchmFilling.upper box allowed).trans ?_)
  exact keeps box allowed quiet (restrict_weaken_close context _ true).symm

section Chosen

variable (partKan : Kan Cofibrations.original data.partFaceOver) (test : face.Test)
variable (presented : ∀ {d} (parameter : context.At d),
  ∃ guard : Dimension d, Extent.atParameter face parameter = Extent.formula guard)

private abbrev chosen := Data.cchmGlueKan baseKan partKan test presented (fibreExtension inverse baseKan)

/-- This is the correction case in which the upper inner face is true
but the generic line and the exterior boundary are both absent. -/
theorem unglue_upper_only (keeps : EmptyKeepsCap baseKan)
    (box : Box data.contextMap 0) (allowed : Cofibrations.original.allows box.extent)
    (upper : (Data.upperExtent box).holds CubeSub.identity)
    (noWhole : ¬ (Data.wholeExtent box).holds CubeSub.identity)
    (noSide : ¬ box.extent.holds CubeSub.identity) :
    data.unglue.apply ((chosen inverse baseKan partKan test presented).compose box allowed) =
      Data.approximation baseKan box allowed := by
  let output := (chosen inverse baseKan partKan test presented).compose box allowed
  let pres := Data.derivePreservation baseKan partKan.cchmFilling (fun _ => ⟨.literal 0 true, rfl⟩)
  let admissible := Data.original_fibre_admissibility (data := data) presented
  let localBox := box.pull CubeSub.identity
  let localOk := Cofibrations.original.pull allowed CubeSub.identity
  have quiet : ¬ (Data.fibreBoundaryExtent localBox).holds CubeSub.identity := by
    intro active
    rcases active with whole | ⟨_, exterior⟩
    · exact noWhole (by
        have moved := (congrArg (fun extent : Extent 0 => extent.holds CubeSub.identity)
          (Data.wholeExtent_pull box CubeSub.identity)) ▸ whole
        exact moved)
    · exact noSide exterior
  have retained := ((Data.approximation_pull baseKan box allowed CubeSub.identity).symm.trans
    (data.Base.identity (Data.approximation baseKan box allowed)))
  have inner : face.holds localBox.upper := by
    change face.holds (context.restrict (context.restrict box.parameter (CubeSub.identity : CubeSub 0 0).lift)
      (CubeSub.close true))
    rw [← Box.end_restrict]
    exact upper
  have active : face.holds (data.baseOver.apply (Data.approximation baseKan localBox localOk)) :=
    (Data.approximation_at baseKan localBox localOk).symm ▸ inner
  have agrees := ((output.2.agrees CubeSub.identity upper).trans (data.Base.identity output.2.base)).symm
  exact agrees.trans ((fibre_empty inverse baseKan keeps active (admissible.boundaryAllowed localBox localOk)
    (Data.glueFibreBoundary baseKan partKan localBox localOk test pres) quiet).trans retained)


/-- For cap-selecting component operations, all four closed-cube
cases of the chosen Glue residual agree strictly with the base approximation
when whole-face lines have the same endpoint parameters. -/
abbrev FixedEndOnFace (data : Data.{0,0} context face) : Prop :=
  ∀ box : Box data.contextMap 0, (Data.wholeExtent box).holds CubeSub.identity →
    context.restrict box.parameter (CubeSub.close false) = box.upper

theorem unglue_composite_closed (baseKeeps : EmptyKeepsCap baseKan) (partKeeps : EmptyKeepsCap partKan)
    (fixedEnd : FixedEndOnFace data)
    (box : Box data.contextMap 0) (allowed : Cofibrations.original.allows box.extent) :
    data.unglue.apply ((chosen inverse baseKan partKan test presented).compose box allowed) =
      Data.approximation baseKan box allowed := by
  let ext := Data.cchmEndpointExtension baseKan partKan test presented (fibreExtension inverse baseKan)
  let output := (chosen inverse baseKan partKan test presented).compose box allowed
  let input := ext.choose box allowed
  let adm := ext.upperAllowed box allowed
  by_cases outer : box.extent.holds CubeSub.identity
  · exact (data.Base.identity output.2.base).symm.trans
      ((input.result_base_on_exterior test adm CubeSub.identity outer).trans
        ((Data.approximation_on_exterior baseKan box allowed CubeSub.identity outer).symm.trans
          (data.Base.identity _)))
  by_cases upper : (Data.upperExtent box).holds CubeSub.identity
  · by_cases whole : (Data.wholeExtent box).holds CubeSub.identity
    · let localBox := box.pull CubeSub.identity
      let branch := Data.projectPart localBox whole
      have partExact := Data.cchmGlueKan_on_whole baseKan partKan test presented
        (fibreExtension inverse baseKan) box allowed CubeSub.identity whole
      have opened : output.2.pieces CubeSub.identity upper = partKan.compose branch
          (Cofibrations.original.pull allowed CubeSub.identity) :=
        (output.2.openAt_restrict CubeSub.identity upper).symm.trans partExact
      have branchEnds : context.restrict localBox.parameter (CubeSub.close false) = localBox.upper :=
        fixedEnd localBox (face.stable whole CubeSub.identity.lift)
      have samePart : data.partFaceOver.apply branch.cap = branch.upper :=
        branch.capAt.trans (Subtype.ext branchEnds)
      have capSide := partKeeps branch (Cofibrations.original.pull allowed CubeSub.identity) outer samePart
      have capAt : (Data.unglueBox box).cap = Data.approximation baseKan box allowed :=
        (baseKeeps (Data.unglueBox box) allowed outer ((Data.unglueBox box).capAt.trans (fixedEnd box whole))).symm
      have capParameter : localBox.cap.1 = context.restrict localBox.parameter (CubeSub.close false) := localBox.capAt
      have onCap : face.holds localBox.cap.1 := capParameter.symm ▸ face.stable whole (CubeSub.close false)
      have openedCap : data.forward.apply branch.cap = localBox.cap.2.base :=
        (localBox.cap.2.agrees CubeSub.identity ((context.identity localBox.cap.1).symm ▸ onCap)).trans
          (data.Base.identity _)
      exact ((output.2.agrees CubeSub.identity upper).trans (data.Base.identity _)).symm.trans
        ((congrArg data.forward.apply (opened.trans capSide)).trans
          (openedCap.trans ((data.Base.identity box.cap.2.base).trans capAt)))
    · exact unglue_upper_only inverse baseKan partKan test presented baseKeeps box allowed upper whole outer
  · exact baseKeeps (input.correctedBox test) (Cofibrations.original.union adm allowed)
      (fun active => active.elim upper outer)
      ((Data.approximation_at baseKan box allowed).trans (restrict_weaken_close context box.upper true).symm)

open VertexLabelKernel (Vertex vertexSub)

/-- Relative members with the same parameter can be recognized by
their closed vertices, even over a nondiscrete context. -/
abbrev VertexSeparates (data : Data.{0,0} context face) : Prop :=
  ∀ {d} (first next : data.Base.At d), data.baseOver.apply first = data.baseOver.apply next →
    (∀ v : Vertex d, data.Base.restrict first (vertexSub v) = data.Base.restrict next (vertexSub v)) →
    first = next

/-- Strictly reify the chosen proper-face Glue composite by packing
the ordinary base composite, including a line whose face appears at its end. -/
theorem composite_exact (separates : VertexSeparates data) (baseKeeps : EmptyKeepsCap baseKan)
    (partKeeps : EmptyKeepsCap partKan) (fixedEnd : FixedEndOnFace data) (box : Box data.contextMap d)
    (allowed : Cofibrations.original.allows box.extent) :
    (chosen inverse baseKan partKan test presented).compose box allowed =
      (pack inverse).apply (Data.approximation baseKan box allowed) := by
  apply unglue_injective inverse
  let output := (chosen inverse baseKan partKan test presented).compose box allowed
  change data.unglue.apply output = Data.approximation baseKan box allowed
  apply separates _ _ (output.2.base_at.trans (Data.approximation_at baseKan box allowed).symm)
  intro v
  let q := vertexSub v
  let localOk := Cofibrations.original.pull allowed q
  refine (congrArg data.unglue.apply ((chosen inverse baseKan partKan test presented).natural box allowed q)).trans ?_
  exact (unglue_composite_closed inverse baseKan partKan test presented baseKeeps partKeeps fixedEnd (box.pull q) localOk).trans
    (Data.approximation_pull baseKan box allowed q).symm

end Chosen


namespace Example

open AnnotatedJudgementCheck (terminalLanguage)
open VertexLabelKernel (Vertex vertexSub chosenKan)

private abbrev stage := representable 1
private abbrev inner := (Extent.newest 0 true).asFace

private def faceTest : inner.Test :=
  (Extent.newest 0 true).faceTest (fun sub => Extent.newestDecidable true sub)

private theorem facePresentation (parameter : stage.At d) :
    ∃ guard : Dimension d, Extent.atParameter inner parameter = Extent.formula guard :=
  (Extent.newest 0 true).original_presentation (Extent.newest_allowed 0 true) parameter

private def toTerminal (parameter : Presheaf.{0}) : Map parameter terminalLanguage.family :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private noncomputable abbrev labelled (parameter : Presheaf.{0}) (label : Type) :=
  (VertexLabelKernel.family label).reindex (toTerminal parameter)

private noncomputable abbrev base := labelled stage Bool
private noncomputable abbrev part := labelled inner.context (Fin 2)

private def toBool (value : Fin 2) : Bool := value.val == 0
private def fromBool (value : Bool) : Fin 2 := if value then 0 else 1

private theorem from_to (value : Fin 2) : fromBool (toBool value) = value :=
  Fin.cases rfl (fun i => Fin.cases rfl (fun j => j.elim0) i) value

private theorem to_from (value : Bool) : toBool (fromBool value) = value := by cases value <;> rfl

private noncomputable def exampleData : Data.{0,0} stage inner where
  Base := base.family.total
  Part := part.family.total
  baseOver := base.family.projection
  partOver := part.family.projection.thenMap ⟨Subtype.val, fun _ _ => rfl⟩
  supported value := value.1.property
  forward := ⟨fun value => ⟨value.1.val, toBool ∘ value.2⟩, fun _ _ => rfl⟩
  over _ := rfl

private noncomputable def recover : Inverse exampleData where
  restore value active := ⟨⟨value.1, active⟩, fromBool ∘ value.2⟩
  roundtrip value _ := Sigma.ext rfl (heq_of_eq (funext fun v => to_from (value.2 v)))
  injective {d first next} same := by
    let over : first.1 = next.1 := Subtype.ext (congrArg Sigma.fst same)
    apply Sigma.ext over
    exact heq_of_eq (funext fun v =>
      (from_to (first.2 v)).symm.trans
        ((congrArg (fun point : exampleData.Base.At d => fromBool (point.2 v)) same).trans (from_to (next.2 v))))

private theorem stays (parameter : Presheaf.{0}) (label : Type)
    (box : Box (labelled parameter label).family.projection 0)
    (allowed : Cofibrations.original.allows box.extent) (quiet : ¬ box.extent.holds CubeSub.identity) :
    ((labelled parameter label).kan.compose box allowed).2 = box.cap.2 := by
  let erased := ((VertexLabelKernel.family label).family.reindexFamilyMap (toTerminal parameter)).mapBox box
  funext v
  classical
  change (if h : box.extent.holds (vertexSub v) then
    ((erased.side.endpoint true).value (vertexSub v) h).2 Fin.elim0 else box.cap.2 v) = box.cap.2 v
  have name : vertexSub v = CubeSub.identity := funext fun i => i.elim0
  exact dite_eq_right (fun active => quiet (name ▸ active))

private theorem keeps (parameter : Presheaf.{0}) (label : Type) :
    EmptyKeepsCap (labelled parameter label).kan := by
  intro box allowed quiet same
  have index : ((labelled parameter label).kan.compose box allowed).1 = box.cap.1 :=
    ((labelled parameter label).kan.atUpper box allowed).trans same.symm
  exact Sigma.ext index (heq_of_eq (stays parameter label box allowed quiet))

private def line : stage.At 1 := genericCube 1
private def lowLabel : base.family.total.At 0 := ⟨stage.restrict line (CubeSub.close false), fun _ => true⟩
private def highLabel : base.family.total.At 0 := ⟨stage.restrict line (CubeSub.close true), fun _ => true⟩

private noncomputable def moving : Box exampleData.contextMap 0 :=
  Box.emptyLine line ((pack recover).apply lowLabel) rfl

private theorem innerAtUpper : (Data.upperExtent moving).holds CubeSub.identity := by
  change (faceTest.exposed (stage.restrict (stage.restrict line (CubeSub.close true)) CubeSub.identity) = true)
  rfl

private theorem innerNotWhole : ¬ (Data.wholeExtent moving).holds CubeSub.identity := by
  change ¬ (faceTest.exposed (stage.restrict line (CubeSub.identity : CubeSub 0 0).lift) = true)
  decide

private theorem innerAbsentLower : ¬ inner.holds lowLabel.1 := by
  change ¬ (faceTest.exposed (stage.restrict line (CubeSub.close false)) = true)
  decide

private noncomputable def computed : exampleData.glued.At 0 :=
  (chosen recover base.kan part.kan faceTest facePresentation).compose moving (Extent.empty_allowed 0)

/-- The written face is false at the lower end, true at the upper
end, and absent on the generic line. The actual CCHM composition
returns the packed upper label, by the strict upper-only correction. -/
theorem moving_face_result : ¬ inner.holds lowLabel.1 ∧ inner.holds highLabel.1 ∧
    computed = (pack recover).apply highLabel := by
  refine ⟨innerAbsentLower, ?_, ?_⟩
  · change faceTest.exposed highLabel.1 = true
    rfl
  · apply unglue_injective recover
    have reduced := unglue_upper_only recover base.kan part.kan faceTest facePresentation (keeps stage Bool)
      moving (Extent.empty_allowed 0) innerAtUpper innerNotWhole (fun found => Extent.empty_elim found)
    refine reduced.trans ?_
    let erased := Data.unglueBox moving
    have index : (base.kan.compose erased (Extent.empty_allowed 0)).1 = highLabel.1 :=
      base.kan.atUpper erased (Extent.empty_allowed 0)
    have value := stays stage Bool erased (Extent.empty_allowed 0) (fun found => Extent.empty_elim found)
    exact Sigma.ext index (heq_of_eq value)

/-- Opening the actual composite at the upper face reads the inverse
label zero, while ungluing it gives the Boolean label true. -/
theorem moving_face_read : ((computed.2.openAt (by
      have atUpper : computed.1 = highLabel.1 := rfl
      exact atUpper.symm ▸ moving_face_result.2.1)).val.2 Fin.elim0 : Fin 2) = 0 ∧
    (exampleData.unglue.apply computed).2 Fin.elim0 = true := by
  have openEq (value : exampleData.glued.At 0) (active : inner.holds value.1) :
      toBool ((value.2.openAt active).val.2 Fin.elim0) = (exampleData.unglue.apply value).2 Fin.elim0 := by
    have exactOutput := (value.2.agrees CubeSub.identity ((stage.identity value.1).symm ▸ active)).trans
      (exampleData.Base.identity _)
    exact congrArg (fun point : exampleData.Base.At 0 => point.2 Fin.elim0) exactOutput
  have tag := congrArg (fun value => (exampleData.unglue.apply value).2 Fin.elim0) moving_face_result.2.2
  refine ⟨?_, tag⟩
  have active : inner.holds computed.1 := moving_face_result.2.1
  have recovered := congrArg fromBool ((openEq computed active).trans tag)
  exact (from_to _).symm.trans recovered

end Example

end NatCubical.Glue.Sections.ProperFaceGlueKernel
