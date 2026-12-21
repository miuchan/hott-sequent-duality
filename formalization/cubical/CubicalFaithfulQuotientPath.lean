import CubicalFaithfulQuotientSigma

namespace NatCubical.Glue.Sections.ComposedKanInference

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language)
open RecursiveKanJudgements (Codes Kernel)
open JudgementCompiler (Value)

namespace PathPresentation

/-- The body lives on the actual ambient line and has the two
prescribed endpoint members. -/
structure BodyAt {parameter values context : Presheaf.{0}} {over : Map values context}
    (line : PathLine parameter over) (base : parameter.At d) (body : values.At (d+1)) : Prop where
  atLine : over.apply body = line.line base
  endpoints : ∀ side, values.restrict body (CubeSub.close side) = (line.endpoint side).apply base

def BodyAt.member {parameter values context : Presheaf.{0}} {over : Map values context}
    {line : PathLine parameter over} {base : parameter.At d} {body : values.At (d+1)}
    (ready : BodyAt line base body) : line.Member base :=
  ⟨body, ready.atLine, ready.endpoints⟩

end PathPresentation

/-- Native dependent paths with registered codes for their line,
endpoints, abstraction of a checked body, and signed application. -/
structure PathPresentation (parameter : Language) (ambient : Family) where
  line : PathLine parameter.family ambient.type.family.projection
  paths : Codes parameter (line.fibrant ambient.type.kan)
  kernel : Kernel paths
  lineCode : {d : Nat} → parameter.Code d → ambient.context.Code (d+1)
  line_sound : ∀ {d} (base : parameter.Code d), ambient.context.denote (lineCode base) = line.line (parameter.denote base)
  endpointCode : {d : Nat} → Bool → parameter.Code d → ambient.Code d
  endpoint_sound : ∀ {d} (side : Bool) (base : parameter.Code d),
    ambient.codes.denote (endpointCode side base) = (line.endpoint side).apply (parameter.denote base)
  abstraction : {d : Nat} → (base : parameter.Code d) → (body : ambient.Code (d+1)) →
    PathPresentation.BodyAt line (parameter.denote base) (ambient.codes.denote body) → paths.Code d
  abstraction_sound : ∀ {d} (base : parameter.Code d) (body : ambient.Code (d+1))
    (ready : PathPresentation.BodyAt line (parameter.denote base) (ambient.codes.denote body)),
    paths.denote (abstraction base body ready) = ⟨parameter.denote base, ready.member⟩
  application : {d : Nat} → paths.Code d → Dimension d → ambient.Code d
  application_sound : ∀ {d} (path : paths.Code d) (position : Dimension d),
    ambient.codes.denote (application path position) = (paths.denote path).2.evaluate position

namespace PathPresentation

variable {parameter : Language} {ambient : Family} (presentation : PathPresentation parameter ambient)

abbrev pathFamily : Family :=
  ⟨parameter, presentation.line.fibrant ambient.type.kan, .path ambient.formation presentation.line,
    presentation.paths, presentation.kernel⟩

abbrev Ready (base : parameter.Code d) (body : ambient.Code (d+1)) : Prop :=
  BodyAt presentation.line (parameter.denote base) (ambient.codes.denote body)

def checkBody (base : parameter.Code d) (body : ambient.Code (d+1)) : Bool :=
  ambient.context.equal (ambient.codes.encode body) (presentation.lineCode base) &&
    (ambient.codes.equal (ambient.codes.rename body (CubeSub.close false)) (presentation.endpointCode false base) &&
      ambient.codes.equal (ambient.codes.rename body (CubeSub.close true)) (presentation.endpointCode true base))

theorem checkBody_iff (base : parameter.Code d) (body : ambient.Code (d+1)) :
    presentation.checkBody base body = true ↔ presentation.Ready base body := by
  simp only [checkBody, Bool.and_eq_true, ambient.context.equal_iff, ambient.codes.equal_iff,
    ambient.codes.sound, presentation.line_sound, ambient.codes.rename_denote, presentation.endpoint_sound]
  constructor
  · rintro ⟨atLine, lower, upper⟩
    refine ⟨atLine, ?_⟩
    intro side
    cases side
    · exact lower
    · exact upper
  · intro certified
    exact ⟨certified.atLine, certified.endpoints false, certified.endpoints true⟩

theorem ready_reindex {base : parameter.Code d} {body : ambient.Code (d+1)}
    (ready : presentation.Ready base body) (sub : CubeSub d e) :
    presentation.Ready (parameter.rename base sub) (ambient.codes.rename body sub.lift) := by
  let member := ready.member.restrict sub
  constructor
  · rw [ambient.codes.rename_denote, parameter.rename_denote]
    exact member.atLine
  · intro side
    rw [ambient.codes.rename_denote, parameter.rename_denote]
    exact member.endpoint side

theorem application_at (path : presentation.paths.Code d) (position : Dimension d) :
    ambient.type.family.projection.apply (ambient.codes.denote (presentation.application path position)) =
      ambient.context.family.restrict (presentation.line.line (presentation.paths.denote path).1)
        (FibreAxes.specialize position) :=
  (congrArg ambient.type.family.projection.apply (presentation.application_sound path position)).trans
    ((presentation.paths.denote path).2.evaluate_at position)

theorem abstraction_member (base : parameter.Code d) (body : ambient.Code (d+1))
    (ready : presentation.Ready base body) :
    (presentation.paths.denote (presentation.abstraction base body ready)).2.value = ambient.codes.denote body :=
  congrArg (fun value : presentation.pathFamily.At d => value.2.value) (presentation.abstraction_sound base body ready)

theorem abstraction_reindex_value (base : parameter.Code d) (body : ambient.Code (d+1))
    (ready : presentation.Ready base body) (sub : CubeSub d e) :
    presentation.pathFamily.restrict (presentation.paths.denote (presentation.abstraction base body ready)) sub =
      presentation.paths.denote (presentation.abstraction (parameter.rename base sub)
        (ambient.codes.rename body sub.lift) (presentation.ready_reindex ready sub)) := by
  rw [presentation.abstraction_sound, presentation.abstraction_sound]
  apply Sigma.ext (parameter.rename_denote base sub).symm
  apply PathLine.Member.heq_value (parameter.rename_denote base sub).symm
  exact (ambient.codes.rename_denote body sub.lift).symm

/-- Keep the evaluated body graph when building the path member.
Its actual checked read supplies the path's line value. -/
def abstractField (base : parameter.Code d) (body : ambient.Field (d+1)) (ready : presentation.Ready base body.code) :
    presentation.pathFamily.Field d :=
  ⟨presentation.abstraction base body.code ready, .ready (body.derive.compile.map fun actual =>
    let checked : PathPresentation.BodyAt presentation.line (parameter.denote base) actual.val :=
      actual.property.symm ▸ ready
    ⟨⟨parameter.denote base, checked.member⟩, by
      obtain ⟨_, rfl⟩ := actual
      exact (presentation.abstraction_sound base body.code ready).symm⟩)⟩

def applyField (path : presentation.pathFamily.Field d) (position : Dimension d) : ambient.Field d :=
  ⟨presentation.application path.code position, .ready (path.derive.compile.map fun actual =>
    ⟨actual.val.2.evaluate position, by
      obtain ⟨_, rfl⟩ := actual
      exact (presentation.application_sound path.code position).symm⟩)⟩

def abstractInfer (base : parameter.Code d) (body : Term ambient (d+1)) :
    Option (presentation.pathFamily.Field d) := do
  let selected ← body.infer
  if ready : presentation.checkBody base selected.code = true then
    some (presentation.abstractField base selected ((presentation.checkBody_iff base selected.code).mp ready))
  else none

def applyInfer (path : Term presentation.pathFamily d) (position : Dimension d) : Option (ambient.Field d) :=
  path.infer.map (fun selected => presentation.applyField selected position)

/-- Check and reify the same abstraction without allocating its
proof-relevant graph. The selected line code still carries endpoints. -/
def abstractInferCode (base : parameter.Code d) (body : Term ambient (d+1)) :
    Option (presentation.pathFamily.Code d) := do
  let selected ← body.inferCode
  if ready : presentation.checkBody base selected = true then
    some (presentation.abstraction base selected ((presentation.checkBody_iff base selected).mp ready))
  else none

def applyInferCode (path : Term presentation.pathFamily d) (position : Dimension d) : Option (ambient.Code d) :=
  path.inferCode.map (fun code => presentation.application code position)

theorem abstractInfer_exact (base : parameter.Code d) (body : Term ambient (d+1)) :
    (presentation.abstractInfer base body).map Codes.Field.code = presentation.abstractInferCode base body := by
  rw [abstractInfer, abstractInferCode, Term.inferCode_exact]
  cases found : body.infer with
  | none => rfl
  | some selected =>
    by_cases ready : presentation.checkBody base selected.code = true
    · simp [ready, abstractField]
    · simp [ready]

theorem applyInfer_exact (path : Term presentation.pathFamily d) (position : Dimension d) :
    (presentation.applyInfer path position).map Codes.Field.code = presentation.applyInferCode path position := by
  rw [applyInfer, applyInferCode, Term.inferCode_exact, Option.map_map, Option.map_map]
  rfl

end PathPresentation
end NatCubical.Glue.Sections.ComposedKanInference

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language)
open ComposedKanInference (Family PathPresentation Term)
open RecursiveKanJudgements (Codes)

variable {parameter : Language} {ambient : Family}

private def abstractOutput (original : PathPresentation parameter ambient)
    (base : parameter.Code d) (body : ambient.Code (d+1)) : Option (Code original.paths.language d) :=
  if accepted : original.checkBody base body = true then
    some (quote original.paths.language (original.abstraction base body ((original.checkBody_iff base body).mp accepted)))
  else none

private theorem abstractOutput_agrees (original : PathPresentation parameter ambient)
    {base nextBase : parameter.Code d} {body nextBody : ambient.Code (d+1)}
    (sameBase : parameter.denote base = parameter.denote nextBase)
    (sameBody : ambient.codes.denote body = ambient.codes.denote nextBody) :
    abstractOutput original base body = abstractOutput original nextBase nextBody := by
  have sameCheck : original.checkBody base body = original.checkBody nextBase nextBody := by
    apply Bool.eq_iff_iff.mpr
    rw [original.checkBody_iff, original.checkBody_iff]
    change PathPresentation.BodyAt original.line (parameter.denote base) (ambient.codes.denote body) ↔ _
    rw [sameBase, sameBody]
  by_cases first : original.checkBody base body = true
  · have next := sameCheck.symm.trans first
    rw [abstractOutput, abstractOutput, dite_eq_left first, dite_eq_left next]
    apply congrArg some
    apply Quotient.sound
    change original.paths.denote (original.abstraction base body ((original.checkBody_iff base body).mp first)) =
      original.paths.denote (original.abstraction nextBase nextBody ((original.checkBody_iff nextBase nextBody).mp next))
    rw [original.abstraction_sound, original.abstraction_sound]
    exact Sigma.ext sameBase (PathLine.Member.heq_value sameBase sameBody)
  · have next : original.checkBody nextBase nextBody ≠ true := fun yes => first (sameCheck.trans yes)
    rw [abstractOutput, abstractOutput, dite_eq_right first, dite_eq_right next]

private def abstractLift (original : PathPresentation parameter ambient)
    (base : Code parameter d) (body : (family ambient).Code (d+1)) : Option (Code original.paths.language d) :=
  Quotient.liftOn₂ base body (abstractOutput original)
    (fun _ _ _ _ sameBase sameBody => abstractOutput_agrees original sameBase sameBody)

private theorem abstractLift_present (original : PathPresentation parameter ambient)
    (base : Code parameter d) (body : (family ambient).Code (d+1))
    (ready : PathPresentation.BodyAt original.line (denote parameter base) ((family ambient).codes.denote body)) :
    (abstractLift original base body).isSome = true := by
  revert ready
  refine Quotient.inductionOn₂ base body ?_
  intro a b ready
  change (abstractOutput original a b).isSome = true
  rw [abstractOutput, dite_eq_left ((original.checkBody_iff a b).mpr ready)]
  rfl

private def abstractCode (original : PathPresentation parameter ambient)
    (base : Code parameter d) (body : (family ambient).Code (d+1))
    (ready : PathPresentation.BodyAt original.line (denote parameter base) ((family ambient).codes.denote body)) :
    Code original.paths.language d :=
  (abstractLift original base body).get (abstractLift_present original base body ready)

private theorem abstractCode_quote (original : PathPresentation parameter ambient)
    (base : parameter.Code d) (body : ambient.Code (d+1)) (ready : original.Ready base body) :
    abstractCode original (quote parameter base) (quote ambient.codes.language body) ready =
      quote original.paths.language (original.abstraction base body ready) := by
  have found : abstractLift original (quote parameter base) (quote ambient.codes.language body) =
      some (quote original.paths.language (original.abstraction base body ready)) := by
    change abstractOutput original base body = _
    rw [abstractOutput, dite_eq_left ((original.checkBody_iff base body).mpr ready)]
  exact Option.some.inj ((Option.some_get (abstractLift_present original
    (quote parameter base) (quote ambient.codes.language body) ready)).trans found)

private def lineCode (original : PathPresentation parameter ambient) (base : Code parameter d) :
    (family ambient).context.Code (d+1) :=
  Quotient.lift (fun raw => quote ambient.context (original.lineCode raw))
    (fun a b same => Quotient.sound (by
      change ambient.context.denote (original.lineCode a) = ambient.context.denote (original.lineCode b)
      rw [original.line_sound, original.line_sound]
      exact congrArg original.line.line same)) base

private def endpointCode (original : PathPresentation parameter ambient) (side : Bool) (base : Code parameter d) :
    (family ambient).Code d :=
  Quotient.lift (fun raw => quote ambient.codes.language (original.endpointCode side raw))
    (fun a b same => Quotient.sound (by
      change ambient.codes.denote (original.endpointCode side a) = ambient.codes.denote (original.endpointCode side b)
      rw [original.endpoint_sound, original.endpoint_sound]
      exact congrArg (original.line.endpoint side).apply same)) base

private def applyCode (original : PathPresentation parameter ambient)
    (path : Code original.paths.language d) (position : Dimension d) : (family ambient).Code d :=
  Quotient.lift (fun raw => quote ambient.codes.language (original.application raw position))
    (fun a b same => Quotient.sound (by
      change ambient.codes.denote (original.application a position) = ambient.codes.denote (original.application b position)
      rw [original.application_sound, original.application_sound]
      exact congrArg (fun path : original.pathFamily.At d => path.2.evaluate position) same)) path

/-- The native path presentation descends to quotient codes while its
actual line, endpoints, and Kan structure stay on the same objects. -/
abbrev pathPresentation (original : PathPresentation parameter ambient) :
    PathPresentation (language parameter) (family ambient) where
  line := original.line
  paths := codes original.paths
  kernel := kernel original.kernel
  lineCode := lineCode original
  line_sound base := Quotient.inductionOn base original.line_sound
  endpointCode := endpointCode original
  endpoint_sound side base := Quotient.inductionOn base (original.endpoint_sound side)
  abstraction := abstractCode original
  abstraction_sound base body := Quotient.inductionOn₂ base body (fun a b ready =>
    (congrArg (denote original.paths.language) (abstractCode_quote original a b ready)).trans
      (original.abstraction_sound a b ready))
  application := applyCode original
  application_sound path position := Quotient.inductionOn path (fun raw => original.application_sound raw position)

theorem path_family (original : PathPresentation parameter ambient) :
    (pathPresentation original).pathFamily = family original.pathFamily := rfl

theorem path_body_check_quote (original : PathPresentation parameter ambient)
    (base : parameter.Code d) (body : ambient.Code (d+1)) :
    (pathPresentation original).checkBody (quote parameter base) (quote ambient.codes.language body) =
      original.checkBody base body := rfl

theorem path_abstraction_quote (original : PathPresentation parameter ambient)
    (base : parameter.Code d) (body : ambient.Code (d+1)) (ready : original.Ready base body) :
    (pathPresentation original).abstraction (quote parameter base) (quote ambient.codes.language body) ready =
      quote original.paths.language (original.abstraction base body ready) :=
  abstractCode_quote original base body ready

theorem path_application_quote (original : PathPresentation parameter ambient)
    (path : original.paths.Code d) (position : Dimension d) :
    (pathPresentation original).application (quote original.paths.language path) position =
      quote ambient.codes.language (original.application path position) := rfl


/-- Literal β at a signed position. The body is restricted along the
actual specialization of its bound path coordinate. -/
theorem path_beta (original : PathPresentation parameter ambient) (base : Code parameter d)
    (body : (family ambient).Code (d+1)) (ready : (pathPresentation original).Ready base body)
    (position : Dimension d) :
    (pathPresentation original).application ((pathPresentation original).abstraction base body ready) position =
      (family ambient).codes.rename body (FibreAxes.specialize position) := by
  let lifted := pathPresentation original
  apply denote_injective ambient.codes.language
  exact (lifted.application_sound (lifted.abstraction base body ready) position).trans
    ((congrArg (fun value => ambient.type.family.total.restrict value (FibreAxes.specialize position))
      (lifted.abstraction_member base body ready)).trans
      ((family ambient).codes.rename_denote body (FibreAxes.specialize position)).symm)

theorem path_endpoint (original : PathPresentation parameter ambient)
    (path : (pathPresentation original).paths.Code d) (side : Bool) :
    (pathPresentation original).application path (if side then .top else .bottom) =
      (pathPresentation original).endpointCode side ((pathPresentation original).paths.encode path) := by
  let lifted := pathPresentation original
  apply denote_injective ambient.codes.language
  exact (lifted.application_sound path _).trans
    (((lifted.paths.denote path).2.evaluate_endpoint side).trans
      ((congrArg (lifted.line.endpoint side).apply (lifted.paths.sound path).symm).trans
        (lifted.endpoint_sound side (lifted.paths.encode path)).symm))

theorem path_abstraction_reindex (original : PathPresentation parameter ambient)
    (base : Code parameter d) (body : (family ambient).Code (d+1))
    (ready : (pathPresentation original).Ready base body) (sub : CubeSub d e) :
    (pathPresentation original).paths.rename ((pathPresentation original).abstraction base body ready) sub =
      (pathPresentation original).abstraction ((language parameter).rename base sub)
        ((family ambient).codes.rename body sub.lift) ((pathPresentation original).ready_reindex ready sub) := by
  let lifted := pathPresentation original
  apply denote_injective original.paths.language
  exact (lifted.paths.rename_denote (lifted.abstraction base body ready) sub).trans
    (lifted.abstraction_reindex_value base body ready sub)

theorem path_application_reindex (original : PathPresentation parameter ambient)
    (path : (pathPresentation original).paths.Code d) (position : Dimension d) (sub : CubeSub d e) :
    (family ambient).codes.rename ((pathPresentation original).application path position) sub =
      (pathPresentation original).application ((pathPresentation original).paths.rename path sub) (position.subst sub) := by
  let lifted := pathPresentation original
  let value := lifted.paths.denote path
  apply denote_injective ambient.codes.language
  exact ((family ambient).codes.rename_denote (lifted.application path position) sub).trans
    ((congrArg (fun result => ambient.restrict result sub) (lifted.application_sound path position)).trans
      ((value.2.evaluate_natural position sub).trans
        ((congrArg (fun member : lifted.pathFamily.At e => member.2.evaluate (position.subst sub))
          (lifted.paths.rename_denote path sub).symm).trans
          (lifted.application_sound (lifted.paths.rename path sub) (position.subst sub)).symm)))

theorem path_abstraction_infer_quote (original : PathPresentation parameter ambient)
    (base : parameter.Code d) (body : Term ambient (d+1)) :
    (pathPresentation original).abstractInferCode (quote parameter base) (quoteTerm body) =
      (original.abstractInferCode base body).map (quote original.paths.language) := by
  unfold PathPresentation.abstractInferCode
  rw [quoteTerm_infer]
  cases found : body.inferCode with
  | none => rfl
  | some code =>
    let lifted := pathPresentation original
    let liftedBase := quote parameter base
    let liftedBody := quote ambient.codes.language code
    change (if ready : lifted.checkBody liftedBase liftedBody = true then
      some (lifted.abstraction liftedBase liftedBody ((lifted.checkBody_iff liftedBase liftedBody).mp ready))
      else none) =
      (if ready : original.checkBody base code = true then
        some (original.abstraction base code ((original.checkBody_iff base code).mp ready))
        else none).map (quote original.paths.language)
    have same := path_body_check_quote original base code
    by_cases accepted : original.checkBody base code = true
    · have accepted' : lifted.checkBody liftedBase liftedBody = true := same.trans accepted
      rw [dite_eq_left accepted', dite_eq_left accepted, Option.map_some]
      exact congrArg some (path_abstraction_quote original base code ((original.checkBody_iff base code).mp accepted))
    · have rejected : lifted.checkBody liftedBase liftedBody ≠ true := fun yes => accepted (same.symm.trans yes)
      rw [dite_eq_right rejected, dite_eq_right accepted, Option.map_none]
      rfl

theorem path_application_infer_quote (original : PathPresentation parameter ambient)
    (path : Term original.pathFamily d) (position : Dimension d) :
    (pathPresentation original).applyInferCode (quoteTerm path) position =
      (original.applyInferCode path position).map (quote ambient.codes.language) := by
  let applyQuotient : Code original.paths.language d → Code ambient.codes.language d :=
    fun code => (pathPresentation original).application code position
  change ((quoteTerm path).inferCode.map applyQuotient) = _
  refine (congrArg (Option.map applyQuotient) (quoteTerm_infer path)).trans ?_
  unfold PathPresentation.applyInferCode
  cases path.inferCode with
  | none => rfl
  | some code => exact congrArg some (path_application_quote original code position)


/-- Quotation commutes with the codes of the proof-relevant
abstraction checker, whose body graph remains retained. -/
theorem path_abstractInfer_quote (original : PathPresentation parameter ambient)
    (base : parameter.Code d) (body : Term ambient (d+1)) :
    ((pathPresentation original).abstractInfer (quote parameter base) (quoteTerm body)).map Codes.Field.code =
      (original.abstractInfer base body).map (fun field => quote original.paths.language field.code) := by
  have recorded := congrArg (Option.map (quote original.paths.language)) (original.abstractInfer_exact base body).symm
  simp only [Option.map_map, Function.comp_def] at recorded
  exact ((pathPresentation original).abstractInfer_exact (quote parameter base) (quoteTerm body)).trans
    ((path_abstraction_infer_quote original base body).trans recorded)

theorem path_applyInfer_quote (original : PathPresentation parameter ambient)
    (path : Term original.pathFamily d) (position : Dimension d) :
    ((pathPresentation original).applyInfer (quoteTerm path) position).map Codes.Field.code =
      (original.applyInfer path position).map (fun field => quote ambient.codes.language field.code) := by
  have recorded := congrArg (Option.map (quote ambient.codes.language)) (original.applyInfer_exact path position).symm
  simp only [Option.map_map, Function.comp_def] at recorded
  exact ((pathPresentation original).applyInfer_exact (quoteTerm path) position).trans
    ((path_application_infer_quote original path position).trans recorded)

namespace PathQuotientExample

open VertexLabelKernel (Vertex)
open VertexLabelPathKernel (pairLine pathCodes pathKernel tailFamily applyRule)

private abbrev Grade : Bool → Type
  | false => Fin 2
  | true => Fin 3

private instance (grade : Bool) : DecidableEq (Grade grade) := by
  cases grade <;> (unfold Grade; infer_instance)

private def fallback : (grade : Bool) → Grade grade
  | false => 0
  | true => 0

private abbrev parameters := VertexLabelKernel.language (Sigma Grade × Sigma Grade)
private noncomputable abbrev values := tailFamily fallback
private abbrev actualLine := pairLine Grade

private noncomputable abbrev presented : PathPresentation parameters values where
  line := actualLine
  paths := pathCodes parameters actualLine fallback
  kernel := pathKernel parameters actualLine fallback
  lineCode base := (actualLine.line (parameters.denote base)).2
  line_sound _ := rfl
  endpointCode side base :=
    ((VertexLabelSigmaKernel.encode Grade).apply ((actualLine.endpoint side).apply (parameters.denote base))).2
  endpoint_sound side base := VertexLabelSigmaKernel.decode_encode Grade ((actualLine.endpoint side).apply (parameters.denote base))
  abstraction base _ _ := base
  abstraction_sound base _ ready := Sigma.ext rfl
    (heq_of_eq (VertexLabelPathKernel.uniqueMember actualLine (parameters.denote base) ready.member))
  application path position :=
    (applyRule parameters actualLine fallback).code path (fun vertex => VertexLabelKernel.evaluate vertex position) True.intro
  application_sound path position :=
    ((applyRule parameters actualLine fallback).sound path
      (fun vertex => VertexLabelKernel.evaluate vertex position) True.intro).trans
    (VertexLabelPathKernel.applyRule_signed parameters actualLine fallback
      ((pathCodes parameters actualLine fallback).denote path) position)

private def endPair (_ : Vertex 1) : Sigma Grade × Sigma Grade := (⟨false, 1⟩, ⟨true, 2⟩)

private def goodBody (vertex : Vertex 2) : Sigma Grade :=
  if vertex 0 then ⟨true, 2⟩ else ⟨false, 1⟩

private def badBody (vertex : Vertex 2) : Sigma Grade :=
  if vertex 0 then ⟨true, 1⟩ else ⟨false, 1⟩

private noncomputable abbrev lifted := pathPresentation presented

theorem checked_abstraction :
    lifted.abstractInferCode (quote parameters endPair) (quoteTerm (.given goodBody)) =
      some (quote presented.paths.language endPair) :=
  (path_abstraction_infer_quote presented endPair (.given goodBody)).trans rfl

/-- A body over exactly the right ambient grades still fails when its
upper endpoint member is wrong. -/
theorem rejected_upper_endpoint :
    lifted.abstractInferCode (quote parameters endPair) (quoteTerm (.given badBody)) = none :=
  (path_abstraction_infer_quote presented endPair (.given badBody)).trans rfl

/-- A checked path can be applied on an independent signed axis. -/
theorem signed_application :
    lifted.applyInferCode (.given (quote presented.paths.language endPair)) (.literal 0 false) =
      some (quote values.codes.language (fun vertex => if !vertex 0 then ⟨true, 2⟩ else ⟨false, 1⟩)) :=
  (path_application_infer_quote presented (.given endPair) (.literal 0 false)).trans rfl

end PathQuotientExample
end NatCubical.Glue.Sections.FaithfulCodeQuotient
