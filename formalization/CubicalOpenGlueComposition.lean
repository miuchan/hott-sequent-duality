import CubicalCheckedGlueComposition
import CubicalOpenNativeFilling
import CubicalFaithfulNatElimination
import CubicalMovingFaceGlueInference

namespace NatCubical.Glue.Sections.OpenGlueComposition

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (CodedMap RawBox Row)
open ComposedKanInference (Family Rows Term Unary)
open ComposedKanInference.NestedSystems (CheckedTerm Expr certify related_bind)
open ComposedKanInference.NestedSystems.OpenPrograms
  (ComputationWithFusion ComputationsWithFusion Environment OpenExpr canonicalSchedule certify_code related_members)
open ComposedKanInference.NestedSystems.OpenPrograms.CutReadback (graph)
open JudgementCompiler (ValueAt)
open OpenRussellComposition (Prepared)
open ReadyCuts (Process Rooted)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)

variable {base : Family} {Γ : List Family} {d e f : Nat}

/-- The partial display and forward map live over the actual truth
locus in the same context as the coded base family. -/
structure Geometry (base : Family) where
  face : Face base.context.family
  part : Small face.context
  forward : Map part.family.total base.type.family.total
  over : ∀ {d} (value : part.family.total.At d),
    base.type.family.projection.apply (forward.apply value) = value.1.val
  test : face.Test
  presented : ∀ {d} (parameter : base.context.family.At d), ∃ r : Dimension d,
    Extent.atParameter face parameter = Extent.formula r

namespace Geometry

variable (geom : Geometry base)

abbrev data : Data.{0,0} base.context.family geom.face where
  Base := base.type.family.total
  Part := geom.part.family.total
  baseOver := base.type.family.projection
  partOver := geom.part.family.projection.thenMap ⟨Subtype.val, fun _ _ => rfl⟩
  supported value := value.1.property
  forward := geom.forward
  over := geom.over

abbrev display : Displayed.{0,0} base.context.family where
  fibre := geom.data.Value
  restrict member sub := member.restrict sub
  identity member := member.restrict_identity
  compose member first next := member.restrict_compose first next
  congruent {_ _ _} member {_ _} same := member.restrict_congruent same

abbrev Extension := Data.FibreExtension (data := geom.data) (cof := Cofibrations.original)

abbrev type (extension : geom.Extension) : Small base.context.family :=
  ⟨geom.display, Data.cchmGlueKan base.type.kan geom.part.kan geom.test geom.presented extension⟩

end Geometry

/-- The real Glue Kan operation is fixed by the semantic inputs, and
the ordinary kernel reifies its chosen result. -/
structure Presentation (base : Family) where
  geometry : Geometry base
  extension : geometry.Extension
  formation : FormationCompiler.Derivation base.context.family (geometry.type extension)
  codes : Codes base.context (geometry.type extension)
  kernel : Kernel codes
  unglueCode : {d : Nat} → codes.Code d → base.Code d
  unglue_sound : ∀ {d} (code : codes.Code d),
    base.codes.denote (unglueCode code) = geometry.data.unglue.apply (codes.denote code)

namespace Presentation

variable (glue : Presentation base)

abbrev family : Family :=
  ⟨base.context, glue.geometry.type glue.extension, glue.formation, glue.codes, glue.kernel⟩

def rule : Unary glue.family base :=
  ⟨glue.geometry.data.unglue, glue.unglueCode, glue.unglue_sound⟩

def Geometry.quote (original : Geometry base) : Geometry (FaithfulCodeQuotient.family base) :=
  ⟨original.face, original.part, original.forward, original.over, original.test, original.presented⟩

def quote : Presentation (FaithfulCodeQuotient.family base) where
  geometry := Geometry.quote glue.geometry
  extension := glue.extension
  formation := glue.formation
  codes := FaithfulCodeQuotient.codes glue.codes
  kernel := FaithfulCodeQuotient.kernel glue.kernel
  unglueCode := (FaithfulCodeQuotient.unary glue.rule).code
  unglue_sound := (FaithfulCodeQuotient.unary glue.rule).sound

end Presentation

namespace Boundary

variable (glue : Presentation base) (fields : Prepared glue.family d) (line : base.context.Code (d+1))

abbrev raw := fields.rawFor line
abbrev Valid := (raw glue fields line).Valid glue.codes.projection

def checked (ready : Valid glue fields line) :
    RawBox.Checked glue.codes.projection (raw glue fields line) :=
  OpenNativeFilling.certify fields line ready

abbrev model : CheckedGlueComposition.Interpretation glue.codes.projection glue.geometry.data
    (Map.identityMap base.context.family) :=
  FamilyMap.identityFamily glue.family.type.family.projection

abbrev installed (ready : Valid glue fields line) : Box glue.geometry.data.contextMap d :=
  CheckedGlueComposition.interpretedBox (model glue) (checked glue fields line ready)

abbrev allowed (ready : Valid glue fields line) : Cofibrations.original.allows (installed glue fields line ready).extent :=
  (checked glue fields line ready).allowed

def staged (ready : Valid glue fields line) : ScheduledKanBox.Fields (installed glue fields line ready) :=
  CheckedGlueComposition.fields (model glue) (checked glue fields line ready)

abbrev extension (ready : Valid glue fields line) :=
  ScheduledGlue.chosenExtension (data := glue.geometry.data) base.type.kan glue.geometry.part.kan glue.geometry.test glue.geometry.presented
    glue.extension (installed glue fields line ready) (allowed glue fields line ready)

abbrev upperAllowed (ready : Valid glue fields line) :=
  ScheduledGlue.chosenUpperAllowed (data := glue.geometry.data) base.type.kan glue.geometry.part.kan glue.geometry.test glue.geometry.presented
    glue.extension (installed glue fields line ready) (allowed glue fields line ready)

def value (ready : Valid glue fields line) : base.At d :=
  ((extension glue fields line ready).resultValue glue.geometry.test (upperAllowed glue fields line ready)).base

/-- Unglue consumes the corrected base computation directly. That
computation uses the unglued cap and wall and the native correction wall. -/
def baseGraph (ready : Valid glue fields line) :
    Rooted {member : base.At d // member = value glue fields line ready} :=
  ScheduledGlue.correctedBaseGraph (data := glue.geometry.data) base.type.kan glue.geometry.part.kan glue.geometry.test glue.geometry.presented
    glue.extension (installed glue fields line ready) (allowed glue fields line ready) (staged glue fields line ready)

def pieceGraph (ready : Valid glue fields line) :
    Rooted {piece : Partial glue.geometry.data.Part (Data.upperExtent (installed glue fields line ready)) //
      piece = (extension glue fields line ready).piece} :=
  ScheduledGlue.partialGraph (data := glue.geometry.data) base.type.kan glue.geometry.part.kan glue.geometry.test glue.geometry.presented
    glue.extension (installed glue fields line ready) (allowed glue fields line ready)

def glueGraph (ready : Valid glue fields line) :
    Rooted (ScheduledKanBox.UpperMember (installed glue fields line ready)) :=
  CheckedGlueComposition.compile (model glue) (checked glue fields line ready)
    base.type.kan glue.geometry.part.kan glue.geometry.test glue.geometry.presented glue.extension

/-- When the context line comes from another computation, install the
value read by that graph as the parameter of the actual correction box. -/
def baseGraphOn (ready : Valid glue fields line) (actual : ValueAt (base.context.denote line)) :
    Rooted {member : base.At d // member = value glue fields line ready} :=
  let original := installed glue fields line ready
  let same := actual.property.trans (checked glue fields line ready).parameter_exact.symm
  let built : Box glue.geometry.data.contextMap d :=
    { original with
      parameter := actual.val
      capAt := original.capAt.trans
        (congrArg (fun axis => base.context.family.restrict axis (CubeSub.close false)) same.symm)
      sideAt := fun sub active => (original.sideAt sub active).trans
        (congrArg (fun axis => base.context.family.restrict axis sub.lift) same.symm) }
  have exactBox : built = original := Box.ext_components same rfl rfl (fun _ _ _ => rfl)
  let nodes : ScheduledKanBox.Fields built := exactBox.symm ▸ staged glue fields line ready
  let selected := ScheduledGlue.correctedBaseGraph (data := glue.geometry.data) base.type.kan
    glue.geometry.part.kan glue.geometry.test glue.geometry.presented glue.extension
    built (allowed glue fields line ready) nodes
  let equal := congrArg glue.geometry.data.unglue.apply
    (glue.family.type.kan.compose_equal exactBox (allowed glue fields line ready) (allowed glue fields line ready))
  selected.map fun member => ⟨member.val, member.property.trans equal⟩

theorem baseGraph_exact (ready : Valid glue fields line) :
    (baseGraph glue fields line ready).canonical.val = value glue fields line ready :=
  (baseGraph glue fields line ready).canonical.property

theorem value_is_unglue (ready : Valid glue fields line) :
    value glue fields line ready = glue.rule.value.apply (glue.family.type.kan.compose
      (checked glue fields line ready).box (allowed glue fields line ready)) := by
  exact congrArg glue.rule.value.apply
    (glue.family.type.kan.compose_equal (FamilyMap.mapBox_identity (checked glue fields line ready).box) _ _)

theorem glueGraph_exact (ready : Valid glue fields line) :
    (glueGraph glue fields line ready).canonical.val = glue.family.type.kan.compose
      (installed glue fields line ready) (allowed glue fields line ready) :=
  congrArg Subtype.val (CheckedGlueComposition.compile_canonical (model glue) (checked glue fields line ready)
    base.type.kan glue.geometry.part.kan glue.geometry.test glue.geometry.presented glue.extension)

theorem at_upper (ready : Valid glue fields line) :
    base.type.family.projection.apply (baseGraph glue fields line ready).canonical.val =
      (installed glue fields line ready).upper := by
  rw [baseGraph_exact]
  exact ((extension glue fields line ready).resultValue glue.geometry.test (upperAllowed glue fields line ready)).base_at

/-- The checked partial endpoint and the reified base are related on
every exposed restriction of the actual selected upper parameter. -/
theorem piece_agrees (ready : Valid glue fields line) (sub : CubeSub d e)
    (active : (Data.upperExtent (installed glue fields line ready)).holds sub) :
    glue.geometry.data.forward.apply ((pieceGraph glue fields line ready).canonical.val.value sub active) =
      base.restrict (baseGraph glue fields line ready).canonical.val sub := by
  rw [(pieceGraph glue fields line ready).canonical.property, baseGraph_exact]
  exact ((extension glue fields line ready).resultValue glue.geometry.test (upperAllowed glue fields line ready)).agrees sub active

theorem glueGraph_base (ready : Valid glue fields line) :
    glue.rule.value.apply (glueGraph glue fields line ready).canonical.val =
      (baseGraph glue fields line ready).canonical.val := by
  rw [glueGraph_exact, baseGraph_exact]
  rfl

theorem on_wall (ready : Valid glue fields line) (row : Row glue.codes.language d)
    (listed : row ∈ (raw glue fields line).rows) (sub : CubeSub d e)
    (active : (Extent.formula row.guard).holds sub) :
    base.restrict (value glue fields line ready) sub =
      glue.rule.value.apply (glue.family.restrict (glue.family.restrict (glue.codes.denote row.line) sub.lift)
        (CubeSub.close true)) := by
  exact (glue.rule.value.natural (glue.family.type.kan.compose
    (installed glue fields line ready) (allowed glue fields line ready)) sub).trans
    (congrArg glue.rule.value.apply (CheckedGlueComposition.selected_onRow (model glue)
      (checked glue fields line ready) base.type.kan glue.geometry.part.kan glue.geometry.test
      glue.geometry.presented glue.extension row listed sub active))

theorem result_sound (ready : Valid glue fields line) :
    base.codes.denote (glue.unglueCode (glue.kernel.result (raw glue fields line) ready)) =
      value glue fields line ready := by
  let rawBox := raw glue fields line
  let plain := rawBox.certify glue.codes.projection ((rawBox.check_iff _).mpr ready)
  let built := checked glue fields line ready
  have same := (CheckedBoxComparison.compare_iff_box plain built).mp
    ((CheckedBoxComparison.compare_iff_box plain plain).mpr rfl)
  have composed := (glue.kernel.result_exact rawBox ready).trans
    (glue.family.type.kan.compose_equal same plain.allowed built.allowed)
  exact (glue.unglue_sound _).trans
    ((congrArg glue.rule.value.apply composed).trans (value_is_unglue glue fields line ready).symm)

/-- This ordinary checked result still carries the actual correction
dependencies when passed as a cap or eliminated by another cut. -/
def resultField (ready : Valid glue fields line) : base.Field d :=
  ⟨glue.unglueCode (glue.kernel.result (raw glue fields line) ready),
    .ready ((baseGraph glue fields line ready).map fun member =>
      ⟨member.val, member.property.trans (result_sound glue fields line ready).symm⟩)⟩

def read : Option (base.At d) :=
  if ready : (raw glue fields line).check glue.codes.projection = true then
    some (value glue fields line (((raw glue fields line).check_iff _).mp ready))
  else none

def readCode : Option (base.Code d) :=
  if ready : (raw glue fields line).check glue.codes.projection = true then
    some (glue.unglueCode (glue.kernel.result (raw glue fields line) (((raw glue fields line).check_iff _).mp ready)))
  else none

theorem readCode_sound :
    (readCode glue fields line).map base.codes.denote = read glue fields line := by
  unfold readCode read
  split
  · exact congrArg some (result_sound glue fields line _)
  · rfl

theorem read_congr {first next : Prepared glue.family d} (same : first.Same next) :
    read glue first line = read glue next line := by
  unfold read
  by_cases ready : (raw glue first line).check glue.codes.projection = true
  · let original := checked glue first line (((raw glue first line).check_iff _).mp ready)
    let cover := same.coverFor original
    have accepted : (raw glue next line).check glue.codes.projection = true :=
      (cover.check_eq _).symm.trans ready
    let replacement := checked glue next line (((raw glue next line).check_iff _).mp accepted)
    rw [dite_eq_left ready, dite_eq_left accepted]
    apply congrArg some
    rw [value_is_unglue, value_is_unglue]
    exact congrArg glue.rule.value.apply (glue.family.type.kan.compose_equal (cover.box_eq original replacement) _ _)
  · have missing : ¬ (raw glue next line).check glue.codes.projection = true := by
      intro accepted
      let replacement := checked glue next line (((raw glue next line).check_iff _).mp accepted)
      exact ready ((same.symm.coverFor replacement).check_eq _ ▸ accepted)
    rw [dite_eq_right ready, dite_eq_right missing]

private theorem lineCover {fields : Prepared glue.family d} {old fresh : base.context.Code (d+1)}
    (read : (raw glue fields old).check glue.codes.projection = true)
    (same : base.context.denote old = base.context.denote fresh) :
    RawBox.CoverReplacement (raw glue fields old) (raw glue fields fresh) :=
  RawBox.CoverReplacement.of_matches ((raw glue fields old).certify glue.codes.projection read)
    same rfl (fun _ covered => covered) (fun _ row listed active => ⟨row, listed, active, rfl⟩)

theorem read_recode (same : base.context.denote line = base.context.denote next) :
    read glue fields line = read glue fields next := by
  unfold read
  by_cases ready : (raw glue fields line).check glue.codes.projection = true
  · let compare := lineCover glue ready same
    have passed : (raw glue fields next).check glue.codes.projection = true :=
      (compare.check_eq _).symm.trans ready
    rw [dite_eq_left ready, dite_eq_left passed]
    apply congrArg some
    rw [value_is_unglue, value_is_unglue]
    exact congrArg glue.rule.value.apply
      (glue.family.type.kan.compose_equal (compare.box_eq (checked glue fields line _) (checked glue fields next _)) _ _)
  · have missing : ¬ (raw glue fields next).check glue.codes.projection = true := by
      intro passed
      exact ready (((lineCover glue passed same.symm).check_eq _).symm.trans passed)
    rw [dite_eq_right ready, dite_eq_right missing]

end Boundary

structure Source (glue : Presentation base) (Γ : List Family) (d : Nat) where
  line : base.context.Code (d+1)
  boundary : OpenRussellComposition.Source Γ glue.family d

namespace Source

variable {glue : Presentation base} (source : Source glue Γ d)

def direct : OpenExpr Γ base d :=
  .unary glue.rule (.compose source.line source.boundary.cap source.boundary.sides)

def execute (env : Environment Γ d) (sub : CubeSub d e) : Process.{0,0} (Option (base.At e)) :=
  let line := base.context.rename source.line sub.lift
  (source.boundary.prepare env sub).checkedBind fun fields =>
    if ready : (Boundary.raw glue fields line).check glue.codes.projection = true then
      .visit (Boundary.baseGraph glue fields line (((Boundary.raw glue fields line).check_iff _).mp ready))
        (fun member => .done (some member.val))
    else .done none

private theorem readRelated (line : base.context.Code (e+1))
    {first next : Option (Prepared glue.family e)} (same : Option.Rel Prepared.Same first next) :
    first.bind (fun fields => Boundary.read glue fields line) =
      next.bind (fun fields => Boundary.read glue fields line) := by
  cases same with
  | none => rfl
  | some related => exact Boundary.read_congr glue line related

theorem execute_lexical (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute env sub).run = (source.boundary.lexical env sub).bind
      (fun fields => Boundary.read glue fields (base.context.rename source.line sub.lift)) := by
  rw [Process.run_exact, execute, Process.result_checkedBind]
  refine Eq.trans ?_ (readRelated _ (source.boundary.prepare_lexical env sub))
  cases prepared : (source.boundary.prepare env sub).result with
  | none => rfl
  | some fields =>
    by_cases ready : (Boundary.raw glue fields (base.context.rename source.line sub.lift)).check glue.codes.projection = true
    · simp only [Option.bind_some, Boundary.read, dite_eq_left ready, Process.result, Boundary.baseGraph_exact]
    · simp only [Option.bind_some, Boundary.read, dite_eq_right ready, Process.result]

private theorem certify_project {family : Family} (term : Term family e) :
    (certify term).map CheckedTerm.code = term.inferCode := by
  cases read : term.inferCode with
  | none =>
    unfold certify
    split
    · rfl
    · rename_i code accepted
      rw [read] at accepted
      cases accepted
  | some value => rw [certify_code read, Option.map_some]

theorem direct_infer (env : Environment Γ d) (sub : CubeSub d e) :
    source.direct.inferAt env sub = (source.boundary.lexical env sub).bind
      (fun fields => Boundary.readCode glue fields (base.context.rename source.line sub.lift)) := by
  rw [direct, OpenExpr.inferAt_unary]
  unfold OpenExpr.inferAt Expr.inferAt OpenRussellComposition.Source.lexical
  simp only [OpenExpr.instantiate, Expr.elaborate]
  cases capRead : (source.boundary.cap.instantiate env).elaborate sub with
  | none => rfl
  | some checkedCap =>
    cases sideRead : (source.boundary.sides.instantiate env).elaborate sub with
    | none => rfl
    | some checkedSides =>
      have present := checkedCap.accepted
      rw [Term.inferCode_exact] at present
      obtain ⟨cap, foundCap, capCode⟩ := Option.map_eq_some_iff.mp present
      simp only [Option.bind_eq_bind, Option.bind_some, foundCap, certify_project, Term.inferCode,
        checkedCap.accepted, Rows.inferCode_exact]
      cases foundSides : checkedSides.infer with
      | none => rfl
      | some sides =>
        simp only [Option.map_some, Option.bind_some]
        rw [← capCode]
        let line := base.context.rename source.line sub.lift
        let fields : Prepared glue.family e := ⟨cap, sides⟩
        change (if ready : (Boundary.raw glue fields line).check glue.codes.projection = true then
            some (glue.kernel.result (Boundary.raw glue fields line)
              (((Boundary.raw glue fields line).check_iff _).mp ready))
          else none).map glue.rule.code = Boundary.readCode glue fields line
        unfold Boundary.readCode
        split <;> rfl

theorem execute_direct (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute env sub).run = (source.direct.execution env sub).run := by
  rw [source.execute_lexical, Process.run_exact (source.direct.execution env sub),
    source.direct.execution_exact, source.direct_infer]
  cases source.boundary.lexical env sub with
  | none => rfl
  | some fields => exact (Boundary.readCode_sound glue fields (base.context.rename source.line sub.lift)).symm

theorem execute_accepted (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute env sub).run.isSome = true ↔ ∃ fields, source.boundary.lexical env sub = some fields ∧
      Boundary.Valid glue fields (base.context.rename source.line sub.lift) := by
  rw [source.execute_lexical]
  cases prepared : source.boundary.lexical env sub with
  | none => simp
  | some fields =>
    simp only [Option.bind_some, Option.some.injEq, exists_eq_left']
    unfold Boundary.read
    split
    · rename_i ready
      exact ⟨fun _ => (RawBox.check_iff _ _).mp ready, fun _ => rfl⟩
    · rename_i missing
      constructor
      · intro impossible
        cases impossible
      · exact fun ready => False.elim (missing ((RawBox.check_iff _ _).mpr ready))

theorem execute_pull (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f)
    {member : base.At e} (found : (source.execute env sub).run = some member) :
    (source.execute env (sub.thenDo probe)).run = some (base.restrict member probe) := by
  rw [source.execute_direct, Process.run_exact (source.direct.execution _ _),
    source.direct.execution_exact] at found ⊢
  obtain ⟨code, seen, same⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨nextCode, read, restricted⟩ := source.direct.inferAt_stable env sub probe seen
  rw [read, Option.map_some, restricted, same]

def reindex (sub : CubeSub d e) : Source glue Γ e :=
  ⟨base.context.rename source.line sub.lift, source.boundary.reindex sub⟩

theorem execute_reindex (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f) :
    ((source.reindex sub).execute (env.reindex sub) probe).run =
      (source.execute env (sub.thenDo probe)).run := by
  rw [execute_direct, execute_direct]
  exact source.direct.execution_reindex env sub probe

def quote : Source glue.quote (Γ.map FaithfulCodeQuotient.family) d :=
  ⟨FaithfulCodeQuotient.quote base.context source.line, source.boundary.quote⟩

theorem quote_direct :
    source.quote.direct = FaithfulCodeQuotient.quoteOpen source.direct := rfl

theorem execute_quote (env : Environment Γ d) (sub : CubeSub d e) :
    (source.quote.execute (FaithfulCodeQuotient.quoteEnvironment Γ env) sub).run =
      (source.execute env sub).run := by
  rw [source.quote.execute_direct, source.execute_direct, Process.run_exact, Process.run_exact,
    OpenExpr.execution_exact, OpenExpr.execution_exact, source.quote_direct, FaithfulCodeQuotient.quote_open_infer]
  exact Option.map_map _ _ _

theorem execute_normal (env : Environment Γ d) (sub : CubeSub d e) :
    let term := (FaithfulCodeQuotient.SourceQuotient.present source.direct).normalizeWithFusion
    (term.inferAt env sub).map (FaithfulCodeQuotient.family base).codes.denote =
      (source.execute env sub).run := by
  dsimp only
  rw [FaithfulCodeQuotient.SourceQuotient.normalizeWithFusion_inferAt,
    FaithfulCodeQuotient.SourceQuotient.inferAt_present, execute_direct, Process.run_exact,
    OpenExpr.execution_exact]
  exact Option.map_map _ _ _

end Source

/-- Both the line and the guarded boundary are independently checked
ordinary programs. A coded map interprets the line in the Glue context. -/
structure DynamicSource (glue : Presentation base) (lineFamily : Family) (Γ : List Family) (d : Nat) where
  contextMap : CodedMap lineFamily.codes.language base.context
  parameter : OpenExpr Γ lineFamily (d+1)
  boundary : OpenRussellComposition.Source Γ glue.family d

namespace DynamicSource

variable {glue : Presentation base} {lineFamily : Family} (source : DynamicSource glue lineFamily Γ d)

private def parameterGraph (checked : CheckedTerm lineFamily (e+1)) :
    Rooted (ValueAt (base.context.denote (source.contextMap.encode checked.code))) :=
  (graph checked).map fun actual =>
    ⟨source.contextMap.map.apply actual.val,
      (congrArg source.contextMap.map.apply actual.property).trans (source.contextMap.sound checked.code).symm⟩

private def resume (env : Environment Γ d) (sub : CubeSub d e)
    (line : base.context.Code (e+1)) (actual : ValueAt (base.context.denote line)) :
    Process.{0,0} (Option (base.At e)) :=
  (source.boundary.prepare env sub).checkedBind fun fields =>
    if accepted : (Boundary.raw glue fields line).check glue.codes.projection = true then
      .visit (Boundary.baseGraphOn glue fields line (((Boundary.raw glue fields line).check_iff _).mp accepted) actual)
        (fun result => .done (some result.val))
    else .done none

def execute (lineEnv : Environment Γ (d+1)) (env : Environment Γ d) (sub : CubeSub d e) :
    Process.{0,0} (Option (base.At e)) :=
  (source.parameter.process sub.lift (lineEnv.reindex sub.lift)).checkedBind fun checked =>
    .visit (source.parameterGraph checked) (source.resume env sub (source.contextMap.encode checked.code))

def lexical (lineEnv : Environment Γ (d+1)) (env : Environment Γ d) (sub : CubeSub d e) :
    Option (base.At e) :=
  (source.parameter.inferAt lineEnv sub.lift).bind fun code =>
    (source.boundary.lexical env sub).bind
      (fun fields => Boundary.read glue fields (source.contextMap.encode code))

def inferCode (lineEnv : Environment Γ (d+1)) (env : Environment Γ d) (sub : CubeSub d e) :
    Option (base.Code e) :=
  (source.parameter.inferAt lineEnv sub.lift).bind fun code =>
    (source.boundary.lexical env sub).bind
      (fun fields => Boundary.readCode glue fields (source.contextMap.encode code))

private theorem resume_exact (env : Environment Γ d) (sub : CubeSub d e)
    (line : base.context.Code (e+1)) (actual : ValueAt (base.context.denote line)) :
    (source.resume env sub line actual).result =
      (source.boundary.lexical env sub).bind (fun fields => Boundary.read glue fields line) := by
  rw [resume, Process.result_checkedBind]
  refine Eq.trans ?_ (Source.readRelated line (source.boundary.prepare_lexical env sub))
  cases (source.boundary.prepare env sub).result with
  | none => rfl
  | some fields =>
    by_cases accepted : (Boundary.raw glue fields line).check glue.codes.projection = true
    · simp only [Option.bind_some, Boundary.read, dite_eq_left accepted, Process.result]
      exact congrArg some (Boundary.baseGraphOn glue fields line _ actual).canonical.property
    · simp only [Option.bind_some, Boundary.read, dite_eq_right accepted, Process.result]

private theorem parameter_read (lineEnv : Environment Γ (d+1)) (sub : CubeSub d e) :
    ((source.parameter.process sub.lift (lineEnv.reindex sub.lift)).result.map
      (fun checked => lineFamily.codes.denote checked.code)) =
      (source.parameter.inferAt lineEnv sub.lift).map lineFamily.codes.denote := by
  rw [source.parameter.process_exact]
  simpa only [OpenExpr.inferAt, Expr.inferAt, Option.map_map, Function.comp_def] using
    related_members (source.parameter.evaluate_exact canonicalSchedule sub.lift
      (Environment.along_reindex lineEnv sub.lift))

theorem execute_exact (lineEnv : Environment Γ (d+1)) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute lineEnv env sub).run = source.lexical lineEnv env sub := by
  have observed := source.parameter_read lineEnv sub
  rw [Process.run_exact, execute, Process.result_checkedBind, lexical]
  cases scheduled : (source.parameter.process sub.lift (lineEnv.reindex sub.lift)).result with
  | none =>
    rw [scheduled] at observed
    cases found : source.parameter.inferAt lineEnv sub.lift
    · rfl
    · rw [found] at observed
      contradiction
  | some checked =>
    rw [scheduled] at observed
    cases found : source.parameter.inferAt lineEnv sub.lift with
    | none => rw [found] at observed; contradiction
    | some code =>
      rw [found, Option.map_some, Option.map_some] at observed
      have same := (source.contextMap.sound checked.code).trans
        ((congrArg source.contextMap.map.apply (Option.some.inj observed)).trans (source.contextMap.sound code).symm)
      change (source.resume env sub (source.contextMap.encode checked.code) (source.parameterGraph checked).canonical).result =
        (source.boundary.lexical env sub).bind (fun fields => Boundary.read glue fields (source.contextMap.encode code))
      rw [source.resume_exact]
      cases source.boundary.lexical env sub with
      | none => rfl
      | some fields => exact Boundary.read_recode glue fields _ same

theorem inferCode_exact (lineEnv : Environment Γ (d+1)) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.inferCode lineEnv env sub).map base.codes.denote = (source.execute lineEnv env sub).run := by
  rw [source.execute_exact, inferCode, lexical]
  cases source.parameter.inferAt lineEnv sub.lift with
  | none => rfl
  | some code =>
    cases source.boundary.lexical env sub with
    | none => rfl
    | some fields => exact Boundary.readCode_sound glue fields (source.contextMap.encode code)

theorem execute_accepted (lineEnv : Environment Γ (d+1)) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute lineEnv env sub).run.isSome = true ↔ ∃ code fields,
      source.parameter.inferAt lineEnv sub.lift = some code ∧
      source.boundary.lexical env sub = some fields ∧ Boundary.Valid glue fields (source.contextMap.encode code) := by
  rw [source.execute_exact, lexical]
  simp only [Option.isSome_iff_exists, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨value, code, read, fields, prepared, found⟩
    refine ⟨code, fields, read, prepared, ?_⟩
    unfold Boundary.read at found
    split at found
    · rename_i ready
      exact (RawBox.check_iff _ _).mp ready
    · contradiction
  · rintro ⟨code, fields, read, prepared, valid⟩
    refine ⟨Boundary.value glue fields (source.contextMap.encode code) valid, code, read, fields, prepared, ?_⟩
    unfold Boundary.read
    rw [dite_eq_left ((RawBox.check_iff _ _).mpr valid)]

theorem execute_pull (lineEnv : Environment Γ (d+1)) (env : Environment Γ d)
    (sub : CubeSub d e) (probe : CubeSub e f) {output : base.At e}
    (found : (source.execute lineEnv env sub).run = some output) :
    (source.execute lineEnv env (sub.thenDo probe)).run = some (base.restrict output probe) := by
  rw [source.execute_exact, lexical] at found ⊢
  obtain ⟨code, lineRead, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨fields, fieldsRead, found⟩ := Option.bind_eq_some_iff.mp found
  let line := source.contextMap.encode code
  change Boundary.read glue fields line = some output at found
  unfold Boundary.read at found
  by_cases accepted : (Boundary.raw glue fields line).check glue.codes.projection = true
  · rw [dite_eq_left accepted] at found
    let valid := ((Boundary.raw glue fields line).check_iff _).mp accepted
    have outputEq := Option.some.inj found
    obtain ⟨nextCode, later, lineMeaning⟩ := source.parameter.inferAt_stable lineEnv sub.lift probe.lift lineRead
    rw [CubeSub.lift_compose] at later
    let restrictedLine := base.context.rename line probe.lift
    have lineEq : base.context.denote restrictedLine = base.context.denote (source.contextMap.encode nextCode) := by
      rw [base.context.rename_denote, source.contextMap.sound, source.contextMap.sound]
      exact (source.contextMap.map.natural _ _).trans
        (congrArg source.contextMap.map.apply lineMeaning.symm)
    obtain ⟨fresh, seen, cover⟩ := source.boundary.lexical_pull_cover env sub probe fieldsRead valid
    let old := Boundary.checked glue fields line valid
    let restricted := (Boundary.raw glue fields line).reindex probe
    let checkedPull := restricted.certify glue.codes.projection
      ((restricted.check_iff _).mpr (valid.reindex probe))
    let ready := cover.valid checkedPull
    let new := Boundary.checked glue fresh restrictedLine ready
    have boxes : new.box = old.box.pull probe :=
      (cover.box_eq checkedPull new).symm.trans (old.reindex_box probe checkedPull)
    rw [later, Option.bind_some, seen, Option.bind_some, ← Boundary.read_recode glue fresh restrictedLine lineEq]
    unfold Boundary.read
    rw [dite_eq_left ((RawBox.check_iff _ _).mpr ready), ← outputEq]
    apply congrArg some
    rw [Boundary.value_is_unglue, Boundary.value_is_unglue]
    exact (congrArg glue.rule.value.apply (glue.family.type.kan.compose_equal boxes _ _)).trans
      ((congrArg glue.rule.value.apply (glue.family.type.kan.natural old.box old.allowed probe).symm).trans
        (glue.rule.value.natural _ _).symm)
  · rw [dite_eq_right accepted] at found
    contradiction

private theorem read_replacement (map : CodedMap lineFamily.codes.language base.context)
    {old next : Option (lineFamily.Code (e+1))}
    {left right : Option (Prepared glue.family e)}
    (lineEq : old.map lineFamily.codes.denote = next.map lineFamily.codes.denote)
    (bounds : Option.Rel Prepared.Same left right) :
    (old.bind (fun code => left.bind (fun fields => Boundary.read glue fields (map.encode code)))) =
      next.bind (fun code => right.bind (fun fields => Boundary.read glue fields (map.encode code))) := by
  cases old with
  | none =>
    cases next
    · rfl
    · contradiction
  | some code =>
    cases next with
    | none => contradiction
    | some fresh =>
      have same : base.context.denote (map.encode code) = base.context.denote (map.encode fresh) :=
        (map.sound code).trans
          ((congrArg map.map.apply (Option.some.inj lineEq)).trans (map.sound fresh).symm)
      change (left.bind (fun fields => Boundary.read glue fields (map.encode code))) =
        right.bind (fun fields => Boundary.read glue fields (map.encode fresh))
      refine (Source.readRelated (map.encode code) bounds).trans ?_
      cases right with
      | none => rfl
      | some fields => exact Boundary.read_recode glue fields _ same

private theorem prepared_related {first next : Term glue.family f}
    {sides newSides : Rows glue.family f} (capEq : Term.SemanticShape first next)
    (wallEq : Rows.SemanticShape sides newSides) :
    Option.Rel Prepared.Same
      (first.infer.bind fun cap => sides.infer.map fun rows => ⟨cap, rows⟩)
      (next.infer.bind fun cap => newSides.infer.map fun rows => ⟨cap, rows⟩) := by
  cases capRead : first.infer with
  | none =>
    cases nextRead : next.infer with
    | none => exact .none
    | some _ =>
      obtain ⟨_, impossible, _⟩ := capEq.replacement.2 nextRead
      rw [capRead] at impossible
      contradiction
  | some cap =>
    obtain ⟨replacement, nextRead, same⟩ := capEq.replacement.1 capRead
    rw [nextRead]
    cases wallRead : sides.infer with
    | none =>
      cases nextWall : newSides.infer with
      | none => exact .none
      | some _ =>
        obtain ⟨_, impossible, _⟩ := wallEq.replacement.2 nextWall
        rw [wallRead] at impossible
        contradiction
    | some wall =>
      obtain ⟨replacementWall, nextWall, compatible⟩ := wallEq.replacement.1 wallRead
      rw [nextWall]
      exact .some ⟨same.symm, compatible.symm⟩

def reindex (sub : CubeSub d e) : DynamicSource glue lineFamily Γ e :=
  ⟨source.contextMap, source.parameter.reindex sub.lift, source.boundary.reindex sub⟩

theorem execute_reindex (lineEnv : Environment Γ (d+1)) (env : Environment Γ d)
    (sub : CubeSub d e) (probe : CubeSub e f) :
    ((source.reindex sub).execute (lineEnv.reindex sub.lift) (env.reindex sub) probe).run =
      (source.execute lineEnv env (sub.thenDo probe)).run := by
  rw [(source.reindex sub).execute_exact, source.execute_exact, lexical, lexical]
  have lines := source.parameter.execution_reindex lineEnv sub.lift probe.lift
  rw [Process.run_exact, Process.run_exact, OpenExpr.execution_exact, OpenExpr.execution_exact, CubeSub.lift_compose] at lines
  have bounds : Option.Rel Prepared.Same ((source.boundary.reindex sub).lexical (env.reindex sub) probe)
      (source.boundary.lexical env (sub.thenDo probe)) := by
    unfold OpenRussellComposition.Source.lexical OpenRussellComposition.Source.reindex
    have along : Environment.Along env (env.reindex sub) sub := Environment.along_reindex env sub
    exact related_bind (source.boundary.cap.instantiate_after_reindex probe along) _ _ (fun cap =>
      related_bind (source.boundary.sides.instantiate_after_reindex probe along) _ _ (fun sides =>
        prepared_related cap sides))
  exact read_replacement source.contextMap lines bounds

private theorem normalization_shape {first next : OpenExpr Γ lineFamily (d+1)}
    (moves : ComputationsWithFusion first next) : first.Same next := by
  induction moves with
  | refl term => exact OpenExpr.Same.refl term
  | more move _ tail => exact (ComputationWithFusion.sound move).trans tail

def normalizeOperands : DynamicSource glue lineFamily Γ d :=
  ⟨source.contextMap, source.parameter.normalizeWithFusion.normal, source.boundary.normalizeOperands⟩

theorem execute_normalize (lineEnv : Environment Γ (d+1)) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.normalizeOperands.execute lineEnv env sub).run = (source.execute lineEnv env sub).run := by
  rw [source.normalizeOperands.execute_exact, source.execute_exact, lexical, lexical]
  have lines : (source.parameter.inferAt lineEnv sub.lift).map lineFamily.codes.denote =
      (source.normalizeOperands.parameter.inferAt lineEnv sub.lift).map lineFamily.codes.denote := by
    simpa only [OpenExpr.inferAt, Expr.inferAt, Option.map_map, Function.comp_def, normalizeOperands] using
      related_members (normalization_shape source.parameter.normalizeWithFusion.path lineEnv sub.lift)
  exact (read_replacement source.contextMap lines (source.boundary.lexical_normalize env sub)).symm

end DynamicSource

namespace MovingExample

open MovingFaceGlueInference (stage inner interval data part faceTest facePresentation inverse
  glueCodes glueKernel baseFamily TableCode)
open VertexLabelKernel (Vertex)

private noncomputable abbrev geometry : Geometry baseFamily where
  face := inner
  part := part
  forward := data.forward
  over := data.over
  test := faceTest
  presented := facePresentation

private noncomputable abbrev presentation : Presentation baseFamily where
  geometry := geometry
  extension := ProperFaceGlueKernel.fibreExtension inverse baseFamily.type.kan
  formation := .given _
  codes := glueCodes
  kernel := glueKernel
  unglueCode := id
  unglue_sound _ := rfl

private def squareLine : Dimension 2 := .meet (.literal 0 true) (.literal 1 true)
private def cap : TableCode 1 := (.bottom, fun _ => false)
private def wall : TableCode 2 := (squareLine, fun v => v 0)

private noncomputable def env : Environment [presentation.family] 1 :=
  Environment.extend (Γ := []) (fun {_} name => nomatch name)
    (.ordinary (.given cap) : Expr presentation.family 1)

private noncomputable def source : Source presentation [presentation.family] 1 :=
  ⟨squareLine, ⟨.cut (.var .here) (.var .here),
    .cons (.literal 0 true) (.closed (.ordinary (.given wall))) .nil⟩⟩

private noncomputable def broken : Source presentation [presentation.family] 1 :=
  ⟨squareLine, ⟨source.boundary.cap,
    .cons (.literal 0 true) (.closed (.ordinary (.given (squareLine, fun _ => true)))) .nil⟩⟩

private def high : CubeSub 1 0 := fun _ => .top
private def low : CubeSub 1 0 := fun _ => .bottom
private def reverse : CubeSub 1 1 := fun name => .literal name false

theorem on_inner_face :
    (source.execute env high).run = some (baseFamily.codes.denote (.top, fun _ => true)) := by
  rw [source.execute_direct, Process.run_exact, OpenExpr.execution_exact]
  change some (baseFamily.codes.denote _) = some (baseFamily.codes.denote _)
  apply congrArg some
  exact (baseFamily.codes.equal_iff _ _).mp (by rfl)

theorem outside_inner_face :
    (source.execute env low).run = some (baseFamily.codes.denote (.bottom, fun _ => false)) := by
  rw [source.execute_direct, Process.run_exact, OpenExpr.execution_exact]
  change some (baseFamily.codes.denote _) = some (baseFamily.codes.denote _)
  apply congrArg some
  exact (baseFamily.codes.equal_iff _ _).mp (by rfl)

theorem signed_reversal :
    ((source.reindex reverse).execute (env.reindex reverse) high).run =
      some (baseFamily.codes.denote (.bottom, fun _ => false)) := by
  rw [source.execute_reindex, show reverse.thenDo high = low from rfl]
  exact outside_inner_face

theorem incompatible_lower_rejected : (broken.execute env high).run = none := by
  rw [broken.execute_direct, Process.run_exact, OpenExpr.execution_exact]
  rfl

private noncomputable def lineEnv : Environment [presentation.family] 2 :=
  Environment.extend (Γ := []) (fun {_} name => nomatch name)
    (.ordinary (.given wall) : Expr presentation.family 2)

private noncomputable def computed : DynamicSource presentation presentation.family [presentation.family] 1 :=
  ⟨presentation.codes.projection, .cut (.var .here) (.var .here), source.boundary⟩

private noncomputable def wrongLine : Environment [presentation.family] 2 :=
  Environment.extend (Γ := []) (fun {_} name => nomatch name)
    (.ordinary (.given (.bottom, fun _ => false)) : Expr presentation.family 2)

/-- Two ordinary cuts independently supply the context line and the
cap, while the guard makes the upper Glue face proper on the exterior. -/
theorem computed_on_inner_face :
    (computed.execute lineEnv env high).run = some (baseFamily.codes.denote (.top, fun _ => true)) := by
  rw [← computed.inferCode_exact]
  change some (baseFamily.codes.denote _) = some (baseFamily.codes.denote _)
  apply congrArg some
  exact (baseFamily.codes.equal_iff _ _).mp (by rfl)

theorem computed_off_inner_face :
    (computed.execute lineEnv env low).run = some (baseFamily.codes.denote (.bottom, fun _ => false)) := by
  rw [← computed.inferCode_exact]
  change some (baseFamily.codes.denote _) = some (baseFamily.codes.denote _)
  apply congrArg some
  exact (baseFamily.codes.equal_iff _ _).mp (by rfl)

theorem computed_reversal :
    ((computed.reindex reverse).execute (lineEnv.reindex reverse.lift) (env.reindex reverse) high).run =
      some (baseFamily.codes.denote (.bottom, fun _ => false)) := by
  rw [computed.execute_reindex, show reverse.thenDo high = low from rfl]
  exact computed_off_inner_face

theorem computed_wrong_line_rejected : (computed.execute wrongLine env high).run = none := by
  rw [computed.execute_exact]
  rfl

end MovingExample

end NatCubical.Glue.Sections.OpenGlueComposition
