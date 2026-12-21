import CubicalCheckedPathComposition
import CubicalOpenNativeFilling
import CubicalFaithfulQuotientPath
import CubicalVertexLabelPathKernel

namespace NatCubical.Glue.Sections.OpenPathComposition

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language RawBox Row)
open ComposedKanInference (Family Binary Rows PathPresentation Term)
open ComposedKanInference.NestedSystems (CheckedTerm Expr certify)
open ComposedKanInference.NestedSystems.OpenPrograms (Environment OpenExpr certify_code)
open OpenRussellComposition (Prepared)
open ReadyCuts (Process Rooted)

variable {parameters : Language} {ambient : Family} {Γ : List Family} {d e f : Nat}

/-- A position language reifies signed dimensions with semantic
restriction and supplies their native meaning to the ordinary binary rule. -/
structure SignedRule (path : PathPresentation parameters ambient) where
  positions : Family
  code : {d : Nat} → Dimension d → positions.Code d
  rename : ∀ {d e} (r : Dimension d) (sub : CubeSub d e),
    positions.codes.denote (positions.codes.rename (code r) sub) =
      positions.codes.denote (code (r.subst sub))
  application : Binary path.pathFamily positions ambient
  total : ∀ {d} (p : path.pathFamily.At d) (q : positions.At d), application.valid p q
  native : ∀ {d} (p : path.pathFamily.At d) (r : Dimension d),
    application.evaluate p (positions.codes.denote (code r)) (total p _) = p.2.evaluate r

namespace SignedRule

def quote {path : PathPresentation parameters ambient} (signed : SignedRule path) :
    SignedRule (FaithfulCodeQuotient.pathPresentation path) where
  positions := FaithfulCodeQuotient.family signed.positions
  code r := FaithfulCodeQuotient.quote signed.positions.codes.language (signed.code r)
  rename r sub := signed.rename r sub
  application := FaithfulCodeQuotient.binary signed.application
  total := signed.total
  native := signed.native

end SignedRule

namespace Boundary

variable (path : PathPresentation parameters ambient)
  (fields : Prepared path.pathFamily d) (base : parameters.Code (d+1))

abbrev raw := fields.rawFor base
abbrev Valid := (raw path fields base).Valid path.paths.projection

def checked (ready : Valid path fields base) :
    RawBox.Checked path.paths.projection (raw path fields base) :=
  OpenNativeFilling.certify fields base ready

abbrev model : CheckedPathComposition.Interpretation path.paths.projection path.line
    (Map.identityMap parameters.family) :=
  FamilyMap.identityFamily path.pathFamily.type.family.projection

def value (ready : Valid path fields base) (r : Dimension d) : ambient.At d :=
  (CheckedPathComposition.result (model path) (checked path fields base ready) ambient.type.kan r).val

def graph (ready : Valid path fields base) (r : Dimension d) :
    Rooted (CheckedPathComposition.Applied
      (data := path.line) (CheckedPathComposition.interpretedBox (model path) (checked path fields base ready)).upper r) :=
  CheckedPathComposition.compile (model path) (checked path fields base ready) ambient.type.kan r

theorem graph_exact (ready : Valid path fields base) (r : Dimension d) :
    (graph path fields base ready r).canonical.val = value path fields base ready r :=
  congrArg Subtype.val (CheckedPathComposition.compile_canonical (model path)
    (checked path fields base ready) ambient.type.kan r)

theorem chosen (ready : Valid path fields base) (r : Dimension d) :
    value path fields base ready r =
      (path.pathFamily.type.kan.compose (checked path fields base ready).box
        (checked path fields base ready).allowed).2.evaluate r := by
  exact congrArg (fun member : path.pathFamily.At d => member.2.evaluate r)
    (path.pathFamily.type.kan.compose_equal
      (FamilyMap.mapBox_identity (checked path fields base ready).box) _ _)

theorem on_wall (ready : Valid path fields base) (r : Dimension d)
    (row : Row path.paths.language d) (listed : row ∈ (raw path fields base).rows)
    (sub : CubeSub d e) (active : (Extent.formula row.guard).holds sub) :
    ambient.restrict (value path fields base ready r) sub =
      (path.pathFamily.restrict (path.pathFamily.restrict (path.paths.denote row.line) sub.lift)
        (CubeSub.close true)).2.evaluate (r.subst sub) := by
  exact CheckedPathComposition.result_onRow (model path) (checked path fields base ready)
    ambient.type.kan r row listed sub active

theorem at_endpoint (ready : Valid path fields base) (side : Bool) :
    value path fields base ready (if side then .top else .bottom) =
      (path.line.endpoint side).apply (CheckedPathComposition.interpretedBox
        (model path) (checked path fields base ready)).upper :=
  CheckedPathComposition.result_endpoint (model path) (checked path fields base ready) ambient.type.kan side

theorem application_at (ready : Valid path fields base) (r : Dimension d) :
    ambient.type.family.projection.apply (value path fields base ready r) =
      ambient.context.family.restrict (path.line.line
        (CheckedPathComposition.interpretedBox (model path) (checked path fields base ready)).upper)
        (FibreAxes.specialize r) :=
  (CheckedPathComposition.result (model path) (checked path fields base ready) ambient.type.kan r).property

def read (r : Dimension d) : Option (ambient.At d) :=
  if ready : (raw path fields base).check path.paths.projection = true then
    some (value path fields base (((raw path fields base).check_iff _).mp ready) r)
  else none

theorem read_congr {first next : Prepared path.pathFamily d} (same : first.Same next) (r : Dimension d) :
    read path first base r = read path next base r := by
  unfold read
  by_cases ready : (raw path first base).check path.paths.projection = true
  · let original := checked path first base (((raw path first base).check_iff _).mp ready)
    let cover := same.coverFor original
    have accepted : (raw path next base).check path.paths.projection = true :=
      (cover.check_eq _).symm.trans ready
    let replacement := checked path next base (((raw path next base).check_iff _).mp accepted)
    rw [dite_eq_left ready, dite_eq_left accepted]
    apply congrArg some
    rw [chosen, chosen]
    exact congrArg (fun member : path.pathFamily.At d => member.2.evaluate r)
      (path.pathFamily.type.kan.compose_equal (cover.box_eq original replacement) _ _)
  · have missing : ¬ (raw path next base).check path.paths.projection = true := by
      intro accepted
      let replacement := checked path next base (((raw path next base).check_iff _).mp accepted)
      exact ready ((same.symm.coverFor replacement).check_eq _ ▸ accepted)
    rw [dite_eq_right ready, dite_eq_right missing]

variable {path}

private def positionInput (signed : SignedRule path) (r : Dimension d) (sub : CubeSub d e) :
    signed.positions.Code e := signed.positions.codes.rename (signed.code r) sub

def readCode (signed : SignedRule path) (r : Dimension e) (sub : CubeSub e d) :
    Option (ambient.Code d) :=
  if ready : (raw path fields base).check path.paths.projection = true then
    let value := path.kernel.result (raw path fields base) (((raw path fields base).check_iff _).mp ready)
    let argument := positionInput signed r sub
    some (signed.application.code value argument (signed.total _ _))
  else none

theorem readCode_sound (signed : SignedRule path) (r : Dimension e) (sub : CubeSub e d) :
    (readCode fields base signed r sub).map ambient.codes.denote =
      read path fields base (r.subst sub) := by
  unfold readCode read
  split
  · rename_i ready
    let rawBox := raw path fields base
    let valid := (rawBox.check_iff _).mp ready
    let plain := rawBox.certify path.paths.projection ready
    let staged := checked path fields base valid
    have boxEq := (CheckedBoxComparison.compare_iff_box plain staged).mp
      ((CheckedBoxComparison.compare_iff_box plain plain).mpr rfl)
    have comp := (path.kernel.result_exact rawBox valid).trans
      (path.pathFamily.type.kan.compose_equal boxEq plain.allowed staged.allowed)
    apply congrArg some
    refine (signed.application.sound _ _ (signed.total _ _)).trans ?_
    change signed.application.evaluate (path.paths.denote (path.kernel.result rawBox valid))
      (signed.positions.codes.denote (positionInput signed r sub)) (signed.total _ _) = _
    rw [show signed.positions.codes.denote (positionInput signed r sub) =
      signed.positions.codes.denote (signed.code (r.subst sub)) from signed.rename r sub, signed.native,
      comp, chosen]
  · rfl

/-- The staged value can be reused by an ordinary cut with the
computed result's exact registered code. -/
def appliedField (signed : SignedRule path) (r : Dimension e) (sub : CubeSub e d)
    (ready : Valid path fields base) : ambient.Field d :=
  let rawBox := raw path fields base
  let code := signed.application.code (path.kernel.result rawBox ready) (positionInput signed r sub) (signed.total _ _)
  let same : ambient.codes.denote code = value path fields base ready (r.subst sub) := by
    have accepted := (rawBox.check_iff path.paths.projection).mpr ready
    have found := readCode_sound fields base signed r sub
    unfold readCode read at found
    rw [dite_eq_left accepted, dite_eq_left accepted, Option.map_some] at found
    exact Option.some.inj found
  ⟨code, .ready ((graph path fields base ready (r.subst sub)).certified.map fun actual =>
    ⟨actual.val.val, (congrArg Subtype.val actual.property).trans
      ((graph_exact path fields base ready (r.subst sub)).trans same.symm)⟩)⟩

end Boundary

structure Source (path : PathPresentation parameters ambient) (Γ : List Family) (d : Nat) where
  base : parameters.Code (d+1)
  fields : OpenRussellComposition.Source Γ path.pathFamily d
  position : Dimension d

namespace Source

variable {path : PathPresentation parameters ambient} (source : Source path Γ d)

def composeExpr : OpenExpr Γ path.pathFamily d :=
  .compose source.base source.fields.cap source.fields.sides

def direct (signed : SignedRule path) : OpenExpr Γ ambient d :=
  .binary signed.application source.composeExpr
    (.closed (.ordinary (.given (signed.code source.position))))

def execute (env : Environment Γ d) (sub : CubeSub d e) :
    Process.{0,0} (Option (ambient.At e)) :=
  let base := parameters.rename source.base sub.lift
  (source.fields.prepare env sub).checkedBind fun fields =>
    if ready : (Boundary.raw path fields base).check path.paths.projection = true then
      .visit (Boundary.graph path fields base (((Boundary.raw path fields base).check_iff _).mp ready)
        (source.position.subst sub)) (fun actual => .done (some actual.val))
    else .done none

private theorem readRelated (base : parameters.Code (e+1)) (r : Dimension e)
    {first next : Option (Prepared path.pathFamily e)} (same : Option.Rel Prepared.Same first next) :
    first.bind (fun fields => Boundary.read path fields base r) =
      next.bind (fun fields => Boundary.read path fields base r) := by
  cases same with
  | none => rfl
  | some related => exact Boundary.read_congr path base related r

theorem execute_lexical (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute env sub).run =
      (source.fields.lexical env sub).bind (fun fields =>
        Boundary.read path fields (parameters.rename source.base sub.lift) (source.position.subst sub)) := by
  rw [Process.run_exact, execute, Process.result_checkedBind]
  refine Eq.trans ?_ (readRelated _ _ (source.fields.prepare_lexical env sub))
  cases prepared : (source.fields.prepare env sub).result with
  | none => rfl
  | some fields =>
    by_cases ready : (Boundary.raw path fields (parameters.rename source.base sub.lift)).check path.paths.projection = true
    · simp only [Option.bind_some, Boundary.read, dite_eq_left ready, Process.result, Boundary.graph_exact]
    · simp only [Option.bind_some, Boundary.read, dite_eq_right ready, Process.result]

private theorem certify_empty {family : Family} (term : Term family e) (rejected : term.inferCode = none) :
    certify term = none := by
  unfold certify
  split
  · rfl
  · rename_i code accepted
    rw [rejected] at accepted
    cases accepted

private theorem certify_project {family : Family} (term : Term family e) :
    (certify term).map CheckedTerm.code = term.inferCode := by
  cases read : term.inferCode with
  | none => rw [certify_empty term read]; rfl
  | some value => rw [certify_code read, Option.map_some]

private theorem inferAt_binary (signed : SignedRule path) (p : OpenExpr Γ path.pathFamily d)
    (r : Dimension d) (env : Environment Γ d) (sub : CubeSub d e) :
    (OpenExpr.binary signed.application p (.closed (.ordinary (.given (signed.code r))))).inferAt env sub =
      (p.inferAt env sub).map (fun first =>
        signed.application.code first (Boundary.positionInput signed r sub) (signed.total _ _)) := by
  unfold OpenExpr.inferAt Expr.inferAt
  simp only [OpenExpr.instantiate, Expr.elaborate]
  cases read : (p.instantiate env).elaborate sub with
  | none => rfl
  | some checkedPath =>
    let position := Boundary.positionInput signed r sub
    change ((certify (.given (family := signed.positions) position)).bind
        (fun arg => certify (.binary signed.application checkedPath.program arg.program))).map CheckedTerm.code =
      some (signed.application.code checkedPath.code position (signed.total _ _))
    rw [certify_code (show (Term.given (family := signed.positions) position).inferCode = some position from rfl)]
    simp only [Option.bind_some, certify_project, Term.inferCode, checkedPath.accepted, Option.bind_eq_bind]
    have accepts := (signed.application.check_iff checkedPath.code position).mpr (signed.total _ _)
    rw [dite_eq_left accepts]

theorem direct_infer (signed : SignedRule path) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.direct signed).inferAt env sub =
      (source.fields.lexical env sub).bind (fun fields =>
        Boundary.readCode fields (parameters.rename source.base sub.lift) signed source.position sub) := by
  rw [direct, inferAt_binary]
  unfold composeExpr OpenExpr.inferAt Expr.inferAt OpenRussellComposition.Source.lexical
  simp only [OpenExpr.instantiate, Expr.elaborate]
  cases capRead : (source.fields.cap.instantiate env).elaborate sub with
  | none => rfl
  | some checkedCap =>
    cases sidesRead : (source.fields.sides.instantiate env).elaborate sub with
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
        let base := parameters.rename source.base sub.lift
        let fields : Prepared path.pathFamily e := ⟨cap, sides⟩
        change (if ready : (Boundary.raw path fields base).check path.paths.projection = true then
            some (path.kernel.result (Boundary.raw path fields base)
                (((Boundary.raw path fields base).check_iff _).mp ready))
          else none).map _ = Boundary.readCode fields base signed source.position sub
        unfold Boundary.readCode
        split <;> rfl

theorem execute_direct (signed : SignedRule path) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute env sub).run = ((source.direct signed).execution env sub).run := by
  rw [source.execute_lexical, Process.run_exact ((source.direct signed).execution env sub),
    (source.direct signed).execution_exact, source.direct_infer]
  cases source.fields.lexical env sub with
  | none => rfl
  | some fields => exact (Boundary.readCode_sound fields (parameters.rename source.base sub.lift)
      signed source.position sub).symm

theorem execute_accepted (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute env sub).run.isSome = true ↔
      ∃ fields, source.fields.lexical env sub = some fields ∧
        Boundary.Valid path fields (parameters.rename source.base sub.lift) := by
  rw [source.execute_lexical]
  cases prepared : source.fields.lexical env sub with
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

theorem execute_pull (signed : SignedRule path) (env : Environment Γ d) (sub : CubeSub d e)
    (probe : CubeSub e f) {member : ambient.At e} (found : (source.execute env sub).run = some member) :
    (source.execute env (sub.thenDo probe)).run = some (ambient.restrict member probe) := by
  rw [source.execute_direct signed, Process.run_exact ((source.direct signed).execution _ _),
    (source.direct signed).execution_exact] at found ⊢
  obtain ⟨code, seen, same⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨nextCode, read, restricted⟩ := (source.direct signed).inferAt_stable env sub probe seen
  rw [read, Option.map_some, restricted, same]

private theorem execute_reads_path (signed : SignedRule path) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute env sub).run =
      ((source.composeExpr.inferAt env sub).map path.paths.denote).map
        (fun member => member.2.evaluate (source.position.subst sub)) := by
  rw [source.execute_direct signed, Process.run_exact, OpenExpr.execution_exact, direct, inferAt_binary]
  cases source.composeExpr.inferAt env sub with
  | none => rfl
  | some code =>
    apply congrArg some
    exact (signed.application.sound _ _ (signed.total _ _)).trans
      (by
        change signed.application.evaluate (path.paths.denote code)
          (signed.positions.codes.denote (Boundary.positionInput signed source.position sub)) (signed.total _ _) = _
        rw [show signed.positions.codes.denote (Boundary.positionInput signed source.position sub) =
          signed.positions.codes.denote (signed.code (source.position.subst sub)) from signed.rename _ _, signed.native])

def reindex (sub : CubeSub d e) : Source path Γ e :=
  ⟨parameters.rename source.base sub.lift, source.fields.reindex sub, source.position.subst sub⟩

theorem execute_reindex (signed : SignedRule path) (env : Environment Γ d) (sub : CubeSub d e)
    (probe : CubeSub e f) :
    ((source.reindex sub).execute (env.reindex sub) probe).run =
      (source.execute env (sub.thenDo probe)).run := by
  rw [(source.reindex sub).execute_reads_path signed, source.execute_reads_path signed]
  have pathRead := source.composeExpr.execution_reindex env sub probe
  rw [Process.run_exact, Process.run_exact, OpenExpr.execution_exact, OpenExpr.execution_exact] at pathRead
  change (((source.composeExpr.reindex sub).inferAt (env.reindex sub) probe).map path.paths.denote).map
    (fun member => member.2.evaluate ((source.position.subst sub).subst probe)) = _
  rw [Dimension.subst_compose, pathRead]

def quote : Source (FaithfulCodeQuotient.pathPresentation path) (Γ.map FaithfulCodeQuotient.family) d :=
  ⟨FaithfulCodeQuotient.quote parameters source.base, source.fields.quote, source.position⟩

theorem quote_direct (signed : SignedRule path) :
    source.quote.direct signed.quote = FaithfulCodeQuotient.quoteOpen (source.direct signed) := rfl

theorem execute_quote (signed : SignedRule path) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.quote.execute (FaithfulCodeQuotient.quoteEnvironment Γ env) sub).run =
      (source.execute env sub).run := by
  rw [source.quote.execute_direct signed.quote, source.execute_direct signed, Process.run_exact, Process.run_exact,
    OpenExpr.execution_exact, OpenExpr.execution_exact, source.quote_direct,
    FaithfulCodeQuotient.quote_open_infer]
  exact Option.map_map _ _ _

theorem execute_normal (signed : SignedRule path) (env : Environment Γ d) (sub : CubeSub d e) :
    let term := (FaithfulCodeQuotient.SourceQuotient.present (source.direct signed)).normalizeWithFusion
    (term.inferAt env sub).map (FaithfulCodeQuotient.family ambient).codes.denote =
      (source.execute env sub).run := by
  dsimp only
  rw [FaithfulCodeQuotient.SourceQuotient.normalizeWithFusion_inferAt,
    FaithfulCodeQuotient.SourceQuotient.inferAt_present, execute_direct _ signed, Process.run_exact,
    OpenExpr.execution_exact]
  exact Option.map_map _ _ _

end Source

namespace VertexExample

open VertexLabelKernel (Vertex language evaluate evaluate_subst)
open VertexLabelPathKernel (pairLine pathCodes pathKernel tailFamily positionsFamily applyRule applyRule_signed uniqueMember)

private abbrev Grade : Bool → Type
  | false => Fin 1
  | true => Fin 2

private instance (grade : Bool) : DecidableEq (Grade grade) := by
  cases grade <;> (unfold Grade; infer_instance)

private def fallback : (grade : Bool) → Grade grade
  | false => 0
  | true => 0

private def label : Bool → Sigma Grade
  | false => ⟨false, 0⟩
  | true => ⟨true, 1⟩

private abbrev endpoints := language (Sigma Grade × Sigma Grade)
private noncomputable abbrev target := tailFamily fallback

private noncomputable abbrev path : PathPresentation endpoints target where
  line := pairLine Grade
  paths := pathCodes endpoints (pairLine Grade) fallback
  kernel := pathKernel endpoints (pairLine Grade) fallback
  lineCode base := ((pairLine Grade).line (endpoints.denote base)).2
  line_sound _ := rfl
  endpointCode side base vertex := if side then (base vertex).2 else (base vertex).1
  endpoint_sound side _ := by cases side <;> rfl
  abstraction base _ _ := base
  abstraction_sound base _ ready := congrArg (fun member => (⟨endpoints.denote base, member⟩ : (pairLine Grade).displayed.total.At _))
    (uniqueMember (pairLine Grade) (endpoints.denote base) ready.member)
  application base r vertex := if evaluate vertex r then (base vertex).2 else (base vertex).1
  application_sound base r := applyRule_signed endpoints (pairLine Grade) fallback (pathCodes endpoints
    (pairLine Grade) fallback |>.denote base) r

private noncomputable def signed : SignedRule path where
  positions := positionsFamily
  code r vertex := evaluate vertex r
  rename r sub := by
    apply congrArg (fun (table : Vertex _ → Bool) => (⟨(), table⟩ : positionsFamily.At _))
    funext v
    exact (evaluate_subst r sub v).symm
  application := applyRule endpoints (pairLine Grade) fallback
  total _ _ := True.intro
  native := applyRule_signed endpoints (pairLine Grade) fallback

private def constantBoundary : Vertex d → Sigma Grade × Sigma Grade :=
  fun _ => (label false, label false)

private def movingBoundary : Vertex 2 → Sigma Grade × Sigma Grade :=
  fun v => (label false, label (v 0))

private noncomputable def env : Environment [path.pathFamily] 1 :=
  Environment.extend (Γ := []) (fun {_} name => nomatch name)
    (.ordinary (.given constantBoundary) : Expr path.pathFamily 1)

private noncomputable def source : Source path [path.pathFamily] 1 :=
  ⟨movingBoundary, ⟨.cut (.var .here) (.var .here),
    .cons (.literal 0 true) (.closed (.ordinary (.given movingBoundary))) .nil⟩, .literal 0 true⟩

private def high : CubeSub 1 0 := fun _ => .top
private def low : CubeSub 1 0 := fun _ => .bottom
private def reverse : CubeSub 1 1 := fun name => .literal name false

theorem moving_upper :
    (source.execute env high).run = some (target.codes.denote (fun _ => label true)) := by
  rw [source.execute_direct signed, Process.run_exact, OpenExpr.execution_exact]
  rfl

theorem lower_endpoint :
    (source.execute env low).run = some (target.codes.denote (fun _ => label false)) := by
  rw [source.execute_direct signed, Process.run_exact, OpenExpr.execution_exact]
  rfl

/-- One actual nonconstant position computes different dependent
grades within a single output cube. -/
theorem varying_grade :
    (source.execute env CubeSub.identity).run = some (target.codes.denote (fun v => label (v 0))) := by
  rw [source.execute_direct signed, Process.run_exact, OpenExpr.execution_exact]
  change some (target.codes.denote _) = some (target.codes.denote _)
  apply congrArg (fun table => some (target.codes.denote table))
  funext v
  cases coordinate : v 0
  · have full : v = fun _ => false := funext (fun i => Fin.cases coordinate (fun impossible => impossible.elim0) i)
    rw [full]
    rfl
  · have full : v = fun _ => true := funext (fun i => Fin.cases coordinate (fun impossible => impossible.elim0) i)
    rw [full]
    rfl

theorem reversed_signed :
    ((source.reindex reverse).execute (env.reindex reverse) high).run =
      some (target.codes.denote (fun _ => label false)) := by
  rw [source.execute_reindex signed, show reverse.thenDo high = low from rfl]
  exact lower_endpoint

end VertexExample

end NatCubical.Glue.Sections.OpenPathComposition
