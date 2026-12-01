import CubicalCheckedPiComposition
import CubicalOpenNativeFilling
import CubicalFaithfulQuotientPi

namespace NatCubical.Glue.Sections.OpenPiComposition

open BoundSides (CubeSub)
open ComposedKanInference (Family PiPresentation Term Rows)
open ComposedKanInference.NestedSystems (CheckedTerm Expr certify related_bind)
open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr Environment canonicalSchedule certify_code)
open AnnotatedJudgementCheck (RawBox)
open RecursiveKanJudgements (Codes)
open ReadyCuts (Process Rooted)
open JudgementCompiler (ValueAt)
open OpenRussellComposition (Prepared)

variable {domain : Family} {Γ : List Family} {d e f : Nat}

/-- The registered product and domain already have precisely the
actual types of the native checked procedure. -/
def canonicalModel (product : PiPresentation domain) :
    CheckedPiComposition.Model product.functions.projection domain.codes.projection
      domain.type.family.projection product.codomain.family.projection :=
  ⟨Map.identityMap domain.context.family,
    FamilyMap.identityFamily product.functionFamily.type.family.projection,
    FamilyMap.identityFamily domain.type.family.projection⟩

structure Fields (product : PiPresentation domain) (d : Nat) where
  boundary : Prepared product.functionFamily d
  argument : domain.Field d

namespace Fields

variable {product : PiPresentation domain} (fields : Fields product d) (base : domain.context.Code (d+1))

abbrev raw : RawBox product.functions.language domain.context d := fields.boundary.rawFor base

def check : Bool :=
  (fields.raw base).check product.functions.projection &&
    CheckedPiComposition.upperCheck domain.codes.projection (fields.raw base) fields.argument.code

theorem check_iff : fields.check base = true ↔
    (fields.raw base).Valid product.functions.projection ∧
      CheckedPiComposition.upperCheck domain.codes.projection (fields.raw base) fields.argument.code = true := by
  rw [check, Bool.and_eq_true, RawBox.check_iff]

def input (ready : fields.check base = true) :
    CheckedPiComposition.Input product.functions.projection domain.codes.projection
      (fields.raw base) fields.argument.code :=
  let valid := (fields.check_iff base).mp ready
  ⟨(fields.raw base).certifyWith product.functions.projection
    (((fields.raw base).check_iff _).mpr valid.1) fields.boundary.cap.derive fields.boundary.sides.derive, valid.2⟩

noncomputable def value (ready : fields.check base = true) : product.resultFamily.At d :=
  (fields.input base ready).result (canonicalModel product) domain.type.kan product.codomain.kan

/-- The backwards filler consumes the upper argument's own checked
graph, rather than a new leaf with the same argument code. -/
def argumentLineGraph (ready : fields.check base = true) :
    Rooted (ValueAt (family := domain.type.family.total)
      ((fields.input base ready).backwardLine (canonicalModel product) domain.type.kan)) :=
  let input := fields.input base ready
  let model := canonicalModel product
  fields.argument.derive.compile.map (fun arg =>
    ⟨DependentProduct.argumentLine domain.type.kan (input.functionBox model) arg.val
      ((congrArg domain.type.family.projection.apply arg.property).trans (input.argument_at model)),
      by obtain ⟨_, rfl⟩ := arg; rfl⟩)

def codomainGraph (ready : fields.check base = true) :
    Rooted {box : Box product.codomain.family.projection d //
      box = (fields.input base ready).evaluatedBox (canonicalModel product) domain.type.kan} :=
  let input := fields.input base ready
  let model := canonicalModel product
  (input.functionGraph model).map₂ (fields.argumentLineGraph base ready) fun fn line =>
    ⟨DependentProduct.evaluateBox fn.val line.val
      ((congrArg domain.type.family.projection.apply line.property).trans
        ((domain.type.kan.lineBackwardFill_at _ _ (input.argument_at model)).trans
          (congrArg Box.parameter fn.property).symm)), by
      obtain ⟨_, rfl⟩ := fn
      obtain ⟨_, rfl⟩ := line
      rfl⟩

def compile (ready : fields.check base = true) :
    Rooted {result : product.resultFamily.At d //
      product.codomain.family.projection.apply result = domain.codes.denote fields.argument.code} :=
  let input := fields.input base ready
  let model := canonicalModel product
  (fields.codomainGraph base ready).map fun box =>
    let allowed := box.property.symm ▸ input.box.allowed
    ⟨product.codomain.kan.compose box.val allowed,
      ((product.codomain.kan.atUpper box.val allowed).trans (congrArg Box.upper box.property)).trans
        (domain.type.kan.lineBackwardFill_upper _ _ (input.argument_at model))⟩

theorem compile_exact (ready : fields.check base = true) :
    (fields.compile base ready).canonical.val = fields.value base ready := by
  rw [compile, Rooted.canonical_map]
  exact product.codomain.kan.compose_equal (fields.codomainGraph base ready).canonical.property _ _

theorem value_at (ready : fields.check base = true) :
    product.codomain.family.projection.apply (fields.value base ready) = domain.codes.denote fields.argument.code :=
  (fields.input base ready).result_at (canonicalModel product) domain.type.kan product.codomain.kan

theorem semantic_application (ready : fields.check base = true) :
    let checked := (fields.input base ready).box
    let chosen := product.functionFamily.type.kan.compose checked.box checked.allowed
    fields.value base ready =
      DependentProduct.evaluate chosen (domain.codes.denote fields.argument.code)
        (by
          have same := (fields.check_iff base).mp ready
          exact ((CheckedPiComposition.upperCheck_iff _ _ _).mp same.2).trans
            (((congrArg (fun value => domain.context.family.restrict value (CubeSub.close true))
              checked.parameter_exact).symm).trans
                (product.functionFamily.type.kan.atUpper checked.box checked.allowed).symm)) := by
  dsimp only
  let input := fields.input base ready
  let model := canonicalModel product
  have read := input.result_is_application model domain.type.kan product.codomain.kan
  have boxEq : input.functionBox model = input.box.box := FamilyMap.mapBox_identity input.box.box
  exact read.trans (DependentProduct.evaluate_eq
    (product.functionFamily.type.kan.compose_equal boxEq _ _) rfl _ _)

private theorem function_code_at (valid : (fields.raw base).Valid product.functions.projection) :
    (product.functions.denote (product.functionKernel.result (fields.raw base) valid)).1 =
      domain.context.family.restrict (domain.context.denote base) (CubeSub.close true) := by
  have sound := product.functionKernel.result_exact (fields.raw base) valid
  have atUpper := product.functionFamily.type.kan.atUpper
    ((fields.raw base).certify product.functions.projection (((fields.raw base).check_iff _).mpr valid)).box
    ((fields.raw base).certify product.functions.projection (((fields.raw base).check_iff _).mpr valid)).allowed
  exact (congrArg Sigma.fst sound).trans atUpper

theorem applicationCheck (valid : (fields.raw base).Valid product.functions.projection) :
    product.rule.check (product.functionKernel.result (fields.raw base) valid) fields.argument.code =
      CheckedPiComposition.upperCheck domain.codes.projection (fields.raw base) fields.argument.code := by
  apply Bool.eq_iff_iff.mpr
  rw [product.rule.check_iff, CheckedPiComposition.upperCheck_iff]
  change (domain.type.family.projection.apply (domain.codes.denote fields.argument.code) =
      (product.functions.denote (product.functionKernel.result (fields.raw base) valid)).1) ↔
    (domain.type.family.projection.apply (domain.codes.denote fields.argument.code) =
      domain.context.family.restrict (domain.context.denote base) (CubeSub.close true))
  rw [fields.function_code_at base valid]

theorem application_sound (ready : fields.check base = true)
    (valid : (fields.raw base).Valid product.functions.projection)
    (fit : product.rule.valid (product.functions.denote (product.functionKernel.result (fields.raw base) valid))
      (domain.codes.denote fields.argument.code)) :
    product.outputs.denote
      (product.rule.code (product.functionKernel.result (fields.raw base) valid) fields.argument.code fit) =
      fields.value base ready := by
  let plain := (fields.raw base).certify product.functions.projection (((fields.raw base).check_iff _).mpr valid)
  let withGraphs := (fields.input base ready).box
  have boxes := (CheckedBoxComparison.compare_iff_box plain withGraphs).mp
    ((CheckedBoxComparison.compare_iff_box plain plain).mpr rfl)
  have first := (product.functionKernel.result_exact (fields.raw base) valid).trans
    (product.functionFamily.type.kan.compose_equal boxes plain.allowed withGraphs.allowed)
  exact (product.rule.sound _ _ fit).trans
    ((DependentProduct.evaluate_eq (a := domain.type.family.projection) (b := product.codomain.family.projection)
      first rfl fit (fit.trans (congrArg Sigma.fst first))).trans (fields.semantic_application base ready).symm)

def Same (first next : Fields product d) : Prop :=
  first.boundary.Same next.boundary ∧ domain.codes.denote first.argument.code = domain.codes.denote next.argument.code

theorem Same.symm {first next : Fields product d} (same : first.Same next) : next.Same first :=
  ⟨same.1.symm, same.2.symm⟩

theorem Same.ready {first next : Fields product d} (same : first.Same next)
    (base : domain.context.Code (d+1)) (ready : first.check base = true) : next.check base = true := by
  have old := (first.check_iff base).mp ready
  have cover := same.1.coverFor (first.input base ready).box
  apply (next.check_iff base).mpr
  refine ⟨cover.valid (first.input base ready).box, ?_⟩
  have fits := (CheckedPiComposition.upperCheck_iff _ _ _).mp old.2
  exact (CheckedPiComposition.upperCheck_iff _ _ _).mpr
    ((congrArg domain.type.family.projection.apply same.2.symm).trans fits)

noncomputable def read (fields : Fields product d) (base : domain.context.Code (d+1)) :
    Option (product.resultFamily.At d) :=
  if ready : fields.check base = true then some (fields.value base ready) else none

theorem Same.read {first next : Fields product d} (same : first.Same next)
    (base : domain.context.Code (d+1)) : first.read base = next.read base := by
  unfold Fields.read
  by_cases ready : first.check base = true
  · have checked := same.ready base ready
    rw [dite_eq_left ready, dite_eq_left checked]
    apply congrArg some
    let left := (first.input base ready).box
    let right := (next.input base checked).box
    have comparison := same.1.coverFor left
    exact (first.semantic_application base ready).trans ((DependentProduct.evaluate_eq
      (product.functionFamily.type.kan.compose_equal (comparison.box_eq left right) _ _) same.2 _ _).trans
      (next.semantic_application base checked).symm)
  · have missing : ¬ next.check base = true := fun good => ready (same.symm.ready base good)
    rw [dite_eq_right ready, dite_eq_right missing]

def directCode (fields : Fields product d) (base : domain.context.Code (d+1)) :
    Option (product.resultFamily.Code d) :=
  if good : (fields.raw base).check product.functions.projection = true then
    let fn := product.functionKernel.result (fields.raw base) (((fields.raw base).check_iff _).mp good)
    if fit : product.rule.check fn fields.argument.code = true then
      some (product.rule.code fn fields.argument.code ((product.rule.check_iff _ _).mp fit))
    else none
  else none

theorem directCode_read : (fields.directCode base).map product.outputs.denote = fields.read base := by
  unfold directCode read
  by_cases good : (fields.raw base).check product.functions.projection = true
  · let valid := ((fields.raw base).check_iff product.functions.projection).mp good
    have tests := fields.applicationCheck base valid
    rw [dite_eq_left good]
    dsimp only
    by_cases fit : CheckedPiComposition.upperCheck domain.codes.projection (fields.raw base) fields.argument.code = true
    · have agrees := tests.trans fit
      have ready := (fields.check_iff base).mpr ⟨valid, fit⟩
      rw [dite_eq_left agrees, dite_eq_left ready, Option.map_some]
      exact congrArg some (fields.application_sound base ready valid ((product.rule.check_iff _ _).mp agrees))
    · have missing := fun good => fit (tests.symm.trans good)
      have rejected : ¬ fields.check base = true := fun found => fit ((fields.check_iff base).mp found).2
      rw [dite_eq_right missing, dite_eq_right rejected]
      rfl
  · have missing : ¬ fields.check base = true := fun found =>
      good (((fields.raw base).check_iff _).mpr ((fields.check_iff base).mp found).1)
    rw [dite_eq_right good, dite_eq_right missing]
    rfl

end Fields

structure Source (product : PiPresentation domain) (Γ : List Family) (d : Nat) where
  base : domain.context.Code (d+1)
  boundary : OpenRussellComposition.Source Γ product.functionFamily d
  argument : OpenExpr Γ domain d

namespace Source

variable {product : PiPresentation domain} (source : Source product Γ d)

def direct : OpenExpr Γ product.resultFamily d :=
  .binary product.rule (.compose source.base source.boundary.cap source.boundary.sides) source.argument

def prepare (env : Environment Γ d) (sub : CubeSub d e) : Process.{1,0} (Option (Fields product e)) :=
  (source.boundary.prepare env sub).checkedBind fun boundary =>
    (source.argument.process sub (env.reindex sub)).checkedBind fun checked =>
      .done (checked.program.infer.map fun field => ⟨boundary, field⟩)

def lexical (env : Environment Γ d) (sub : CubeSub d e) : Option (Fields product e) :=
  (source.boundary.lexical env sub).bind fun boundary =>
    ((source.argument.instantiate env).elaborate sub).bind fun checked =>
      checked.program.infer.map fun field => ⟨boundary, field⟩

private theorem relatedArgs {l r : Prepared product.functionFamily e}
    (boundaries : l.Same r) {first next : Term domain e} (args : Term.SemanticShape first next) :
    Option.Rel Fields.Same (first.infer.map fun field => ⟨l, field⟩) (next.infer.map fun field => ⟨r, field⟩) := by
  cases seen : first.infer with
  | none =>
    cases other : next.infer with
    | none => exact .none
    | some field =>
      obtain ⟨_, found, _⟩ := args.replacement.2 other
      rw [seen] at found
      contradiction
  | some field =>
    obtain ⟨replacement, found, agrees⟩ := args.replacement.1 seen
    rw [found]
    exact .some ⟨boundaries, agrees.symm⟩

theorem prepare_lexical (env : Environment Γ d) (sub : CubeSub d e) :
    Option.Rel Fields.Same (source.prepare env sub).result (source.lexical env sub) := by
  simp only [prepare, Process.result_checkedBind, Process.result, OpenExpr.process_exact, lexical]
  have along : Environment.Along env (Environment.reindex env sub) sub :=
    Environment.along_reindex env sub
  exact related_bind (source.boundary.prepare_lexical env sub) _ _ (fun bounds =>
    related_bind (source.argument.evaluate_exact canonicalSchedule sub along) _ _ (fun args =>
      relatedArgs bounds args))

def execute (env : Environment Γ d) (sub : CubeSub d e) : Process.{0,0} (Option (product.resultFamily.At e)) :=
  (source.prepare env sub).checkedBind fun fields =>
    let base := domain.context.rename source.base sub.lift
    if ready : fields.check base = true then
      .visit (fields.compile base ready) (fun output => .done (some output.val))
    else .done none

private theorem readRelated (base : domain.context.Code (e+1)) {first next : Option (Fields product e)}
    (same : Option.Rel Fields.Same first next) : first.bind (Fields.read · base) = next.bind (Fields.read · base) := by
  cases same with
  | none => rfl
  | some related => exact related.read base

theorem execute_lexical (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute env sub).run =
      (source.lexical env sub).bind (fun fields => fields.read (domain.context.rename source.base sub.lift)) := by
  rw [Process.run_exact, execute, Process.result_checkedBind]
  refine Eq.trans ?_ (readRelated _ (source.prepare_lexical env sub))
  cases read : (source.prepare env sub).result with
  | none => rfl
  | some fields =>
    by_cases ready : fields.check (domain.context.rename source.base sub.lift) = true
    · simp only [Option.bind_some, Fields.read, dite_eq_left ready, Process.result, Fields.compile_exact]
    · simp only [Option.bind_some, Fields.read, dite_eq_right ready, Process.result]

private theorem inferField {family : Family} (term : CheckedTerm family e) :
    ∃ field : family.Field e, term.program.infer = some field ∧ field.code = term.code := by
  have seen := term.accepted
  rw [Term.inferCode_exact] at seen
  exact Option.map_eq_some_iff.mp seen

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
  cases seen : term.inferCode with
  | none => rw [certify_empty term seen]; rfl
  | some code => rw [certify_code seen]; rfl

theorem direct_infer (env : Environment Γ d) (sub : CubeSub d e) :
    source.direct.inferAt env sub =
      (source.lexical env sub).bind (fun fields => fields.directCode (domain.context.rename source.base sub.lift)) := by
  unfold OpenExpr.inferAt Expr.inferAt direct lexical OpenRussellComposition.Source.lexical
  simp only [OpenExpr.instantiate, Expr.elaborate]
  cases capRead : (source.boundary.cap.instantiate env).elaborate sub with
  | none => rfl
  | some checkedCap =>
    cases sidesRead : (source.boundary.sides.instantiate env).elaborate sub with
    | none => rfl
    | some checkedSides =>
      obtain ⟨cap, foundCap, capCode⟩ := inferField checkedCap
      cases foundSide : checkedSides.infer with
      | none =>
        have without : checkedSides.inferCode = none := by rw [Rows.inferCode_exact, foundSide]; rfl
        have lost : (Term.compose (family := product.functionFamily) (domain.context.rename source.base sub.lift)
            checkedCap.program checkedSides).inferCode = none := by
          simp only [Term.inferCode, checkedCap.accepted, Option.bind_eq_bind, Option.bind_some, without,
            Option.bind_none]
        simp only [Option.bind_eq_bind, Option.bind_some, certify_empty _ lost, foundCap, foundSide,
          Option.map_none, Option.bind_none]
      | some sides =>
        let base := domain.context.rename source.base sub.lift
        let fnTerm : Term product.functionFamily e := .compose base checkedCap.program checkedSides
        have seenRows : checkedSides.inferCode = some sides.rows := by
          rw [Rows.inferCode_exact, foundSide, Option.map_some]
        let raw : RawBox product.functions.language domain.context e := ⟨base, cap.code, sides.rows⟩
        by_cases good : raw.check product.functions.projection = true
        · let valid := (raw.check_iff product.functions.projection).mp good
          have result : fnTerm.inferCode = some (product.functionKernel.result raw valid) := by
            simp only [fnTerm, Term.inferCode, checkedCap.accepted, Option.bind_eq_bind,
              Option.bind_some, seenRows, ← capCode]
            exact dite_eq_left good
          cases argRead : (source.argument.instantiate env).elaborate sub with
          | none =>
            simp only [Option.bind_eq_bind, Option.bind_some, certify_code result, fnTerm, base,
              foundCap, foundSide, Option.map_some, Option.bind_none, Option.map_none]
          | some checkedArg =>
            obtain ⟨arg, foundArg, argCode⟩ := inferField checkedArg
            have read := checkedArg.accepted
            rw [← argCode] at read
            simp only [Option.bind_eq_bind, Option.bind_some, certify_code result, fnTerm, base,
              foundCap, foundSide, foundArg, Option.map_some, certify_project]
            let arguments : Fields product e := ⟨⟨cap, sides⟩, arg⟩
            change (Term.binary product.rule fnTerm checkedArg.program).inferCode = arguments.directCode base
            unfold Fields.directCode
            have ready : (arguments.raw base).check product.functions.projection = true := good
            rw [dite_eq_left ready]
            simp only [Term.inferCode, result, Option.bind_eq_bind, Option.bind_some, read]
            rfl
        · have lost : fnTerm.inferCode = none := by
            simp only [fnTerm, Term.inferCode, checkedCap.accepted, Option.bind_eq_bind,
              Option.bind_some, seenRows, ← capCode]
            exact dite_eq_right good
          simp only [Option.bind_eq_bind, Option.bind_some, certify_empty _ lost, fnTerm, base,
            foundCap, foundSide, Option.map_some, Option.bind_none, Option.map_none]
          cases seen : (source.argument.instantiate env).elaborate sub with
          | none => rfl
          | some checkedArg =>
            cases presence : checkedArg.program.infer with
            | none => simp only [Option.bind_some, presence, Option.map_none, Option.bind_none]
            | some field =>
              simp only [Option.bind_some, presence, Option.map_some]
              let arguments : Fields product e := ⟨⟨cap, sides⟩, field⟩
              change none = arguments.directCode base
              unfold Fields.directCode
              rw [dite_eq_right (show ¬ (arguments.raw base).check product.functions.projection = true from good)]

theorem execute_direct (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute env sub).run = (source.direct.execution env sub).run := by
  rw [source.execute_lexical, Process.run_exact (source.direct.execution env sub),
    source.direct.execution_exact, source.direct_infer]
  cases source.lexical env sub with
  | none => rfl
  | some fields => exact (fields.directCode_read (domain.context.rename source.base sub.lift)).symm

theorem execute_pull (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f)
    {result : product.resultFamily.At e} (accepted : (source.execute env sub).run = some result) :
    (source.execute env (sub.thenDo probe)).run = some (product.resultFamily.restrict result probe) := by
  rw [source.execute_direct, Process.run_exact (source.direct.execution _ _), source.direct.execution_exact] at accepted ⊢
  obtain ⟨code, found, same⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨nextCode, read, restricted⟩ := source.direct.inferAt_stable env sub probe found
  rw [read, Option.map_some, restricted, same]

def reindex (sub : CubeSub d e) : Source product Γ e :=
  ⟨domain.context.rename source.base sub.lift, source.boundary.reindex sub, source.argument.reindex sub⟩

theorem execute_reindex (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f) :
    ((source.reindex sub).execute (env.reindex sub) probe).run =
      (source.execute env (sub.thenDo probe)).run := by
  rw [execute_direct, execute_direct]
  exact source.direct.execution_reindex env sub probe

def quote : Source (FaithfulCodeQuotient.piPresentation product) (Γ.map FaithfulCodeQuotient.family) d :=
  ⟨FaithfulCodeQuotient.quote domain.context source.base, source.boundary.quote,
    FaithfulCodeQuotient.quoteOpen source.argument⟩

theorem quote_direct : source.quote.direct = FaithfulCodeQuotient.quoteOpen source.direct := by
  unfold quote direct OpenRussellComposition.Source.quote
  simp only [FaithfulCodeQuotient.quoteOpen]
  rw [FaithfulCodeQuotient.pi_rule]
  rfl

theorem execute_quote (env : Environment Γ d) (sub : CubeSub d e) :
    (source.quote.execute (FaithfulCodeQuotient.quoteEnvironment Γ env) sub).run =
      (source.execute env sub).run := by
  rw [execute_direct, execute_direct, Process.run_exact, Process.run_exact,
    OpenExpr.execution_exact, OpenExpr.execution_exact]
  let decodeAt : (FaithfulCodeQuotient.family product.resultFamily).Code e → product.resultFamily.At e :=
    (FaithfulCodeQuotient.family product.resultFamily).codes.denote
  have codes := (congrArg (fun term : OpenExpr (Γ.map FaithfulCodeQuotient.family)
        (FaithfulCodeQuotient.family product.resultFamily) d =>
      term.inferAt (FaithfulCodeQuotient.quoteEnvironment Γ env) sub) source.quote_direct).trans
    (FaithfulCodeQuotient.quote_open_infer source.direct env sub)
  exact (congrArg (Option.map decodeAt) codes).trans (Option.map_map _ _ _)

theorem execute_normal (env : Environment Γ d) (sub : CubeSub d e) :
    let term := (FaithfulCodeQuotient.SourceQuotient.present source.direct).normalizeWithFusion
    (term.inferAt env sub).map (FaithfulCodeQuotient.family product.resultFamily).codes.denote =
      (source.execute env sub).run := by
  dsimp only
  rw [FaithfulCodeQuotient.SourceQuotient.normalizeWithFusion_inferAt,
    FaithfulCodeQuotient.SourceQuotient.inferAt_present, execute_direct, Process.run_exact, OpenExpr.execution_exact]
  exact Option.map_map _ _ _

end Source

namespace VertexExample

open VertexLabelKernel (Vertex)
open VertexLabelPiKernel (domainFamily presentation finiteFunctionBEq finiteFunctionLawful)

private abbrev Grade : Bool → Type
  | false => Fin 2
  | true => Fin 3

private instance (grade : Bool) : DecidableEq (Grade grade) := by
  cases grade <;> (unfold Grade; infer_instance)

private abbrev gradeBEq (grade : Bool) : BEq (Grade grade) := inferInstance
private theorem gradeLawful (grade : Bool) : @LawfulBEq (Grade grade) (gradeBEq grade) := by
  unfold gradeBEq
  infer_instance

private instance : BEq ((grade : Bool) → Grade grade) := finiteFunctionBEq [false, true] gradeBEq
private instance : LawfulBEq ((grade : Bool) → Grade grade) :=
  finiteFunctionLawful [false, true] (fun grade => by cases grade <;> simp) gradeBEq gradeLawful

private def capBody : (grade : Bool) → Grade grade
  | false => 0
  | true => 1

private def upperBody : (grade : Bool) → Grade grade
  | false => 1
  | true => 2

private noncomputable abbrev inputFamily := domainFamily Bool
private noncomputable abbrev product := presentation capBody

private noncomputable def source : Source product [inputFamily] 1 where
  base := ()
  boundary :=
    ⟨.closed (.ordinary (.given (fun _ => capBody))),
      .cons (.literal 0 true) (.closed (.ordinary (.given (fun point => if point 0 then upperBody else capBody)))) .nil⟩
  argument := .cut (.var .here) (.var .here)

private noncomputable def env : Environment [inputFamily] 1 :=
  Environment.extend (Γ := []) (fun {_} name => nomatch name)
    (.ordinary (.given (fun point : Vertex 1 => point 0)) : Expr inputFamily 1)

private def high : CubeSub 1 0 := fun _ => .top
private def low : CubeSub 1 0 := fun _ => .bottom
private def reverse : CubeSub 1 1 := fun name => .literal name false

theorem on_guard :
    (source.execute env high).run = some (product.outputs.denote (fun _ => ⟨true, 2⟩)) := by
  rw [source.execute_direct, Process.run_exact, OpenExpr.execution_exact]
  rfl

theorem outside_guard :
    (source.execute env low).run = some (product.outputs.denote (fun _ => ⟨false, 0⟩)) := by
  rw [source.execute_direct, Process.run_exact, OpenExpr.execution_exact]
  rfl

theorem reversed_guard :
    ((source.reindex reverse).execute (env.reindex reverse) high).run =
      some (product.outputs.denote (fun _ => ⟨false, 0⟩)) := by
  rw [source.execute_reindex, show reverse.thenDo high = low from rfl]
  exact outside_guard

end VertexExample

end NatCubical.Glue.Sections.OpenPiComposition
