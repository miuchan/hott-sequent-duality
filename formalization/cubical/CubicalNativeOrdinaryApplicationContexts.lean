import CubicalNativeOrdinaryApplicationArgumentReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryApplicationContexts

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame)
open NativeJudgement (CompatibleStep)
open OrdinaryRightFibreReplay.NativeFrame (castValue specializeConvert through)
open OrdinaryRightFibreSpines (Spine specialize)

noncomputable section

private theorem specialize_proof (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) :
    (specialize ctx reading).proof =
      (reading.term.read.eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  change (reading.term.read.allowCuts.normalizeCuts.eliminateAlong ctx.target ctx.geometry.map).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]

section Native

variable (ctx : SubstitutionContext) {domain : Small ctx.old} {codomain : Small domain.family.total}
  (tail : Derivation domain.family.total codomain) {fn : Section (domain.pi codomain)} {arg : Section domain}
  (function : NativeJudgement false ctx.source fn) (argument : NativeJudgement false ctx.source arg)

private abbrev domainMap := Comparison.canonical domain ctx.geometry.map
private abbrev codomainMap := Comparison.canonical codomain (domainMap (domain := domain) ctx).map.value
private abbrev productMap := (domainMap (domain := domain) ctx).pi (codomainMap (codomain := codomain) ctx)

private abbrev movedFunction :=
  OrdinaryApplicationArgumentReplay.movedFunction ctx tail function argument

/-- The native local application holds its actual moved argument fixed
    while the function proof changes at the same function section. -/
def localFunctionFrame :
    Frame (movedFunction ctx tail function argument).allowCuts
      (NativeJudgement.apply (.pull tail (domainMap (domain := domain) ctx).map.value)
        (movedFunction ctx tail function argument) (argument.eliminateAlong ctx.target ctx.geometry.map)).allowCuts :=
  ⟨fun replacement => .apply (.pull tail (domainMap (domain := domain) ctx).map.value)
      replacement (argument.eliminateAlong ctx.target ctx.geometry.map).allowCuts,
    rfl, fun move => CompatibleStep.applyFn _ (argument.eliminateAlong ctx.target ctx.geometry.map).allowCuts move⟩

theorem localFunctionFrame_rebuild
    (replacement : NativeJudgement true ctx.target (CutFreeJudgement.localize (productMap (codomain := codomain) ctx) fn)) :
    (localFunctionFrame ctx tail function argument).rebuild replacement =
      .apply (.pull tail (domainMap (domain := domain) ctx).map.value)
        replacement (argument.eliminateAlong ctx.target ctx.geometry.map).allowCuts :=
  rfl

/-- Pass the function reduction through native localization, application,
    and the selected comparison of the dependent result fibre. -/
def functionFrame :
    Frame (function.eliminateAlong ctx.target ctx.geometry.map).allowCuts
      ((NativeJudgement.apply tail function argument).eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  let head := domainMap (domain := domain) ctx
  let body := codomainMap (codomain := codomain) ctx
  let agrees : Section.Compares head arg (arg.pull ctx.geometry.map) := Section.recover_compares head arg
  let selected := selectedBody head body arg (arg.pull ctx.geometry.map) agrees
  let rebuilt := Derivation.pi (.pull argument.formation ctx.geometry.map) (.pull tail head.map.value)
  let applied := NativeJudgement.apply (.pull tail head.map.value) (movedFunction ctx tail function argument)
    (argument.eliminateAlong ctx.target ctx.geometry.map)
  have read : Section.Compares selected (application fn arg)
      (application (CutFreeJudgement.localize (head.pi body) fn) (arg.pull ctx.geometry.map)) :=
    pi_substitute_apply head body fn _ arg _ (CutFreeJudgement.localize_compares (head.pi body) fn) agrees
  let form := Derivation.pull (.pull tail arg.member) ctx.geometry.map
  exact through
    (OrdinaryRightFibreReplay.NativeFrame.convert rebuilt (CutFreeJudgement.reverseIso (head.pi body).iso)
      (function.eliminateAlong ctx.target ctx.geometry.map))
    (through (localFunctionFrame ctx tail function argument)
      (through (OrdinaryRightFibreReplay.NativeFrame.convert form selected.iso applied)
        (castValue (.convert form selected.iso applied) (CutFreeJudgement.convert_to_pull selected read))))

end Native

section Source

variable {ctx : SubstitutionContext}

/-- The exact Π head of a function explicitly converted to its checked
    dependent ascription. -/
def selectedProduct {domain : Small ctx.old} {codomain : Small domain.family.total}
    (head : Derivation ctx.old domain) (tail : Derivation domain.family.total codomain)
    {inside : SurfaceReading ctx.source} (iso : FibrantIso inside.type (domain.pi codomain)) :
    SurfaceReading.ProductHead ctx.source :=
  ⟨domain, codomain, head, tail, DependentPiSigma.convert iso inside.member,
    .convert (.pi head tail) iso inside.term, rfl⟩

private theorem selectedProduct_reads {domain : Small ctx.old} {codomain : Small domain.family.total}
    (head : Derivation ctx.old domain) (tail : Derivation domain.family.total codomain)
    {inside : SurfaceReading ctx.source} (iso : FibrantIso inside.type (domain.pi codomain)) :
    (SurfaceReading.ofDecorated (.convert (.pi head tail) iso inside.term)).productHead =
      some (selectedProduct head tail iso) :=
  rfl

def functionReading {domain : Small ctx.old} {codomain : Small domain.family.total}
    (head : Derivation ctx.old domain) (tail : Derivation domain.family.total codomain)
    {inside : SurfaceReading ctx.source} (iso : FibrantIso inside.type (domain.pi codomain))
    (argument : SurfaceAt ctx.source head) : SurfaceReading ctx.source :=
  (selectedProduct head tail iso).applyExact argument.term

/-- Extend a known native leaf replay through the checked converted function
    of a dependent application. -/
def underFunction {domain : Small ctx.old} {codomain : Small domain.family.total}
    (head : Derivation ctx.old domain) (tail : Derivation domain.family.total codomain)
    {inside : SurfaceReading ctx.source} (iso : FibrantIso inside.type (domain.pi codomain))
    (argument : SurfaceAt ctx.source head) (plan : OrdinaryRightFibreSpines.Plan ctx inside) :
    OrdinaryRightFibreSpines.Plan ctx (functionReading head tail iso argument) := by
  refine ⟨plan.inner, plan.receipt, through plan.frame ?_⟩
  rw [specialize_proof, specialize_proof]
  exact through (specializeConvert ctx.target ctx.geometry.map (.pi head tail) iso inside.term.read)
    (functionFrame ctx tail (.convert (.pi head tail) iso inside.term.read) argument.term.read)

/-- The result reads the original dependent codomain at the checked argument,
    with the original formation pulled along its member and the mixed map. -/
theorem underFunction_reads {domain : Small ctx.old} {codomain : Small domain.family.total}
    (head : Derivation ctx.old domain) (tail : Derivation domain.family.total codomain)
    {inside : SurfaceReading ctx.source} (iso : FibrantIso inside.type (domain.pi codomain))
    (argument : SurfaceAt ctx.source head) (plan : OrdinaryRightFibreSpines.Plan ctx inside) :
    (underFunction head tail iso argument plan).reduct.inferredMember =
      (InferredMember.mk (codomain.reindex argument.member.member)
        (application (DependentPiSigma.convert iso inside.member) argument.member)
        (.pull tail argument.member.member)).onPullback ctx.geometry.map := by
  rw [OrdinaryRightFibreSpines.Plan.reads, OrdinaryRightFibreSpines.Plan.source,
    NativeCutProof.underSubstitution_inferred_exact, NativeCutProof.ofReading_inferred_exact]
  rfl

private structure VisiblePi (reading : Lexical.TypeReading ctx.old) where
  domain : Small ctx.old
  codomain : Small domain.family.total
  head : Derivation ctx.old domain
  tail : Derivation domain.family.total codomain
  reads : reading.expected = ⟨domain.pi codomain, .pi head tail⟩

private def visiblePi : (reading : Lexical.TypeReading ctx.old) → Option (VisiblePi (ctx := ctx) reading)
  | ⟨⟨_, .pi head tail⟩, _⟩ => some ⟨_, _, head, tail, rfl⟩
  | _ => none

variable (host : Host) (recognizer : Recognizer)
  {function : Source .synth ctx.n ctx.source.dimensionCount}

private theorem deriveFunction
    {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {argument : Source .check ctx.n ctx.source.dimensionCount}
    (reading : Lexical.TypeReading ctx.old) (selected : VisiblePi (ctx := ctx) reading)
    (inside : SurfaceReading ctx.source) (iso : FibrantIso inside.type (selected.domain.pi selected.codomain))
    (rhs : SurfaceAt ctx.source selected.head)
    (typeAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) reading)
    (fnAt : Derives host recognizer (_decls := ctx.sourceDecls) function .synth inside)
    (offered : host.lexical.conversions.query inside.formation (.pi selected.head selected.tail) = some iso)
    (argAt : Derives host recognizer (_decls := ctx.sourceDecls) argument (.check ⟨⟨_, selected.head⟩, none⟩) rhs) :
    Derives host recognizer (_decls := ctx.sourceDecls) (.apply (.ascribe type (.convert function)) argument) .synth
      (functionReading selected.head selected.tail iso rhs) := by
  obtain ⟨⟨total, original⟩, metadata⟩ := reading
  obtain ⟨domain, codomain, head, tail, fits⟩ := selected
  change ExpectedType.mk total original = ⟨domain.pi codomain, .pi head tail⟩ at fits
  have totalEq := (ExpectedType.mk.inj fits).1
  subst total
  have originalEq := eq_of_heq (ExpectedType.mk.inj fits).2
  subst original
  let coerced : SurfaceAt ctx.source (.pi head tail) :=
    ⟨DependentPiSigma.convert iso inside.member, .convert (.pi head tail) iso inside.term, rfl⟩
  have valid : inside.coerce host.lexical.conversions (.pi head tail) = some coerced :=
    (inside.coerce_exact _ _ _).mpr ⟨iso, offered, rfl⟩
  exact .apply (.ascribe typeAt (.convert fnAt valid)) (selectedProduct_reads head tail iso) argAt

private def readFunction
    {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {argument : Source .check ctx.n ctx.source.dimensionCount}
    (inner : OrdinaryRightFibreSpines.Checked host recognizer ctx function) :
    Option (OrdinaryRightFibreSpines.Checked host recognizer ctx (.apply (.ascribe type (.convert function)) argument)) :=
  match formed : run host recognizer ctx.source ctx.sourceDecls type (.russell .formation) with
  | none => none
  | some reading =>
    match visiblePi reading with
    | none => none
    | some selected =>
      match offered : host.lexical.conversions.query inner.reading.formation (.pi selected.head selected.tail) with
      | none => none
      | some iso =>
        match accepted : run host recognizer ctx.source ctx.sourceDecls argument
          (.check ⟨⟨_, selected.head⟩, none⟩) with
        | none => none
        | some rhs =>
          some ⟨functionReading selected.head selected.tail iso rhs,
            deriveFunction host recognizer reading selected inner.reading iso rhs
              ((run_iff host recognizer type (.russell .formation) reading).mp formed) inner.derives
              offered
              ((run_iff host recognizer argument (.check ⟨⟨_, selected.head⟩, none⟩) rhs).mp accepted),
            underFunction selected.head selected.tail iso rhs inner.plan⟩

private def readArgument
    {argument : Source .synth ctx.n ctx.source.dimensionCount}
    (inner : OrdinaryRightFibreSpines.Checked host recognizer ctx argument) :
    Option (OrdinaryRightFibreSpines.Checked host recognizer ctx (.apply function (.convert argument))) :=
  match inferred : run host recognizer ctx.source ctx.sourceDecls function .synth with
  | none => none
  | some fn =>
    match chosen : fn.productHead with
    | none => none
    | some product =>
      match offered : host.lexical.conversions.query inner.reading.formation product.head with
      | none => none
      | some iso =>
        let plan : OrdinaryApplicationArgumentReplay.Plan ctx := ⟨product, inner.reading, iso, inner.plan⟩
        let coerced : SurfaceAt ctx.source product.head :=
          ⟨DependentPiSigma.convert iso inner.reading.member, .convert product.head iso inner.reading.term, rfl⟩
        have found : inner.reading.coerce host.lexical.conversions product.head = some coerced :=
          (inner.reading.coerce_exact _ _ _).mpr ⟨iso, offered, rfl⟩
        some ⟨plan.reading, Derives.apply ((run_iff host recognizer function .synth fn).mp inferred) chosen
          (.convert inner.derives found), plan.replay⟩

private theorem readFunction_complete
    {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {argument : Source .check ctx.n ctx.source.dimensionCount}
    (inner : OrdinaryRightFibreSpines.Checked host recognizer ctx function)
    {domain : Small ctx.old} {codomain : Small domain.family.total}
    {head : Derivation ctx.old domain} {tail : Derivation domain.family.total codomain}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi codomain, .pi head tail⟩)}
    {iso : FibrantIso inner.reading.type (domain.pi codomain)}
    {rhs : SurfaceAt ctx.source head}
    (typeAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.pi codomain, .pi head tail⟩, metadata⟩)
    (offered : host.lexical.conversions.query inner.reading.formation (.pi head tail) = some iso)
    (argAt : Derives host recognizer (_decls := ctx.sourceDecls) argument (.check ⟨⟨_, head⟩, none⟩) rhs) :
    ∃ output, readFunction host recognizer inner (type := type) (argument := argument) = some output ∧
      output.reading = functionReading head tail iso rhs := by
  have formed := (run_iff host recognizer type (.russell .formation)
    ⟨⟨domain.pi codomain, .pi head tail⟩, metadata⟩).mpr typeAt
  have checked := (run_iff host recognizer argument (.check ⟨⟨_, head⟩, none⟩) rhs).mpr argAt
  have derived := deriveFunction host recognizer _ ⟨domain, codomain, head, tail, rfl⟩ inner.reading iso rhs
    typeAt inner.derives offered argAt
  refine ⟨⟨_, derived, underFunction head tail iso rhs inner.plan⟩, ?_, rfl⟩
  unfold readFunction
  split
  · rename_i absent
    rw [formed] at absent
    contradiction
  · rename_i other accepted
    have same := Option.some.inj (accepted.symm.trans formed)
    subst other
    dsimp only [visiblePi]
    split
    · rename_i absent
      rw [offered] at absent
      contradiction
    · rename_i other accepted
      have same := Option.some.inj (accepted.symm.trans offered)
      subst other
      split
      · rename_i absent
        rw [checked] at absent
        contradiction
      · rename_i other accepted
        have same := Option.some.inj (accepted.symm.trans checked)
        subst other
        rfl

private theorem readArgument_complete
    {argument : Source .synth ctx.n ctx.source.dimensionCount}
    (inner : OrdinaryRightFibreSpines.Checked host recognizer ctx argument)
    {fn : SurfaceReading ctx.source} {product : SurfaceReading.ProductHead ctx.source}
    {iso : FibrantIso inner.reading.type product.domain}
    (functionAt : Derives host recognizer (_decls := ctx.sourceDecls) function .synth fn)
    (chosen : fn.productHead = some product)
    (offered : host.lexical.conversions.query inner.reading.formation product.head = some iso) :
    ∃ output, readArgument host recognizer inner (function := function) = some output ∧
      output.reading = OrdinaryApplicationArgumentReplay.Plan.applicationReading product iso := by
  let plan : OrdinaryApplicationArgumentReplay.Plan ctx := ⟨product, inner.reading, iso, inner.plan⟩
  let coerced : SurfaceAt ctx.source product.head :=
    ⟨DependentPiSigma.convert iso inner.reading.member, .convert product.head iso inner.reading.term, rfl⟩
  have found : inner.reading.coerce host.lexical.conversions product.head = some coerced :=
    (inner.reading.coerce_exact _ _ _).mpr ⟨iso, offered, rfl⟩
  have derived := Derives.apply functionAt chosen (.convert inner.derives found)
  have inferred := (run_iff host recognizer function .synth fn).mpr functionAt
  refine ⟨⟨plan.reading, derived, plan.replay⟩, ?_, rfl⟩
  unfold readArgument
  split
  · rename_i absent
    rw [inferred] at absent
    contradiction
  · rename_i other accepted
    have same := Option.some.inj (accepted.symm.trans inferred)
    subst other
    split
    · rename_i absent
      rw [chosen] at absent
      contradiction
    · rename_i other accepted
      have same := Option.some.inj (accepted.symm.trans chosen)
      subst other
      split
      · rename_i absent
        rw [offered] at absent
        contradiction
      · rename_i other accepted
        have same := Option.some.inj (accepted.symm.trans offered)
        subst other
        rfl


end Source

/-- A path in the actual checked source can alternate between function and
    argument positions before reaching a previously registered ordinary spine. -/
inductive Trail {n d : Nat} : Source .synth n d → Type where
  | spine {body : Source .synth n d} (root : Spine body) : Trail body
  | function (type : Source (.russell .formation) n d) (arg : Source .check n d)
      {fn : Source .synth n d} (lower : Trail fn) : Trail (.apply (.ascribe type (.convert fn)) arg)
  | argument (fn : Source .synth n d) {arg : Source .synth n d} (lower : Trail arg) :
      Trail (.apply fn (.convert arg))

namespace Trail

private def functionTrails {n d : Nat} : (body : Source .synth n d) →
    (∀ smaller : Source .synth n d, smaller.nodes < body.nodes → List (Trail smaller)) → List (Trail body)
  | .apply (.ascribe type (.convert fn)) arg, smaller =>
    (smaller fn (by simp only [Source.nodes]; omega)).map (.function type arg)
  | _, _ => []

private def argumentTrails {n d : Nat} : (body : Source .synth n d) →
    (∀ smaller : Source .synth n d, smaller.nodes < body.nodes → List (Trail smaller)) → List (Trail body)
  | .apply fn (.convert arg), smaller =>
    (smaller arg (by simp only [Source.nodes]; omega)).map (.argument fn)
  | _, _ => []

/-- Enumerate both applicable directions, even when both are explicit in one
    application. A missing receipt in either branch does not hide the other. -/
def enumerate {n d : Nat} (body : Source .synth n d) : List (Trail body) :=
  functionTrails body (fun smaller _ => enumerate smaller) ++
    argumentTrails body (fun smaller _ => enumerate smaller) ++ [.spine (Spine.parse body)]
termination_by body.nodes
decreasing_by all_goals assumption

theorem mem_spine {n d : Nat} (body : Source .synth n d) :
    Trail.spine (Spine.parse body) ∈ Trail.enumerate body := by
  rw [enumerate]
  exact List.mem_append_right _ List.mem_cons_self

theorem mem_function {n d : Nat} (type : Source (.russell .formation) n d) (arg : Source .check n d)
    {fn : Source .synth n d} {lower : Trail fn} (found : lower ∈ Trail.enumerate fn) :
    Trail.function type arg lower ∈ Trail.enumerate (.apply (.ascribe type (.convert fn)) arg) := by
  rw [enumerate]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem found))

theorem mem_argument {n d : Nat} (fn : Source .synth n d)
    {arg : Source .synth n d} {lower : Trail arg} (found : lower ∈ Trail.enumerate arg) :
    Trail.argument fn lower ∈ Trail.enumerate (.apply fn (.convert arg)) := by
  rw [enumerate]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem found))

end Trail

section Search

variable (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names) (ctx : SubstitutionContext)

def readTrail : {body : Source .synth ctx.n ctx.source.dimensionCount} → Trail body →
    Option (OrdinaryRightFibreSpines.Checked host recognizer ctx body)
  | _, .spine root => OrdinaryRightFibreSpines.read host recognizer resolve ctx root
  | _, .function _ _ lower => (readTrail lower).bind (readFunction host recognizer)
  | _, .argument _ lower => (readTrail lower).bind (readArgument host recognizer)
termination_by structural _ trail => trail

/-- Independent source coverage records the judgment premises at each
    application and ordinary registration at the final spine. -/
inductive Covers : {body : Source .synth ctx.n ctx.source.dimensionCount} →
    Trail body → SurfaceReading ctx.source → Prop where
  | spine {body : Source .synth ctx.n ctx.source.dimensionCount} {root : Spine body}
      {reading : SurfaceReading ctx.source}
      (rootAt : OrdinaryRightFibreSpines.Covers host recognizer (names := names) ctx root reading) :
      Covers (.spine root) reading
  | function {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {fn : Source .synth ctx.n ctx.source.dimensionCount} {arg : Source .check ctx.n ctx.source.dimensionCount}
      {lower : Trail fn} {inside : SurfaceReading ctx.source}
      {domain : Small ctx.old} {codomain : Small domain.family.total}
      {head : Derivation ctx.old domain} {tail : Derivation domain.family.total codomain}
      {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi codomain, .pi head tail⟩)}
      {iso : FibrantIso inside.type (domain.pi codomain)} {rhs : SurfaceAt ctx.source head}
      (typeAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
        ⟨⟨domain.pi codomain, .pi head tail⟩, metadata⟩)
      (fnAt : Covers lower inside)
      (offered : host.lexical.conversions.query inside.formation (.pi head tail) = some iso)
      (argAt : Derives host recognizer (_decls := ctx.sourceDecls) arg (.check ⟨⟨_, head⟩, none⟩) rhs) :
      Covers (.function type arg lower) (functionReading head tail iso rhs)
  | argument {fn arg : Source .synth ctx.n ctx.source.dimensionCount} {lower : Trail arg}
      {inside function : SurfaceReading ctx.source} {product : SurfaceReading.ProductHead ctx.source}
      {iso : FibrantIso inside.type product.domain}
      (fnAt : Derives host recognizer (_decls := ctx.sourceDecls) fn .synth function)
      (chosen : function.productHead = some product)
      (argAt : Covers lower inside)
      (offered : host.lexical.conversions.query inside.formation product.head = some iso) :
      Covers (.argument fn lower) (OrdinaryApplicationArgumentReplay.Plan.applicationReading product iso)

theorem Covers.enumerated {body : Source .synth ctx.n ctx.source.dimensionCount} {trail : Trail body}
    {reading : SurfaceReading ctx.source} (covered : Covers host recognizer (names := names) ctx trail reading) :
    trail ∈ Trail.enumerate body := by
  induction covered with
  | spine rootAt => rw [← rootAt.parsed]; exact Trail.mem_spine _
  | function _ _ _ _ ih => exact Trail.mem_function _ _ ih
  | argument _ _ _ _ ih => exact Trail.mem_argument _ ih

theorem readTrail_complete {body : Source .synth ctx.n ctx.source.dimensionCount} {trail : Trail body}
    {reading : SurfaceReading ctx.source} (covered : Covers host recognizer (names := names) ctx trail reading)
    (complete : resolve.Complete) :
    ∃ result, readTrail host recognizer resolve ctx trail = some result ∧ result.reading = reading := by
  induction covered with
  | spine rootAt => exact OrdinaryRightFibreSpines.read_complete host recognizer resolve ctx complete rootAt
  | function typeAt _ offered argAt ih =>
    obtain ⟨⟨inner, derives, plan⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    obtain ⟨result, reads, same⟩ := readFunction_complete host recognizer ⟨_, derives, plan⟩ typeAt offered argAt
    exact ⟨result, by simp only [readTrail, found, Option.bind_some, reads], same⟩
  | argument fnAt chosen _ offered ih =>
    obtain ⟨⟨inner, derives, plan⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    obtain ⟨result, reads, same⟩ := readArgument_complete host recognizer ⟨_, derives, plan⟩ fnAt chosen offered
    exact ⟨result, by simp only [readTrail, found, Option.bind_some, reads], same⟩

/-- Produce a checked ordinary prefix at an actual occurrence below a
    written mixed cut. All candidates use the usual checker, never an
    equality test on interpreted native sections. -/
def readCut (body : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (NativeTerms.CompiledPrefix host recognizer (OrdinaryRightFibreSpines.written ctx body)) :=
  ((Trail.enumerate body).findSome? (readTrail host recognizer resolve ctx)).map
    (OrdinaryRightFibreSpines.Checked.prefix host recognizer ctx)

theorem readCut_complete {body : Source .synth ctx.n ctx.source.dimensionCount} {trail : Trail body}
    {reading : SurfaceReading ctx.source} (covered : Covers host recognizer (names := names) ctx trail reading)
    (complete : resolve.Complete) :
    ∃ start, readCut host recognizer resolve ctx body = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨coveredResult, found, same⟩ := readTrail_complete host recognizer resolve ctx covered complete
  have available : ((Trail.enumerate body).findSome? (readTrail host recognizer resolve ctx)).isSome :=
    List.findSome?_isSome_iff.mpr ⟨trail, covered.enumerated, by simp only [found, Option.isSome_some]⟩
  obtain ⟨selected, actual⟩ := Option.isSome_iff_exists.mp available
  have reads := (run_iff host recognizer body .synth _).mpr selected.derives
  have original := (run_iff host recognizer body .synth _).mpr coveredResult.derives
  have readingEq := (Option.some.inj (reads.symm.trans original)).trans same
  refine ⟨selected.prefix, ?_, ?_⟩
  · unfold readCut
    rw [actual]
    rfl
  · change selected.plan.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map
    rw [selected.plan.reads, OrdinaryRightFibreSpines.Plan.source, NativeCutProof.underSubstitution_inferred_exact,
      NativeCutProof.ofReading_inferred_exact, readingEq]

end Search

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryApplicationContexts
