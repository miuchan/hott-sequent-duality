import CubicalNativeOrdinaryRightFibreSpines

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryApplicationArgumentReplay

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open NativeCutProof (ofReading ofReading_inferred_exact underSubstitution_inferred_exact)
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

/-- The function is localized at the exact product of the pulled families.
    Its typing uses the original checked argument formation. -/
def movedFunction : NativeJudgement false ctx.target
    (CutFreeJudgement.localize (productMap (codomain := codomain) ctx) fn) :=
  NativeJudgement.localizeProof (productMap (codomain := codomain) ctx) fn
    (.pi (.pull argument.formation ctx.geometry.map) (.pull tail (domainMap (domain := domain) ctx).map.value))
    (function.eliminateAlong ctx.target ctx.geometry.map)

theorem movedFunction_reads : Section.Compares (productMap (codomain := codomain) ctx) fn
    (pack (movedFunction ctx tail function argument).allowCuts).member :=
  CutFreeJudgement.localize_compares _ _

/-- Replacing the argument's proof at the same section leaves the rechecked
    function proof and the codomain formation of the local application fixed. -/
def localApplicationFrame :
    Frame (argument.eliminateAlong ctx.target ctx.geometry.map).allowCuts
      (NativeJudgement.apply (.pull tail (domainMap (domain := domain) ctx).map.value)
        (movedFunction ctx tail function argument) (argument.eliminateAlong ctx.target ctx.geometry.map)).allowCuts :=
  ⟨fun replacement => .apply (.pull tail (domainMap (domain := domain) ctx).map.value)
      (movedFunction ctx tail function argument).allowCuts replacement,
    rfl, fun move => CompatibleStep.applyArg _ (movedFunction ctx tail function argument).allowCuts move⟩

theorem localApplicationFrame_rebuild
    (replacement : NativeJudgement true ctx.target (arg.pull ctx.geometry.map)) :
    (localApplicationFrame ctx tail function argument).rebuild replacement =
      .apply (.pull tail (domainMap (domain := domain) ctx).map.value)
        (movedFunction ctx tail function argument).allowCuts replacement :=
  rfl

/-- Restore the pulled original result after rechecking application at the
    local codomain fibre over the actual moved argument. -/
def applicationFrame :
    Frame (argument.eliminateAlong ctx.target ctx.geometry.map).allowCuts
      ((NativeJudgement.apply tail function argument).eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  let head := domainMap (domain := domain) ctx
  let body := codomainMap (codomain := codomain) ctx
  let agrees : Section.Compares head arg (arg.pull ctx.geometry.map) := Section.recover_compares head arg
  let selected := selectedBody head body arg (arg.pull ctx.geometry.map) agrees
  let applied := NativeJudgement.apply (.pull tail head.map.value) (movedFunction ctx tail function argument)
    (argument.eliminateAlong ctx.target ctx.geometry.map)
  have read : Section.Compares selected (application fn arg)
      (application (CutFreeJudgement.localize (head.pi body) fn) (arg.pull ctx.geometry.map)) :=
    pi_substitute_apply head body fn _ arg _ (CutFreeJudgement.localize_compares (head.pi body) fn) agrees
  let form := Derivation.pull (.pull tail arg.member) ctx.geometry.map
  exact through (localApplicationFrame ctx tail function argument)
    (through (OrdinaryRightFibreReplay.NativeFrame.convert form selected.iso applied)
      (castValue (.convert form selected.iso applied) (CutFreeJudgement.convert_to_pull selected read)))

end Native

/-- The actual chosen function head and the exact conversion of the original
    argument into that head's domain, together with its recursive replay. -/
structure Plan (ctx : SubstitutionContext) where
  product : SurfaceReading.ProductHead ctx.source
  argument : SurfaceReading ctx.source
  iso : FibrantIso argument.type product.domain
  inside : OrdinaryRightFibreSpines.Plan ctx argument

namespace Plan

variable {ctx : SubstitutionContext}

def applicationReading (product : SurfaceReading.ProductHead ctx.source)
    {argument : SurfaceReading ctx.source} (iso : FibrantIso argument.type product.domain) :
    SurfaceReading ctx.source :=
  product.applyExact (.convert product.head iso argument.term)

variable (plan : Plan ctx)

abbrev reading := applicationReading plan.product plan.iso

def frame : Frame (specialize ctx plan.argument).proof (specialize ctx plan.reading).proof := by
  rw [specialize_proof, specialize_proof]
  exact through (specializeConvert ctx.target ctx.geometry.map plan.product.head plan.iso plan.argument.term.read)
    (applicationFrame ctx plan.product.tail plan.product.term.read
      (.convert plan.product.head plan.iso plan.argument.term.read))

/-- Reuse the scoped leaf replay in its full application context. -/
def replay : OrdinaryRightFibreSpines.Plan ctx plan.reading :=
  ⟨plan.inside.inner, plan.inside.receipt, through plan.inside.frame plan.frame⟩

/-- The entire inferred result, including the formation pulled first along
    the converted argument and then along the mixed context map. -/
theorem reads :
    plan.replay.reduct.inferredMember =
      (InferredMember.mk (plan.product.codomain.reindex (DependentPiSigma.convert plan.iso plan.argument.member).member)
        (application plan.product.member (DependentPiSigma.convert plan.iso plan.argument.member))
        (.pull plan.product.tail (DependentPiSigma.convert plan.iso plan.argument.member).member)).onPullback
        ctx.geometry.map := by
  rw [plan.replay.reads, OrdinaryRightFibreSpines.Plan.source, underSubstitution_inferred_exact,
    ofReading_inferred_exact]
  rfl

end Plan

section Source

variable (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
  (ctx : SubstitutionContext) (function argument : Source .synth ctx.n ctx.source.dimensionCount)

abbrev applySource : Source .synth ctx.n ctx.source.dimensionCount :=
  .apply function (.convert argument)

abbrev written : Written ctx.target ctx.targetDecls .synth :=
  .cut ctx (goal := .synth) (.raw (applySource ctx function argument))

structure Checked where
  plan : Plan ctx
  derives : Derives host recognizer (_decls := ctx.sourceDecls) (applySource ctx function argument) .synth plan.reading

private theorem deriveApplication (fn lhs : SurfaceReading ctx.source)
    (product : SurfaceReading.ProductHead ctx.source) (iso : FibrantIso lhs.type product.domain)
    (functionAt : Derives host recognizer (_decls := ctx.sourceDecls) function .synth fn)
    (chosen : fn.productHead = some product)
    (argumentAt : Derives host recognizer (_decls := ctx.sourceDecls) argument .synth lhs)
    (offered : host.lexical.conversions.query lhs.formation product.head = some iso) :
    Derives host recognizer (_decls := ctx.sourceDecls) (applySource ctx function argument) .synth
      (Plan.applicationReading product iso) := by
  let coerced : SurfaceAt ctx.source product.head :=
    ⟨DependentPiSigma.convert iso lhs.member, .convert product.head iso lhs.term, rfl⟩
  have found : lhs.coerce host.lexical.conversions product.head = some coerced :=
    (lhs.coerce_exact _ _ _).mpr ⟨iso, offered, rfl⟩
  exact .apply functionAt chosen (.convert argumentAt found)

/-- Read the same dependent product head, including rebuilt exposed heads,
    that the unified checker uses for the original written application. -/
def read : Option (Checked host recognizer ctx function argument) :=
  match inferred : run host recognizer ctx.source ctx.sourceDecls function .synth with
  | none => none
  | some fn =>
    match chosen : fn.productHead with
    | none => none
    | some product =>
      match OrdinaryRightFibreSpines.read host recognizer resolve ctx (Spine.parse argument) with
      | none => none
      | some lhs =>
        match offered : host.lexical.conversions.query lhs.reading.formation product.head with
        | none => none
        | some iso =>
          some ⟨⟨product, lhs.reading, iso, lhs.plan⟩,
            deriveApplication host recognizer ctx function argument fn lhs.reading product iso
              ((run_iff host recognizer function .synth fn).mp inferred) chosen lhs.derives offered⟩

def Checked.prefix (packet : Checked host recognizer ctx function argument) :
    NativeTerms.CompiledPrefix host recognizer (written ctx function argument) :=
  ⟨OrdinaryRightFibreSpines.Plan.source packet.plan.reading, packet.plan.replay.reduct,
    by simp only [NativeTerms.compile,
      (run_iff host recognizer (applySource ctx function argument) .synth packet.plan.reading).mpr packet.derives,
      Option.bind_some, NativeTerms.termReading, Option.map_some, OrdinaryRightFibreSpines.Plan.source],
    packet.plan.replay.schedule⟩

def readCut : Option (NativeTerms.CompiledPrefix host recognizer (written ctx function argument)) :=
  (read host recognizer resolve ctx function argument).map (Checked.prefix host recognizer ctx function argument)

/-- Independent source coverage of the argument and the actual checker
    choices suffice even when the function needed its exposed product head. -/
theorem read_complete {fn lhs : SurfaceReading ctx.source}
    {product : SurfaceReading.ProductHead ctx.source} {iso : FibrantIso lhs.type product.domain}
    {spine : Spine argument}
    (functionAt : Derives host recognizer (_decls := ctx.sourceDecls) function .synth fn)
    (chosen : fn.productHead = some product)
    (covered : OrdinaryRightFibreSpines.Covers host recognizer (names := names) ctx spine lhs)
    (offered : host.lexical.conversions.query lhs.formation product.head = some iso)
    (complete : resolve.Complete) :
    ∃ packet, read host recognizer resolve ctx function argument = some packet ∧
      packet.plan.reading = Plan.applicationReading product iso := by
  have gotFunction := (run_iff host recognizer function .synth fn).mpr functionAt
  obtain ⟨⟨inner, checked, innerPlan⟩, readArgument, same⟩ :=
    OrdinaryRightFibreSpines.read_complete host recognizer resolve ctx complete covered
  change inner = lhs at same
  subst inner
  have gotArgument : OrdinaryRightFibreSpines.read host recognizer resolve ctx (Spine.parse argument) =
      some ⟨lhs, checked, innerPlan⟩ :=
    covered.parsed.symm ▸ readArgument
  have whole := deriveApplication host recognizer ctx function argument fn lhs product iso
    functionAt chosen checked offered
  refine ⟨⟨⟨product, lhs, iso, innerPlan⟩, whole⟩, ?_, rfl⟩
  unfold read
  split
  · rename_i absent
    rw [gotFunction] at absent
    contradiction
  · rename_i other accepted
    have same := Option.some.inj (accepted.symm.trans gotFunction)
    subst other
    split
    · rename_i absent
      rw [chosen] at absent
      contradiction
    · rename_i other accepted
      have same := Option.some.inj (accepted.symm.trans chosen)
      subst other
      rw [gotArgument]
      dsimp only
      split
      · rename_i absent
        rw [offered] at absent
        contradiction
      · rename_i other accepted
        have same := Option.some.inj (accepted.symm.trans offered)
        subst other
        rfl

/-- For an already accepted written application, extract its selected head
    and conversion from the derivation. Only the ordinary argument's
    independent source coverage and registration are needed for replay. -/
theorem read_of_checked {result lhs : SurfaceReading ctx.source} {spine : Spine argument}
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls)
      (applySource ctx function argument) .synth result)
    (covered : OrdinaryRightFibreSpines.Covers host recognizer (names := names) ctx spine lhs)
    (complete : resolve.Complete) :
    ∃ packet, read host recognizer resolve ctx function argument = some packet ∧
      packet.plan.reading = result := by
  have exactResult := (run_iff host recognizer (applySource ctx function argument) .synth result).mpr accepted
  change Derives host recognizer (_decls := ctx.sourceDecls) (.apply function (.convert argument)) .synth result at accepted
  cases accepted with
  | apply functionAt chosen argumentAt =>
    cases argumentAt with
    | convert inferred converted =>
      obtain ⟨checked, _, same⟩ := OrdinaryRightFibreSpines.read_complete host recognizer resolve ctx complete covered
      have selectedIsChecked := Option.some.inj
        (((run_iff host recognizer argument .synth _).mpr inferred).symm.trans
          ((run_iff host recognizer argument .synth checked.reading).mpr checked.derives))
      have selectedIsLhs := selectedIsChecked.trans same
      cases selectedIsLhs
      obtain ⟨iso, offered, _⟩ := (SurfaceReading.coerce_exact _ host.lexical.conversions _ _).mp converted
      obtain ⟨packet, readback, _⟩ := read_complete host recognizer resolve ctx function argument
        functionAt chosen covered offered complete
      exact ⟨packet, readback, Option.some.inj
        (((run_iff host recognizer (applySource ctx function argument) .synth packet.plan.reading).mpr
          packet.derives).symm.trans exactResult)⟩

theorem readCut_of_checked {result lhs : SurfaceReading ctx.source} {spine : Spine argument}
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls)
      (applySource ctx function argument) .synth result)
    (covered : OrdinaryRightFibreSpines.Covers host recognizer (names := names) ctx spine lhs)
    (complete : resolve.Complete) :
    ∃ start, readCut host recognizer resolve ctx function argument = some start ∧
      start.reduct.inferredMember = result.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨packet, exposed, same⟩ := read_of_checked host recognizer resolve ctx function argument accepted covered complete
  refine ⟨packet.prefix, ?_, ?_⟩
  · unfold readCut
    rw [exposed]
    rfl
  · change packet.plan.replay.reduct.inferredMember = result.inferredMember.onPullback ctx.geometry.map
    rw [packet.plan.replay.reads, OrdinaryRightFibreSpines.Plan.source, underSubstitution_inferred_exact,
      ofReading_inferred_exact, same]

end Source
end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryApplicationArgumentReplay
