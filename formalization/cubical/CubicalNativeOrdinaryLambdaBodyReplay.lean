import CubicalNativeOrdinaryRightFibreSpines

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryLambdaBodyReplay

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open NativeCutProof (Step ofReading)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame Located)
open NativeJudgement (CompatibleStep)
open OrdinaryRightFibreReplay.Plan (replayRoot)
open OrdinaryRightFibreReplay.NativeFrame (castValue specializeConvert)
open OrdinaryRightFibreSpines (Spine specialize)
open SimpleFunctions (ReductionPath)

noncomputable section

private def composeFrame
    {c₁ c₂ c₃ : Presheaf.{0}} {n₁ n₂ n₃ : Nat}
    {s₁ : Telescope c₁ n₁} {s₂ : Telescope c₂ n₂} {s₃ : Telescope c₃ n₃}
    {A₁ : Small c₁} {A₂ : Small c₂} {A₃ : Small c₃}
    {a₁ : Section A₁} {a₂ : Section A₂} {a₃ : Section A₃}
    {p₁ : NativeJudgement true s₁ a₁} {p₂ : NativeJudgement true s₂ a₂} {p₃ : NativeJudgement true s₃ a₃}
    (first : Frame p₁ p₂) (next : Frame p₂ p₃) : Frame p₁ p₃ :=
  ⟨fun original => next.rebuild (first.rebuild original),
    (congrArg next.rebuild first.original).trans next.original,
    fun step => next.carry (first.carry step)⟩

/-- The scope and mixed code obtained by extending the actual mixed cut
    with the dependent λ binder selected by formation inference. -/
def binder (ctx : SubstitutionContext) {domain : Small ctx.old} (head : Derivation ctx.old domain) :
    SubstitutionContext :=
  ctx.termBinder head (.pull head ctx.geometry.map) (Comparison.canonical domain ctx.geometry.map)

@[simp] theorem binder_code (ctx : SubstitutionContext) {domain : Small ctx.old}
    (head : Derivation ctx.old domain) :
    (binder ctx head).geometry.code = ctx.geometry.code.underTerm domain :=
  rfl

private theorem specialize_proof (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) :
    (specialize ctx reading).proof =
      (reading.term.read.eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  change (reading.term.read.allowCuts.normalizeCuts.eliminateAlong ctx.target ctx.geometry.map).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]

/-- Follow the actual native specialization of λ, including the
    comparison between the product of pulled families and the pulled product. -/
def lambdaFrame (ctx : SubstitutionContext) {domain : Small ctx.old} {family : Small domain.family.total}
    (head : Derivation ctx.old domain) {value : Section family}
    (body : NativeJudgement false (.term ctx.source domain) value) :
    Frame (body.eliminateAlong (binder ctx head).target (binder ctx head).geometry.map).allowCuts
      ((NativeJudgement.lambda head body).eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  let headMap := Comparison.canonical domain ctx.geometry.map
  let tailMap := Comparison.canonical family headMap.map.value
  let child := body.eliminateAlong (binder ctx head).target (binder ctx head).geometry.map
  let localHead := Derivation.pull head ctx.geometry.map
  let introduction := NativeJudgement.lambda localHead child
  let compared := headMap.pi tailMap
  have agrees : Section.Compares compared (DependentPiSigma.lambda value)
      (DependentPiSigma.lambda (value.pull headMap.map.value)) :=
    pi_substitute_lambda headMap tailMap value _ (Section.recover_compares tailMap value)
  let selectedForm := Derivation.pull (.pi head body.formation) ctx.geometry.map
  let introFrame : Frame child.allowCuts introduction.allowCuts :=
    ⟨NativeJudgement.lambda localHead, rfl, CompatibleStep.lambda localHead⟩
  exact composeFrame introFrame (composeFrame
    (OrdinaryRightFibreReplay.NativeFrame.convert selectedForm compared.iso introduction)
    (castValue (.convert selectedForm compared.iso introduction)
      (CutFreeJudgement.convert_to_pull compared agrees)))

/-- Retain a scoped supported body and the original chosen codomain conversion. -/
structure Plan (ctx : SubstitutionContext) where
  domain : Small ctx.old
  family : Small domain.family.total
  head : Derivation ctx.old domain
  tail : Derivation domain.family.total family
  body : SurfaceReading (binder ctx head).source
  iso : FibrantIso body.type family
  under : OrdinaryRightFibreSpines.Plan (binder ctx head) body

namespace Plan

variable {ctx : SubstitutionContext} (plan : Plan ctx)

def lambdaReading (ctx : SubstitutionContext) {domain : Small ctx.old} {family : Small domain.family.total}
    (head : Derivation ctx.old domain) (tail : Derivation domain.family.total family)
    {body : SurfaceReading (binder ctx head).source} (iso : FibrantIso body.type family) :
    SurfaceReading ctx.source :=
  .ofDecorated (.lambda head (.convert tail iso body.term))

abbrev reading := lambdaReading ctx plan.head plan.tail plan.iso

def frame : Frame (specialize (binder ctx plan.head) plan.body).proof (specialize ctx plan.reading).proof := by
  rw [specialize_proof, specialize_proof]
  exact composeFrame (specializeConvert (binder ctx plan.head).target (binder ctx plan.head).geometry.map
    plan.tail plan.iso plan.body.term.read)
    (lambdaFrame ctx plan.head (.convert plan.tail plan.iso plan.body.term.read))

/-- The final occurrence lies at the actual extended telescope, and it
    retains all dependent right fields that precede it inside the body. -/
def occurrence : Located replayRoot (specialize ctx plan.reading).proof :=
  let here := plan.under.occurrence
  ⟨here.context, here.count, here.scope, here.type, here.member, here.proof, here.marked,
    composeFrame here.frame plan.frame⟩

def reduct : NativeCutProof ctx.target := pack (plan.frame.rebuild plan.under.reduct.proof)

private theorem unpack_step {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
    {before after : NativeJudgement true scope a}
    (step : NativeCutProof.Compatible Integrated.searchRoots (pack before) (pack after)) :
    CompatibleStep Integrated.searchRoots before after := by
  cases step with
  | atProof moved => exact moved

theorem contextual_step : Integrated.Exact (specialize ctx plan.reading) plan.reduct := by
  apply Integrated.exact_iff_compatible.mpr
  have moved : CompatibleStep Integrated.searchRoots
      (plan.frame.rebuild (specialize (binder ctx plan.head) plan.body).proof) plan.reduct.proof :=
    plan.frame.carry (unpack_step (Integrated.exact_iff_compatible.mp plan.under.contextual_step))
  rw [plan.frame.original] at moved
  exact .atProof moved

abbrev source : NativeCutProof ctx.target :=
  (ofReading plan.reading).underSubstitution ctx.target ctx.geometry.code

theorem schedule : ReductionPath Integrated.Exact plan.source plan.reduct := by
  have structural : ReductionPath Step plan.source (specialize ctx plan.reading) :=
    (ofReading plan.reading).structuralSpecialization_reaches ctx.target ctx.geometry.code
  exact (structural.lift id (fun step => .single (.inl (.inl (.inl step))))).trans (.single plan.contextual_step)

theorem reads : plan.reduct.inferredMember = plan.source.inferredMember :=
  (Integrated.trace_reads plan.schedule).symm

end Plan

private structure VisiblePi {c : Presheaf.{0}} (reading : Lexical.TypeReading c) where
  domain : Small c
  family : Small domain.family.total
  head : Derivation c domain
  tail : Derivation domain.family.total family
  reads : reading.expected = ⟨domain.pi family, .pi head tail⟩

private def visiblePi {c : Presheaf.{0}} : (reading : Lexical.TypeReading c) → Option (VisiblePi reading)
  | ⟨⟨_, .pi head tail⟩, _⟩ => some ⟨_, _, head, tail, rfl⟩
  | _ => none

section Source

variable (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
  (ctx : SubstitutionContext)
  (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
  (body : Source .synth (ctx.n + 1) ctx.source.dimensionCount)

abbrev lambdaSource : Source .synth ctx.n ctx.source.dimensionCount :=
  .ascribe type (.lambda (.convert body))

abbrev written : Written ctx.target ctx.targetDecls .synth :=
  .cut ctx (goal := .synth) (.raw (lambdaSource ctx type body))

structure Checked where
  plan : Plan ctx
  derives : Derives host recognizer (_decls := ctx.sourceDecls) (lambdaSource ctx type body) .synth plan.reading

private theorem deriveLambda (reading : Lexical.TypeReading ctx.old) (selected : VisiblePi reading)
    (inside : SurfaceReading (binder ctx selected.head).source)
    (iso : FibrantIso inside.type selected.family)
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) reading)
    (checked : Derives host recognizer (_decls := (binder ctx selected.head).sourceDecls) body .synth inside)
    (offered : host.lexical.conversions.query inside.formation selected.tail = some iso) :
    Derives host recognizer (_decls := ctx.sourceDecls) (lambdaSource ctx type body) .synth
      (Plan.lambdaReading ctx selected.head selected.tail iso) := by
  obtain ⟨⟨total, original⟩, metadata⟩ := reading
  obtain ⟨domain, family, head, tail, fits⟩ := selected
  change ExpectedType.mk total original = ⟨domain.pi family, .pi head tail⟩ at fits
  have totalEq := (ExpectedType.mk.inj fits).1
  subst total
  have originalEq := eq_of_heq (ExpectedType.mk.inj fits).2
  subst original
  let goal : Lexical.TypeReading ctx.old := ⟨⟨domain.pi family, .pi head tail⟩, metadata⟩
  let coerced : SurfaceAt (binder ctx head).source tail :=
    ⟨DependentPiSigma.convert iso inside.member, .convert tail iso inside.term, rfl⟩
  have coerceStep : inside.coerce host.lexical.conversions tail = some coerced :=
    (inside.coerce_exact _ _ _).mpr ⟨iso, offered, rfl⟩
  exact Derives.ascribe formed
    (Derives.lambda (goal := goal) (site := Lexical.IntroductionSite.direct) rfl (.convert checked coerceStep))

/-- Use actual Π formation to decide the binder before reading the recursive
    body. The registry is asked for the inferred body's actual codomain. -/
def read : Option (Checked host recognizer ctx type body) :=
  match formed : run host recognizer ctx.source ctx.sourceDecls type (.russell .formation) with
  | none => none
  | some reading =>
    match visiblePi reading with
    | none => none
    | some selected =>
      match OrdinaryRightFibreSpines.read host recognizer resolve (binder ctx selected.head) (Spine.parse body) with
      | none => none
      | some inside =>
        match offered : host.lexical.conversions.query inside.reading.formation selected.tail with
        | none => none
        | some iso =>
          some ⟨⟨selected.domain, selected.family, selected.head, selected.tail, inside.reading, iso, inside.plan⟩,
            deriveLambda host recognizer ctx type body reading selected inside.reading iso
              ((run_iff host recognizer type (.russell .formation) reading).mp formed) inside.derives offered⟩

def Checked.prefix (packet : Checked host recognizer ctx type body) :
    NativeTerms.CompiledPrefix host recognizer (written ctx type body) :=
  ⟨packet.plan.source, packet.plan.reduct,
    by simp only [NativeTerms.compile,
      (run_iff host recognizer (lambdaSource ctx type body) .synth packet.plan.reading).mpr packet.derives,
      Option.bind_some, NativeTerms.termReading, Option.map_some],
    packet.plan.schedule⟩

def readCut : Option (NativeTerms.CompiledPrefix host recognizer (written ctx type body)) :=
  (read host recognizer resolve ctx type body).map (Checked.prefix host recognizer ctx type body)

/-- The original λ is accepted at its selected full dependent product. An
    independently covered body and the chosen conversion into its codomain
    suffice for the automatic mixed-cut reader. -/
theorem read_complete {domain : Small ctx.old} {family : Small domain.family.total}
    {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi family, .pi head tail⟩)}
    {inside : SurfaceReading (binder ctx head).source} {iso : FibrantIso inside.type family}
    {spine : Spine body}
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.pi family, .pi head tail⟩, metadata⟩)
    (covered : OrdinaryRightFibreSpines.Covers host recognizer (names := names) (binder ctx head) spine inside)
    (offered : host.lexical.conversions.query inside.formation tail = some iso)
    (complete : resolve.Complete) :
    ∃ packet, read host recognizer resolve ctx type body = some packet ∧
      packet.plan.reading = Plan.lambdaReading ctx head tail iso := by
  have actual := (run_iff host recognizer type (.russell .formation)
    ⟨⟨domain.pi family, .pi head tail⟩, metadata⟩).mpr formed
  obtain ⟨⟨inner, checked, innerPlan⟩, readBody, same⟩ :=
    OrdinaryRightFibreSpines.read_complete host recognizer resolve (binder ctx head) complete covered
  change inner = inside at same
  subst inner
  have gotBody : OrdinaryRightFibreSpines.read host recognizer resolve (binder ctx head) (Spine.parse body) =
      some ⟨inside, checked, innerPlan⟩ :=
    covered.parsed.symm ▸ readBody
  have whole := deriveLambda host recognizer ctx type body _ ⟨domain, family, head, tail, rfl⟩
    inside iso formed checked offered
  refine ⟨⟨⟨domain, family, head, tail, inside, iso, innerPlan⟩, whole⟩, ?_, rfl⟩
  unfold read
  split
  · rename_i absent
    rw [actual] at absent
    contradiction
  · rename_i other accepted
    have same := Option.some.inj (accepted.symm.trans actual)
    subst other
    dsimp only [visiblePi]
    rw [gotBody]
    dsimp only
    split
    · rename_i absent
      rw [offered] at absent
      contradiction
    · rename_i other accepted
      have same := Option.some.inj (accepted.symm.trans offered)
      subst other
      rfl

theorem readCut_complete {domain : Small ctx.old} {family : Small domain.family.total}
    {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi family, .pi head tail⟩)}
    {inside : SurfaceReading (binder ctx head).source} {iso : FibrantIso inside.type family}
    {spine : Spine body}
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.pi family, .pi head tail⟩, metadata⟩)
    (covered : OrdinaryRightFibreSpines.Covers host recognizer (names := names) (binder ctx head) spine inside)
    (offered : host.lexical.conversions.query inside.formation tail = some iso)
    (complete : resolve.Complete) :
    ∃ start, readCut host recognizer resolve ctx type body = some start := by
  obtain ⟨packet, actual, _⟩ := read_complete host recognizer resolve ctx type body formed covered offered complete
  refine ⟨packet.prefix, ?_⟩
  unfold readCut
  rw [actual]
  rfl

end Source
end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryLambdaBodyReplay
