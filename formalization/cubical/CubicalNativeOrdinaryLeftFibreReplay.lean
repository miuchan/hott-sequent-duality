import CubicalNativeOrdinaryRightFibreSpines

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryLeftFibreReplay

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
open OrdinaryRightFibreReplay.NativeFrame (castValue specializeConvert through)
open OrdinaryRightFibreSpines (Spine specialize)
open SimpleFunctions (ReductionPath)

noncomputable section

private theorem specialize_proof (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) :
    (specialize ctx reading).proof =
      (reading.term.read.eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  change (reading.term.read.allowCuts.normalizeCuts.eliminateAlong ctx.target ctx.geometry.map).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]

section Native

variable (ctx : SubstitutionContext) {domain : Small ctx.old} {family : Small domain.family.total}
  (tail : Derivation domain.family.total family) {one : Section domain}
  {two : Section (family.reindex one.member)}
  (right : NativeJudgement false ctx.source two)

abbrev movedDomain := Comparison.canonical domain ctx.geometry.map
abbrev movedFamily := Comparison.canonical family (movedDomain (domain := domain) ctx).map.value

abbrev movedFibreComparison :=
  selectedBody (movedDomain (domain := domain) ctx) (movedFamily (family := family) ctx)
    one (one.pull ctx.geometry.map) (Section.recover_compares (movedDomain (domain := domain) ctx) one)

/-- The original right proof is moved to the literal new fibre over the
    pulled left member by the native dependent family comparison. -/
def rightProof : NativeJudgement false ctx.target
    (CutFreeJudgement.localize (movedFibreComparison (family := family) (one := one) ctx) two) :=
  let head := movedDomain (domain := domain) ctx
  NativeJudgement.localizeProof (movedFibreComparison (family := family) (one := one) ctx) two
    (.pull (.pull tail head.map.value) (one.pull ctx.geometry.map).member)
    (right.eliminateAlong ctx.target ctx.geometry.map)

theorem rightProof_reads : Section.Compares (movedFibreComparison (family := family) (one := one) ctx) two
    (pack (rightProof ctx tail right).allowCuts).member :=
  CutFreeJudgement.localize_compares _ _

theorem rightProof_formation :
    (rightProof ctx tail right).formation =
      .pull (.pull tail (movedDomain (domain := domain) ctx).map.value) (one.pull ctx.geometry.map).member :=
  rfl

variable (left : NativeJudgement false ctx.source one)

/-- Only the left proof object is replaced. Its section is the index of the
    frame, so the moved dependent right proof is literally the same argument. -/
def localPairFrame :
    Frame (left.eliminateAlong ctx.target ctx.geometry.map).allowCuts
      (NativeJudgement.pair (.pull tail (movedDomain (domain := domain) ctx).map.value)
        (left.eliminateAlong ctx.target ctx.geometry.map) (rightProof ctx tail right)).allowCuts :=
  ⟨fun replacement => .pair (.pull tail (movedDomain (domain := domain) ctx).map.value)
      replacement (rightProof ctx tail right).allowCuts,
    rfl, fun move => CompatibleStep.pairLeft _ (rightProof ctx tail right).allowCuts move⟩

theorem localPairFrame_rebuild
    (replacement : NativeJudgement true ctx.target (one.pull ctx.geometry.map)) :
    (localPairFrame ctx tail right left).rebuild replacement =
      .pair (.pull tail (movedDomain (domain := domain) ctx).map.value)
        replacement (rightProof ctx tail right).allowCuts :=
  rfl

/-- The final native specialization converts the rebuilt local dependent
    pair back to the chosen pullback of the original sum. -/
def pairLeftFrame :
    Frame (left.eliminateAlong ctx.target ctx.geometry.map).allowCuts
      ((NativeJudgement.pair tail left right).eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  let head := movedDomain (domain := domain) ctx
  let body := movedFamily (family := family) ctx
  let agrees : Section.Compares head one (one.pull ctx.geometry.map) := Section.recover_compares head one
  let selected := selectedBody head body one (one.pull ctx.geometry.map) agrees
  let localTail := rightProof ctx tail right
  let intro := NativeJudgement.pair (.pull tail head.map.value)
    (left.eliminateAlong ctx.target ctx.geometry.map) localTail
  have read : Section.Compares (head.sigma body) (pairTerm one two)
      (pairTerm (one.pull ctx.geometry.map) (CutFreeJudgement.localize selected two)) :=
    sigma_substitute_pair head body one _ two _ agrees (CutFreeJudgement.localize_compares selected two)
  let form := Derivation.pull (.sigma left.formation tail) ctx.geometry.map
  let iso := (head.sigma body).iso
  exact through (localPairFrame ctx tail right left)
    (through (OrdinaryRightFibreReplay.NativeFrame.convert form iso intro)
      (castValue (.convert form iso intro) (CutFreeJudgement.convert_to_pull (head.sigma body) read)))

end Native

/-- Retain the actual converted left and the right judgment in its selected
    dependent fibre. The recursive ordinary witness is scoped at the left. -/
structure Plan (ctx : SubstitutionContext) where
  domain : Small ctx.old
  family : Small domain.family.total
  head : Derivation ctx.old domain
  tail : Derivation domain.family.total family
  left : SurfaceReading ctx.source
  iso : FibrantIso left.type domain
  right : SurfaceAt ctx.source (.pull tail (DependentPiSigma.convert iso left.member).member)
  inside : OrdinaryRightFibreSpines.Plan ctx left

namespace Plan

variable {ctx : SubstitutionContext} (plan : Plan ctx)

def pairReading {domain : Small ctx.old} {family : Small domain.family.total}
    (head : Derivation ctx.old domain) (tail : Derivation domain.family.total family)
    {left : SurfaceReading ctx.source} (iso : FibrantIso left.type domain)
    (right : SurfaceAt ctx.source (.pull tail (DependentPiSigma.convert iso left.member).member)) :
    SurfaceReading ctx.source :=
  .ofDecorated (.pair tail (.convert head iso left.term) right.term)

abbrev reading := pairReading plan.head plan.tail plan.iso plan.right

def frame : Frame (specialize ctx plan.left).proof (specialize ctx plan.reading).proof := by
  rw [specialize_proof, specialize_proof]
  exact through (specializeConvert ctx.target ctx.geometry.map plan.head plan.iso plan.left.term.read)
    (pairLeftFrame ctx plan.tail plan.right.term.read (.convert plan.head plan.iso plan.left.term.read))

def occurrence : Located replayRoot (specialize ctx plan.reading).proof :=
  let here := plan.inside.occurrence
  ⟨here.context, here.count, here.scope, here.type, here.member, here.proof, here.marked,
    through here.frame plan.frame⟩

def reduct : NativeCutProof ctx.target := pack (plan.frame.rebuild plan.inside.reduct.proof)

private theorem unpack_step {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
    {before after : NativeJudgement true scope a}
    (step : NativeCutProof.Compatible Integrated.searchRoots (pack before) (pack after)) :
    CompatibleStep Integrated.searchRoots before after := by
  cases step with
  | atProof moved => exact moved

theorem contextual_step : Integrated.Exact (specialize ctx plan.reading) plan.reduct := by
  apply Integrated.exact_iff_compatible.mpr
  have moved : CompatibleStep Integrated.searchRoots
      (plan.frame.rebuild (specialize ctx plan.left).proof) plan.reduct.proof :=
    plan.frame.carry (unpack_step (Integrated.exact_iff_compatible.mp plan.inside.contextual_step))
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

private structure VisibleSigma {c : Presheaf.{0}} (reading : Lexical.TypeReading c) where
  domain : Small c
  family : Small domain.family.total
  head : Derivation c domain
  tail : Derivation domain.family.total family
  reads : reading.expected = ⟨domain.sigma family, .sigma head tail⟩

private def visibleSigma {c : Presheaf.{0}} : (reading : Lexical.TypeReading c) → Option (VisibleSigma reading)
  | ⟨⟨_, .sigma head tail⟩, _⟩ => some ⟨_, _, head, tail, rfl⟩
  | _ => none

section Source

variable (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
  (ctx : SubstitutionContext)
  (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
  (left : Source .synth ctx.n ctx.source.dimensionCount)
  (right : Source .check ctx.n ctx.source.dimensionCount)

abbrev pairSource : Source .synth ctx.n ctx.source.dimensionCount :=
  .ascribe type (.pair (.convert left) right)

abbrev written : Written ctx.target ctx.targetDecls .synth :=
  .cut ctx (goal := .synth) (.raw (pairSource ctx type left right))

structure Checked where
  plan : Plan ctx
  derives : Derives host recognizer (_decls := ctx.sourceDecls) (pairSource ctx type left right) .synth plan.reading

private theorem derivePair (reading : Lexical.TypeReading ctx.old) (selected : VisibleSigma reading)
    (lhs : SurfaceReading ctx.source) (iso : FibrantIso lhs.type selected.domain)
    (rhs : SurfaceAt ctx.source (.pull selected.tail (DependentPiSigma.convert iso lhs.member).member))
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) reading)
    (leftAt : Derives host recognizer (_decls := ctx.sourceDecls) left .synth lhs)
    (offered : host.lexical.conversions.query lhs.formation selected.head = some iso)
    (rightAt : Derives host recognizer (_decls := ctx.sourceDecls) right
      (.check ⟨⟨_, .pull selected.tail (DependentPiSigma.convert iso lhs.member).member⟩, none⟩) rhs) :
    Derives host recognizer (_decls := ctx.sourceDecls) (pairSource ctx type left right) .synth
      (Plan.pairReading selected.head selected.tail iso rhs) := by
  obtain ⟨⟨total, original⟩, metadata⟩ := reading
  obtain ⟨domain, family, head, tail, fits⟩ := selected
  change ExpectedType.mk total original = ⟨domain.sigma family, .sigma head tail⟩ at fits
  have totalEq := (ExpectedType.mk.inj fits).1
  subst total
  have originalEq := eq_of_heq (ExpectedType.mk.inj fits).2
  subst original
  let goal : Lexical.TypeReading ctx.old := ⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩
  let coerced : SurfaceAt ctx.source head :=
    ⟨DependentPiSigma.convert iso lhs.member, .convert head iso lhs.term, rfl⟩
  have coerceStep : lhs.coerce host.lexical.conversions head = some coerced :=
    (lhs.coerce_exact _ _ _).mpr ⟨iso, offered, rfl⟩
  exact Derives.ascribe formed
    (Derives.pair (goal := goal) (site := Lexical.IntroductionSite.direct) rfl (.convert leftAt coerceStep) rightAt)

/-- Inspect the left, use the actual host conversion, and check right at the
    exact dependent type selected by the converted left member. -/
def read : Option (Checked host recognizer ctx type left right) :=
  match formed : run host recognizer ctx.source ctx.sourceDecls type (.russell .formation) with
  | none => none
  | some reading =>
    match visibleSigma reading with
    | none => none
    | some selected =>
      match OrdinaryRightFibreSpines.read host recognizer resolve ctx (Spine.parse left) with
      | none => none
      | some lhs =>
        match offered : host.lexical.conversions.query lhs.reading.formation selected.head with
        | none => none
        | some iso =>
          let selectedFibre := Derivation.pull selected.tail (DependentPiSigma.convert iso lhs.reading.member).member
          match checked : run host recognizer ctx.source ctx.sourceDecls right (.check ⟨⟨_, selectedFibre⟩, none⟩) with
          | none => none
          | some rhs =>
            some ⟨⟨selected.domain, selected.family, selected.head, selected.tail, lhs.reading, iso, rhs, lhs.plan⟩,
              derivePair host recognizer ctx type left right reading selected lhs.reading iso rhs
                ((run_iff host recognizer type (.russell .formation) reading).mp formed) lhs.derives offered
                ((run_iff host recognizer right (.check ⟨⟨_, selectedFibre⟩, none⟩) rhs).mp checked)⟩

def Checked.prefix (packet : Checked host recognizer ctx type left right) :
    NativeTerms.CompiledPrefix host recognizer (written ctx type left right) :=
  ⟨packet.plan.source, packet.plan.reduct,
    by simp only [NativeTerms.compile,
      (run_iff host recognizer (pairSource ctx type left right) .synth packet.plan.reading).mpr packet.derives,
      Option.bind_some, NativeTerms.termReading, Option.map_some],
    packet.plan.schedule⟩

def readCut : Option (NativeTerms.CompiledPrefix host recognizer (written ctx type left right)) :=
  (read host recognizer resolve ctx type left right).map (Checked.prefix host recognizer ctx type left right)

/-- The generated left spine, chosen conversion, and independent right
    checking judgment at the converted member suffice for automatic replay. -/
theorem read_complete {domain : Small ctx.old} {family : Small domain.family.total}
    {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain.sigma family, .sigma head tail⟩)}
    {lhs : SurfaceReading ctx.source} {iso : FibrantIso lhs.type domain} {spine : Spine left}
    {rhs : SurfaceAt ctx.source (.pull tail (DependentPiSigma.convert iso lhs.member).member)}
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩)
    (covered : OrdinaryRightFibreSpines.Covers host recognizer (names := names) ctx spine lhs)
    (offered : host.lexical.conversions.query lhs.formation head = some iso)
    (rightAt : Derives host recognizer (_decls := ctx.sourceDecls) right
      (.check ⟨⟨_, .pull tail (DependentPiSigma.convert iso lhs.member).member⟩, none⟩) rhs)
    (complete : resolve.Complete) :
    ∃ packet, read host recognizer resolve ctx type left right = some packet ∧
      packet.plan.reading = Plan.pairReading head tail iso rhs := by
  have actual := (run_iff host recognizer type (.russell .formation)
    ⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩).mpr formed
  obtain ⟨⟨inner, checked, innerPlan⟩, readLeft, same⟩ :=
    OrdinaryRightFibreSpines.read_complete host recognizer resolve ctx complete covered
  change inner = lhs at same
  subst inner
  have gotLeft : OrdinaryRightFibreSpines.read host recognizer resolve ctx (Spine.parse left) =
      some ⟨lhs, checked, innerPlan⟩ :=
    covered.parsed.symm ▸ readLeft
  have gotRight := (run_iff host recognizer right
    (.check ⟨⟨_, .pull tail (DependentPiSigma.convert iso lhs.member).member⟩, none⟩) rhs).mpr rightAt
  have whole := derivePair host recognizer ctx type left right _ ⟨domain, family, head, tail, rfl⟩
    lhs iso rhs formed checked offered rightAt
  refine ⟨⟨⟨domain, family, head, tail, lhs, iso, rhs, innerPlan⟩, whole⟩, ?_, rfl⟩
  unfold read
  split
  · rename_i absent
    rw [actual] at absent
    contradiction
  · rename_i other accepted
    have same := Option.some.inj (accepted.symm.trans actual)
    subst other
    dsimp only [visibleSigma]
    rw [gotLeft]
    dsimp only
    split
    · rename_i absent
      rw [offered] at absent
      contradiction
    · rename_i other accepted
      have same := Option.some.inj (accepted.symm.trans offered)
      subst other
      split
      · rename_i absent
        rw [gotRight] at absent
        contradiction
      · rename_i other accepted
        have same := Option.some.inj (accepted.symm.trans gotRight)
        subst other
        rfl

theorem readCut_complete {domain : Small ctx.old} {family : Small domain.family.total}
    {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain.sigma family, .sigma head tail⟩)}
    {lhs : SurfaceReading ctx.source} {iso : FibrantIso lhs.type domain} {spine : Spine left}
    {rhs : SurfaceAt ctx.source (.pull tail (DependentPiSigma.convert iso lhs.member).member)}
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩)
    (covered : OrdinaryRightFibreSpines.Covers host recognizer (names := names) ctx spine lhs)
    (offered : host.lexical.conversions.query lhs.formation head = some iso)
    (rightAt : Derives host recognizer (_decls := ctx.sourceDecls) right
      (.check ⟨⟨_, .pull tail (DependentPiSigma.convert iso lhs.member).member⟩, none⟩) rhs)
    (complete : resolve.Complete) :
    ∃ start, readCut host recognizer resolve ctx type left right = some start := by
  obtain ⟨packet, actual, _⟩ := read_complete host recognizer resolve ctx type left right
    formed covered offered rightAt complete
  refine ⟨packet.prefix, ?_⟩
  unfold readCut
  rw [actual]
  rfl

end Source
end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryLeftFibreReplay
