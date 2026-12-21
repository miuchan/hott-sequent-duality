import CubicalDependentCutElimination

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

namespace Raw

def CutFreeSyntax : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} → Raw scope → Prop
  | _, _, _, .given _ _ | _, _, _, .variable _ _ => True
  | _, _, _, .lambda _ body | _, _, _, .pathAbstract body => body.CutFreeSyntax
  | _, _, _, .apply _ _ left right | _, _, _, .pair _ _ left right => left.CutFreeSyntax ∧ right.CutFreeSyntax
  | _, _, _, .first _ _ target | _, _, _, .second _ _ target | _, _, _, .ascribe _ target
    | _, _, _, .unglue target | _, _, _, .pathApply target _ => target.CutFreeSyntax
  | _, _, _, .pathAbstractAt _ low high body => low.CutFreeSyntax ∧ high.CutFreeSyntax ∧ body.CutFreeSyntax
  | _, _, _, .glue _ _ base onFace => base.CutFreeSyntax ∧ onFace.CutFreeSyntax
  | _, _, _, .ascribeRussell _ _ code value => code.CutFreeSyntax ∧ value.CutFreeSyntax
  | _, _, _, .compose _ cap walls => cap.CutFreeSyntax ∧ ∀ i, (walls i).CutFreeSyntax
  | _, _, _, .substitute _ _ _ => False

end Raw

namespace Judgement

def quoteCutFree :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} →
    (proof : Judgement scope member) → proof.CutFree → Raw scope
  | _, _, _, _, _, .supplied form member, _ => .given form member
  | _, _, _, _, _, .variable scope index, _ => .variable scope index
  | _, _, _, _, _, .lambda form body, ready => .lambda form (body.quoteCutFree ready)
  | _, _, _, _, _, .apply form fn arg, ready =>
    .apply arg.formation form (fn.quoteCutFree ready.1) (arg.quoteCutFree ready.2)
  | _, _, _, _, _, .pair form left right, ready =>
    .pair left.formation form (left.quoteCutFree ready.1) (right.quoteCutFree ready.2)
  | _, _, _, _, _, .first (bodyType := bodyType) form fromPair, ready =>
    .first form (.given bodyType) (fromPair.quoteCutFree ready)
  | _, _, _, _, _, .second (domain := domain) form fromPair, ready =>
    .second (.given domain) form (fromPair.quoteCutFree ready)
  | _, _, _, _, _, .convert form _ proof, ready => .ascribe form (proof.quoteCutFree ready)
  | _, _, _, _, _, .substitute _ _, impossible => False.elim impossible

theorem quoteCutFree_noCut {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : Judgement scope member) :
    ∀ ready : proof.CutFree, (proof.quoteCutFree ready).CutFreeSyntax := by
  induction proof with
  | supplied _ _ | «variable» _ _ => intro _; trivial
  | lambda _ _ ih => exact ih
  | apply _ _ _ left right | pair _ _ _ left right => exact fun ready => ⟨left ready.1, right ready.2⟩
  | first _ _ ih | second _ _ ih | convert _ _ _ ih => exact ih
  | substitute _ _ _ => exact fun impossible => False.elim impossible

/-- These are precisely the conversion choices requested to replay
the given proof. Identity requests are induced by inserted annotations. -/
def SupportsReadback (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → Judgement scope member → Prop
  | _, _, _, _, _, .supplied _ _ | _, _, _, _, _, .variable _ _ => True
  | _, _, _, _, _, .lambda _ body => body.SupportsReadback registry
  | _, _, _, _, _, .apply (domain := domain) (bodyType := bodyType) form fn arg =>
    fn.SupportsReadback registry ∧ arg.SupportsReadback registry ∧
      registry.query fn.formation (.pi arg.formation form) = some (FibrantIso.identity (domain.pi bodyType)) ∧
      registry.query arg.formation arg.formation = some (FibrantIso.identity domain)
  | _, _, _, _, _, .pair (domain := domain) (bodyType := bodyType) (first := actual) form left right =>
    left.SupportsReadback registry ∧ right.SupportsReadback registry ∧
      registry.query left.formation left.formation = some (FibrantIso.identity domain) ∧
      registry.query right.formation (.pull form actual.member) = some (FibrantIso.identity (bodyType.reindex actual.member))
  | _, _, _, _, _, .first (domain := domain) (bodyType := bodyType) form child =>
    child.SupportsReadback registry ∧
      registry.query child.formation (.sigma form (.given bodyType)) = some (FibrantIso.identity (domain.sigma bodyType))
  | _, _, _, _, _, .second (domain := domain) (bodyType := bodyType) form child =>
    child.SupportsReadback registry ∧
      registry.query child.formation (.sigma (.given domain) form) = some (FibrantIso.identity (domain.sigma bodyType))
  | _, _, _, _, _, .convert form iso child =>
    child.SupportsReadback registry ∧ registry.query child.formation form = some iso
  | _, _, _, _, _, .substitute _ _ => False

private def asTyped {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} (proof : Judgement scope member) : Typed scope :=
  ⟨type, ⟨member, proof⟩⟩

private theorem chosen {context : Presheaf.{0}} {scope : Telescope context count} {before after : Small context}
    {member : Section before} {proof : Judgement scope member}
    {old : Derivation context before} (same : proof.formation = old)
    {form : Derivation context after} {iso : FibrantIso before after}
    {registry : Conversions} (query : registry.query old form = some iso) :
    (asTyped proof).coerceTo registry form = some ⟨DependentPiSigma.convert iso member, .convert form iso proof⟩ := by
  change (registry.query proof.formation form).map _ = _
  rw [same, query]
  rfl

private def identityProof {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} (proof : Judgement scope member) (form : Derivation context type) :
    Judgement scope member :=
  .convert form (FibrantIso.identity type) proof

theorem quoteCutFree_elaborates {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : Judgement scope member) (registry : Conversions) :
    ∀ ready : proof.CutFree, proof.SupportsReadback registry →
      ∃ result : Judgement scope member, result.formation = proof.formation ∧
        Elaborates registry (proof.quoteCutFree ready) (asTyped result) := by
  induction proof with
  | supplied form member =>
    intro _ _
    exact ⟨.supplied form member, rfl, .given form member⟩
  | «variable» scope index =>
    intro _ _
    exact ⟨.variable scope index, rfl, .variable scope index⟩
  | lambda form body ih =>
    intro ready readings
    obtain ⟨closed, next, checked⟩ := ih ready readings
    exact ⟨.lambda form closed, congrArg (Derivation.pi form) next, .lambda form checked⟩
  | apply form fn arg ihFn ihArg =>
    intro ready readings
    obtain ⟨checkedFn, sameFn, readFn⟩ := ihFn ready.1 readings.1
    obtain ⟨checkedArg, sameArg, readArg⟩ := ihArg ready.2 readings.2.1
    have fnFits := chosen sameFn readings.2.2.1
    have argFits := chosen sameArg readings.2.2.2
    exact ⟨.apply form (identityProof checkedFn (.pi arg.formation form)) (identityProof checkedArg arg.formation),
      rfl, .apply arg.formation form readFn readArg fnFits argFits⟩
  | pair form left right ihLeft ihRight =>
    intro ready readings
    obtain ⟨checkedFirst, sameFirst, readFirst⟩ := ihLeft ready.1 readings.1
    obtain ⟨checkedSecond, sameSecond, readSecond⟩ := ihRight ready.2 readings.2.1
    have chooseFirst := chosen sameFirst readings.2.2.1
    have chooseSecond := chosen sameSecond readings.2.2.2
    exact ⟨.pair form (identityProof checkedFirst left.formation)
      (identityProof checkedSecond (.pull form _)), rfl,
      .pair left.formation form readFirst readSecond chooseFirst chooseSecond⟩
  | first form pair ih =>
    intro ready readings
    obtain ⟨checkedPair, samePair, readPair⟩ := ih ready readings.1
    exact ⟨.first form (identityProof checkedPair (.sigma form (.given _))), rfl,
      .first form (.given _) readPair (chosen samePair readings.2)⟩
  | second form pair ih =>
    intro ready readings
    obtain ⟨checkedPair, samePair, readPair⟩ := ih ready readings.1
    exact ⟨.second form (identityProof checkedPair (.sigma (.given _) form)), rfl,
      .second (.given _) form readPair (chosen samePair readings.2)⟩
  | substitute _ _ _ =>
    intro impossible _
    exact False.elim impossible
  | convert form iso proof ih =>
    intro ready readings
    obtain ⟨checked, same, read⟩ := ih ready readings.1
    exact ⟨.convert form iso checked, rfl, .ascribe form read (chosen same readings.2)⟩

theorem quoteCutFree_recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : Judgement scope member) (registry : Conversions)
    (cutFree : proof.CutFree) (ready : proof.SupportsReadback registry) :
    ∃ result, (proof.quoteCutFree cutFree).infer registry = some result ∧
      result.inferredMember = (asTyped proof).inferredMember := by
  obtain ⟨result, form, good⟩ := proof.quoteCutFree_elaborates registry cutFree ready
  exact ⟨asTyped result, (Raw.infer_iff _ _ _).mpr good, congrArg (InferredMember.mk type member) form⟩

end Judgement

namespace Raw

def quoteAfterCutElimination {context : Presheaf.{0}} {scope : Telescope context count}
    (term : Raw scope) (registry : Conversions) : Option (Raw scope) :=
  (term.eliminateCuts registry).map
    (fun checked => checked.val.checked.derivation.quoteCutFree checked.property)

theorem quoteAfterCutElimination_recheck {context : Presheaf.{0}} {scope : Telescope context count}
    (term : Raw scope) (registry : Conversions) {input : Typed scope}
    (accepted : term.infer registry = some input)
    (available : input.eliminateCuts.val.checked.derivation.SupportsReadback registry) :
    ∃ written after, term.quoteAfterCutElimination registry = some written ∧ written.CutFreeSyntax ∧
      written.infer registry = some after ∧ after.inferredMember = input.inferredMember := by
  let reduced := input.eliminateCuts
  let written := reduced.val.checked.derivation.quoteCutFree reduced.property
  have result : term.quoteAfterCutElimination registry = some written := by
    unfold quoteAfterCutElimination eliminateCuts
    rw [accepted, Option.map_some, Option.map_some]
  obtain ⟨after, reads, same⟩ :=
    reduced.val.checked.derivation.quoteCutFree_recheck registry reduced.property available
  exact ⟨written, after, result, reduced.val.checked.derivation.quoteCutFree_noCut reduced.property,
    reads, same.trans input.eliminateCuts_reading⟩

end Raw

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
