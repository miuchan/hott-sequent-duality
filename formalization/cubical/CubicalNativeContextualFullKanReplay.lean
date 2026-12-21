import CubicalNativeOrdinaryCompositionalContexts

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualFullKanReplay

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open ExtendedHeadDecision (GuardBasis KanHead)
open CutBoundary (FullWall)
open BoundSides (Dimension)
open OrdinaryRightFibreSpines (Spine specialize)
open OrdinaryLambdaBodyReplay (binder)
open OrdinaryMixedContexts (Replay Checked readFn readArg readLeft readRight readLambda withRead_some)
open OrdinaryProjectionContexts (Projection readProjection readProjection_complete readAscribe readAscribeCode
  convertReading decodedReading observeSome_eq)
open OrdinaryCompositionalContexts (Trail)
open NativeCutProof.NatNormalization

noncomputable section

/-- An exact move on the literal structural specialization becomes a
    typed contextual replay by aligning its computed result member. -/
def fromExactSpecialization {ctx : SubstitutionContext} {reading : SurfaceReading ctx.source}
    {next : NativeCutProof ctx.target} (step : Integrated.Exact (specialize ctx reading) next) :
    Replay ctx reading := by
  obtain ⟨type, member, proof⟩ := next
  have same := InferredMember.mk.inj (Integrated.exact_reads step)
  have namedType : (specialize ctx reading).type = type := same.1
  subst type
  have namedMember : (specialize ctx reading).member = member := eq_of_heq same.2.1
  subst member
  refine ⟨proof, ?_⟩
  have aligned : NativeCutProof.Compatible Integrated.searchRoots (pack (specialize ctx reading).proof) (pack proof) :=
    Integrated.exact_iff_compatible.mp step
  cases aligned with
  | atProof move => exact move

/-- A full checked wall supplies a replay at the specialized native box,
    available even when the source guard was not full. -/
def wallReplay {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer} {width : Nat}
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount}
    {guards : Fin width → Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (index : Fin width)
    (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) : Replay ctx head.reading :=
  fromExactSpecialization (Integrated.includes_mixedKan (.pushed ctx head index full))

structure GuardLookup where
  atScope : ∀ {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n), Option (GuardBasis scope)

section Wall

variable (host : Host) (recognizer : Recognizer) (bases : GuardLookup) (ctx : SubstitutionContext) {width : Nat}
  (family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1))
  (cap : Source .synth ctx.n ctx.source.dimensionCount)
  (guards : Fin width → Dimension ctx.source.dimensionCount)
  (walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1))

/-- Consult the finite guard basis in the actual current target telescope,
    which may be a pulled λ binder. -/
def readWall : Option (Checked host recognizer ctx (.compose family cap guards walls)) := do
  let basis ← bases.atScope ctx.target
  let packet ← MixedKanFull.check host recognizer ctx family cap guards walls basis
  match packet.decision with
  | .none _ => none
  | .full index full => some ⟨packet.checked.reading, packet.checked.accepts, wallReplay packet.checked index full⟩

theorem readWall_complete (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (basis : GuardBasis ctx.target) (offered : bases.atScope ctx.target = some basis)
    (full : ∃ i, FullWall (MixedKanFull.movedGuard ctx (guards i))) :
    ∃ packet, readWall host recognizer bases ctx family cap guards walls = some packet ∧
      packet.reading = head.reading := by
  simp only [readWall, offered, MixedKanFull.check_complete ctx head basis, Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i denied _
    obtain ⟨i, active⟩ := full
    exact (denied i active).elim
  · exact ⟨_, rfl, rfl⟩

end Wall

variable (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names) (bases : GuardLookup)

private def readKanSource (ctx : SubstitutionContext) :
    (body : Source .synth ctx.n ctx.source.dimensionCount) → Option (Checked host recognizer ctx body)
  | .compose family cap guards walls => readWall host recognizer bases ctx family cap guards walls
  | _ => none

/-- Reuse the ordinary contextual descent with a full-wall source check
    at every possible leaf. No test on arbitrary semantic proofs is added. -/
def readTrail : (ctx : SubstitutionContext) → {body : Source .synth ctx.n ctx.source.dimensionCount} →
    Trail body → Option (Checked host recognizer ctx body)
  | ctx, body, .spine root =>
    (readKanSource host recognizer bases ctx body).orElse fun _ =>
      (OrdinaryRightFibreSpines.read host recognizer resolve ctx root).map fun result =>
        ⟨result.reading, result.derives, Replay.fromSpine result.plan⟩
  | ctx, _, .function _ _ lower => (readTrail ctx lower).bind (readFn host recognizer)
  | ctx, _, .argument _ lower => (readTrail ctx lower).bind (readArg host recognizer)
  | ctx, _, .pairLeft _ _ lower => (readTrail ctx lower).bind (readLeft host recognizer)
  | ctx, _, .pairRight _ _ lower => (readTrail ctx lower).bind (readRight host recognizer)
  | ctx, _, .lambda _ lower => readLambda host recognizer (fun head => readTrail (binder ctx head) lower)
  | ctx, _, .projection kind lower => (readTrail ctx lower).bind (readProjection host recognizer kind)
  | ctx, _, .ascribe type lower => (readTrail ctx lower).bind (readAscribe host recognizer type)
  | ctx, _, .ascribeCode code lower => (readTrail ctx lower).bind (readAscribeCode host recognizer code)
termination_by _ _ trail => trail.depth
decreasing_by
  all_goals simp only [Trail.depth]
  all_goals exact Nat.lt_succ_self _
/-- Independent coverage through the combined contexts and two supported leaf classes. The checking
    premises specify the actual selected judgments and conversion offers. -/
inductive Covers (host : Host) (recognizer : Recognizer) (names : Names) (bases : GuardLookup) :
    (ctx : SubstitutionContext) → {body : Source .synth ctx.n ctx.source.dimensionCount} →
    Trail body → SurfaceReading ctx.source → Prop where
  | spine {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
      {root : Spine body} {reading : SurfaceReading ctx.source}
      (covered : OrdinaryRightFibreSpines.Covers host recognizer (names := names) ctx root reading) :
      Covers host recognizer names bases ctx (.spine root) reading
  | wall {ctx : SubstitutionContext} {width : Nat}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
      {cap : Source .synth ctx.n ctx.source.dimensionCount}
      {guards : Fin width → Dimension ctx.source.dimensionCount}
      {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
      (basis : GuardBasis ctx.target) (offered : bases.atScope ctx.target = some basis)
      (full : ∃ i, FullWall (MixedKanFull.movedGuard ctx (guards i))) :
      Covers host recognizer names bases ctx (.spine (.leaf (.compose family cap guards walls))) head.reading
  | function {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {fn : Source .synth ctx.n ctx.source.dimensionCount} {arg : Source .check ctx.n ctx.source.dimensionCount}
      {lower : Trail fn} {inside : SurfaceReading ctx.source}
      {domain : Small ctx.old} {family : Small domain.family.total}
      {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
      {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi family, .pi head tail⟩)}
      {iso : FibrantIso inside.type (domain.pi family)} {rhs : SurfaceAt ctx.source head}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
        ⟨⟨_, .pi head tail⟩, metadata⟩)
      (child : Covers host recognizer names bases ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation (.pi head tail) = some iso)
      (other : Derives host recognizer (_decls := ctx.sourceDecls) arg (.check ⟨⟨_, head⟩, none⟩) rhs) :
      Covers host recognizer names bases ctx (.function type arg lower)
        (OrdinaryApplicationContexts.functionReading head tail iso rhs)
  | argument {ctx : SubstitutionContext} {fn arg : Source .synth ctx.n ctx.source.dimensionCount}
      {lower : Trail arg} {inside fnReading : SurfaceReading ctx.source}
      {product : SurfaceReading.ProductHead ctx.source} {iso : FibrantIso inside.type product.domain}
      (other : Derives host recognizer (_decls := ctx.sourceDecls) fn .synth fnReading)
      (chosen : fnReading.productHead = some product)
      (child : Covers host recognizer names bases ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation product.head = some iso) :
      Covers host recognizer names bases ctx (.argument fn lower)
        (OrdinaryApplicationArgumentReplay.Plan.applicationReading product iso)
  | pairLeft {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {lhs : Source .synth ctx.n ctx.source.dimensionCount} {rhs : Source .check ctx.n ctx.source.dimensionCount}
      {lower : Trail lhs} {inside : SurfaceReading ctx.source}
      {domain : Small ctx.old} {family : Small domain.family.total}
      {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
      {metadata : Option (ExpectedType.StandardPathHead ⟨domain.sigma family, .sigma head tail⟩)}
      {iso : FibrantIso inside.type domain}
      {right : SurfaceAt ctx.source (.pull tail (DependentPiSigma.convert iso inside.member).member)}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
        ⟨⟨_, .sigma head tail⟩, metadata⟩)
      (child : Covers host recognizer names bases ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation head = some iso)
      (other : Derives host recognizer (_decls := ctx.sourceDecls) rhs
        (.check ⟨⟨_, .pull tail (DependentPiSigma.convert iso inside.member).member⟩, none⟩) right) :
      Covers host recognizer names bases ctx (.pairLeft type rhs lower)
        (OrdinaryLeftFibreReplay.Plan.pairReading head tail iso right)
  | pairRight {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {lhs : Source .check ctx.n ctx.source.dimensionCount} {rhs : Source .synth ctx.n ctx.source.dimensionCount}
      {lower : Trail rhs} {inside : SurfaceReading ctx.source}
      {domain : Small ctx.old} {family : Small domain.family.total}
      {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
      {metadata : Option (ExpectedType.StandardPathHead ⟨domain.sigma family, .sigma head tail⟩)}
      {left : SurfaceAt ctx.source head} {iso : FibrantIso inside.type (family.reindex left.member.member)}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
        ⟨⟨_, .sigma head tail⟩, metadata⟩)
      (other : Derives host recognizer (_decls := ctx.sourceDecls) lhs (.check ⟨⟨_, head⟩, none⟩) left)
      (child : Covers host recognizer names bases ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation (.pull tail left.member.member) = some iso) :
      Covers host recognizer names bases ctx (.pairRight type lhs lower)
        (OrdinaryRightFibreSpines.Plan.pairReading tail left iso)
  | lambda {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {body : Source .synth (ctx.n + 1) ctx.source.dimensionCount} {lower : Trail body}
      {domain : Small ctx.old} {family : Small domain.family.total}
      {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
      {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi family, .pi head tail⟩)}
      {inside : SurfaceReading (binder ctx head).source}
      {iso : FibrantIso inside.type family}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
        ⟨⟨_, .pi head tail⟩, metadata⟩)
      (child : Covers host recognizer names bases (binder ctx head) lower inside)
      (converted : host.lexical.conversions.query inside.formation tail = some iso) :
      Covers host recognizer names bases ctx (.lambda type lower) (OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso)
  | projection {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
      {lower : Trail body} {inside : SurfaceReading ctx.source} {head : SurfaceReading.SumHead ctx.source}
      (kind : Projection) (child : Covers host recognizer names bases ctx lower inside)
      (selected : inside.sumHead = some head) :
      Covers host recognizer names bases ctx (.projection kind lower) (kind.result head)
  | ascribe {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {body : Source .synth ctx.n ctx.source.dimensionCount} {lower : Trail body}
      {goal : Lexical.TypeReading ctx.old} {inside : SurfaceReading ctx.source}
      {iso : FibrantIso inside.type goal.expected.type}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) goal)
      (child : Covers host recognizer names bases ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation goal.expected.form = some iso) :
      Covers host recognizer names bases ctx (.ascribe type lower) (convertReading goal.expected.form iso)
  | ascribeCode {ctx : SubstitutionContext} {code : Source (.russell .code) ctx.n ctx.source.dimensionCount}
      {body : Source .synth ctx.n ctx.source.dimensionCount} {lower : Trail body}
      {value : Reading ctx.old} {inside : SurfaceReading ctx.source}
      {iso : FibrantIso inside.type value.formed.expected.type}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) code (.russell .code) value)
      (child : Covers host recognizer names bases ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation value.formed.expected.form = some iso) :
      Covers host recognizer names bases ctx (.ascribeCode code lower) (decodedReading value inside iso)

theorem Covers.enumerated {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {reading : SurfaceReading ctx.source}
    (covered : Covers host recognizer names bases ctx trail reading) : trail ∈ Trail.enumerate body := by
  induction covered with
  | spine root => rw [← root.parsed]; exact Trail.mem_spine _
  | @wall _ _ family cap guards walls _ _ _ _ =>
    simpa only [Spine.parse] using Trail.mem_spine (.compose family cap guards walls)
  | function _ _ _ _ ih => exact Trail.mem_function _ _ ih
  | argument _ _ _ _ ih => exact Trail.mem_argument _ ih
  | pairLeft _ _ _ _ ih => exact Trail.mem_left _ _ ih
  | pairRight _ _ _ _ ih => exact Trail.mem_right _ _ ih
  | lambda _ _ _ ih => exact Trail.mem_lambda _ ih
  | projection kind _ _ ih => exact Trail.mem_projection kind ih
  | ascribe _ _ _ ih => exact Trail.mem_ascribe _ ih
  | ascribeCode _ _ _ ih => exact Trail.mem_ascribeCode _ ih

theorem readTrail_complete {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {reading : SurfaceReading ctx.source}
    (covered : Covers host recognizer names bases ctx trail reading) (complete : resolve.Complete) :
    ∃ packet, readTrail host recognizer resolve bases ctx trail = some packet ∧ packet.reading = reading := by
  induction covered with
  | @spine ctx body root reading ordinary =>
    obtain ⟨packet, found, same⟩ := OrdinaryRightFibreSpines.read_complete host recognizer resolve _ complete ordinary
    have known := (run_iff host recognizer _ _ _).mpr packet.derives
    rw [readTrail]
    cases tested : readKanSource host recognizer bases ctx body with
    | none =>
      simp only [Option.orElse_none, found, Option.map_some]
      exact ⟨_, rfl, same⟩
    | some selected =>
      have reads := (run_iff host recognizer _ _ _).mpr selected.derives
      exact ⟨selected, by simp only [Option.orElse_some], (Option.some.inj (reads.symm.trans known)).trans same⟩
  | wall head basis offered full =>
    obtain ⟨packet, found, same⟩ := readWall_complete host recognizer bases _ _ _ _ _ head basis offered full
    exact ⟨packet, by simp only [readTrail, readKanSource, found, Option.orElse_some], same⟩
  | function formed _ converted other ih =>
    obtain ⟨⟨inner, derives, replay⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    have formedReads := (run_iff host recognizer _ _ _).mpr formed
    have otherReads := (run_iff host recognizer _ _ _).mpr other
    simp only [readTrail, found, Option.bind_some, readFn]
    rw [withRead_some formedReads]
    dsimp only
    rw [withRead_some converted, withRead_some otherReads]
    exact ⟨_, rfl, rfl⟩
  | argument other chosen _ converted ih =>
    obtain ⟨⟨inner, derives, replay⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    have otherReads := (run_iff host recognizer _ _ _).mpr other
    simp only [readTrail, found, Option.bind_some, readArg]
    rw [withRead_some otherReads, withRead_some chosen, withRead_some converted]
    exact ⟨_, rfl, rfl⟩
  | pairLeft formed _ converted other ih =>
    obtain ⟨⟨inner, derives, replay⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    have formedReads := (run_iff host recognizer _ _ _).mpr formed
    have otherReads := (run_iff host recognizer _ _ _).mpr other
    simp only [readTrail, found, Option.bind_some, readLeft]
    rw [withRead_some formedReads]
    dsimp only
    rw [withRead_some converted, withRead_some otherReads]
    exact ⟨_, rfl, rfl⟩
  | pairRight formed other _ converted ih =>
    obtain ⟨⟨inner, derives, replay⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    have formedReads := (run_iff host recognizer _ _ _).mpr formed
    have otherReads := (run_iff host recognizer _ _ _).mpr other
    simp only [readTrail, found, Option.bind_some, readRight]
    rw [withRead_some formedReads]
    dsimp only
    rw [withRead_some otherReads, withRead_some converted]
    exact ⟨_, rfl, rfl⟩
  | lambda formed _ converted ih =>
    obtain ⟨⟨inner, derives, replay⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    have formedReads := (run_iff host recognizer _ _ _).mpr formed
    rw [readTrail]
    unfold readLambda
    rw [withRead_some formedReads]
    simp only [found, Option.bind_some]
    rw [withRead_some converted]
    exact ⟨_, rfl, rfl⟩
  | projection kind _ selected ih =>
    obtain ⟨⟨inner, derives, replay⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    obtain ⟨output, exactRead, reads⟩ := readProjection_complete host recognizer kind ⟨_, derives, replay⟩ selected
    exact ⟨output, by simp only [readTrail, found, Option.bind_some, exactRead], reads⟩
  | ascribe formed _ converted ih =>
    obtain ⟨⟨inner, derives, replay⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    have formedReads := (run_iff host recognizer _ _ _).mpr formed
    simp only [readTrail, found, Option.bind_some, readAscribe]
    rw [observeSome_eq formedReads, observeSome_eq converted]
    exact ⟨_, rfl, rfl⟩
  | ascribeCode formed _ converted ih =>
    obtain ⟨⟨inner, derives, replay⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    have formedReads := (run_iff host recognizer _ _ _).mpr formed
    simp only [readTrail, found, Option.bind_some, readAscribeCode]
    rw [observeSome_eq formedReads, observeSome_eq converted]
    exact ⟨_, rfl, rfl⟩

/-- Every covered contextual plan comes from the original source checker. -/
theorem Covers.accepts {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {reading : SurfaceReading ctx.source}
    (covered : Covers host recognizer names bases ctx trail reading) (complete : resolve.Complete) :
    Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading := by
  obtain ⟨packet, _, same⟩ := readTrail_complete host recognizer resolve bases covered complete
  exact same ▸ packet.derives

/-- Automatic enumeration and replay for one actual written mixed cut.
    No semantic equality test is needed to choose a contextual position. -/
def readCut (ctx : SubstitutionContext) (body : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (NativeTerms.CompiledPrefix host recognizer (OrdinaryRightFibreSpines.written ctx body)) :=
  ((Trail.enumerate body).findSome? (readTrail host recognizer resolve bases ctx)).map Checked.prefix

theorem readCut_complete {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {reading : SurfaceReading ctx.source}
    (covered : Covers host recognizer names bases ctx trail reading) (complete : resolve.Complete) :
    ∃ start, readCut host recognizer resolve bases ctx body = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨coveredPacket, found, same⟩ := readTrail_complete host recognizer resolve bases covered complete
  have ready : ((Trail.enumerate body).findSome? (readTrail host recognizer resolve bases ctx)).isSome :=
    List.findSome?_isSome_iff.mpr ⟨trail, covered.enumerated, by simp only [found, Option.isSome_some]⟩
  obtain ⟨selected, actual⟩ := Option.isSome_iff_exists.mp ready
  have chosen := (run_iff host recognizer body .synth _).mpr selected.derives
  have original := (run_iff host recognizer body .synth _).mpr coveredPacket.derives
  have sameReading := (Option.some.inj (chosen.symm.trans original)).trans same
  refine ⟨selected.prefix, ?_, ?_⟩
  · unfold readCut
    rw [actual]
    rfl
  · change (pack selected.replay.reduct).inferredMember = reading.inferredMember.onPullback ctx.geometry.map
    refine (Integrated.trace_reads selected.replay.schedule).symm.trans ?_
    rw [OrdinaryRightFibreSpines.Plan.source, NativeCutProof.underSubstitution_inferred_exact,
      NativeCutProof.ofReading_inferred_exact, sameReading]


/-- The default scan accepts a written λ with a checked Kan composition
    inside its ascribed body. It tests the moved wall at the actual λ
    telescope, then preserves the whole outer dependent product judgment. -/
theorem readCut_lambda_wall {ctx : SubstitutionContext}
    {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {domain : Small ctx.old} {bodyType : Small domain.family.total}
    {head : Derivation ctx.old domain} {tail : Derivation domain.family.total bodyType}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi bodyType, .pi head tail⟩)}
    {width : Nat}
    {family : Source (.russell .formation) (ctx.n + 1) (ctx.source.dimensionCount + 1)}
    {cap : Source .synth (ctx.n + 1) ctx.source.dimensionCount}
    {guards : Fin width → Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth (ctx.n + 1) (ctx.source.dimensionCount + 1)}
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨_, .pi head tail⟩, metadata⟩)
    (kan : KanHead host recognizer (binder ctx head).sourceDecls family cap guards walls)
    (basis : GuardBasis (binder ctx head).target) (available : bases.atScope (binder ctx head).target = some basis)
    (full : ∃ i, FullWall (MixedKanFull.movedGuard (binder ctx head) (guards i)))
    {iso : FibrantIso kan.reading.type bodyType}
    (converted : host.lexical.conversions.query kan.reading.formation tail = some iso)
    (complete : resolve.Complete) :
    ∃ start, readCut host recognizer resolve bases ctx (.ascribe type (.lambda (.convert (.compose family cap guards walls)))) =
      some start ∧
      start.reduct.inferredMember =
        (OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso).inferredMember.onPullback ctx.geometry.map :=
  readCut_complete host recognizer resolve bases
    (.lambda formed (.wall kan basis available full) converted) complete

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualFullKanReplay
