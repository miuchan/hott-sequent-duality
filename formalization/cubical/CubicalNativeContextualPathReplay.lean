import CubicalNativeContextualFullKanReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualPathReplay

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open ExtendedHeadDecision (GuardBasis KanHead)
open BoundSides (Dimension)
open DependentPaths (endpointPosition)
open CutBoundary (FullWall)
open OrdinaryRightFibreSpines (Spine specialize)
open OrdinaryLambdaBodyReplay (binder)
open OrdinaryMixedContexts (Replay Checked readFn readArg readLeft readRight readLambda withRead_some)
open OrdinaryProjectionContexts (Projection readProjection readProjection_complete readAscribe readAscribeCode
  convertReading decodedReading observeSome_eq)
open OrdinaryCompositionalContexts (Trail)
open ContextualFullKanReplay (GuardLookup fromExactSpecialization)
open NativeCutProof (ofReading ofReading_normalReading)
open NativeCutProof.NatNormalization

noncomputable section

private theorem pushed_single {ctx : SubstitutionContext} (input : NativeCutProof ctx.source) :
    ofReading (input.underSubstitution ctx.target ctx.geometry.code).normalReading =
      input.structuralSpecialization ctx.target ctx.geometry.map :=
  ofReading_normalReading _

section Direct

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
  {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {body : Source .check ctx.n (ctx.source.dimensionCount + 1)} {position : Dimension ctx.source.dimensionCount}

/-- Convert the exact signed endpoint root to a replay starting at the
    literal specialization of the original checked Path application. -/
def directEndpoint (found : MixedPathEndpoint.Candidate host recognizer ctx type body position)
    (side : Bool) (selected : ctx.geometry.map.thenMap found.head.position = endpointPosition ctx.new side) :
    Checked host recognizer ctx (MixedPathEndpoint.rawSource type body position) := by
  refine ⟨found.source.reading, found.source.accepts, fromExactSpecialization (next := found.head.reduct (.single ctx) side selected) ?_⟩
  have move := Integrated.includes_mixedPath (MixedPathEndpoint.Root.pushed found.head (.single ctx) side selected)
  change Integrated.Exact (ofReading (found.head.native.underSubstitution ctx.target ctx.geometry.code).normalReading)
    (found.head.reduct (.single ctx) side selected) at move
  rw [pushed_single, found.original] at move
  exact move

def rebuiltEndpoint (found : RebuiltPathEndpoint.Packet host recognizer ctx type body position)
    (side : Bool) (selected : ctx.geometry.map.thenMap found.head.direct.position = endpointPosition ctx.new side) :
    Checked host recognizer ctx (MixedPathEndpoint.rawSource type body position) := by
  refine ⟨found.head.reading, found.originalReading ▸ found.original.accepts, fromExactSpecialization (next := found.head.reduct (.single ctx) side selected) ?_⟩
  have move := Integrated.includes_rebuiltPath (RebuiltPathEndpoint.Root.pushed found.head (.single ctx) side selected)
  change Integrated.Exact (ofReading (found.head.native.underSubstitution ctx.target ctx.geometry.code).normalReading)
    (found.head.reduct (.single ctx) side selected) at move
  rw [pushed_single] at move
  exact move

def directAnswer (found : MixedPathEndpoint.Candidate host recognizer ctx type body position)
    (basis : GuardBasis ctx.target) : Option (Checked host recognizer ctx (MixedPathEndpoint.rawSource type body position)) :=
  match found.decide (.single ctx) basis with
  | .endpoint side selected => some (directEndpoint found side selected)
  | .openPosition _ => none

def rebuiltAnswer (found : RebuiltPathEndpoint.Packet host recognizer ctx type body position)
    (basis : GuardBasis ctx.target) : Option (Checked host recognizer ctx (MixedPathEndpoint.rawSource type body position)) :=
  match found.select (.single ctx) basis with
  | .endpoint side selected => some (rebuiltEndpoint found side selected)
  | .openPosition _ => none

theorem directAnswer_available (found : MixedPathEndpoint.Candidate host recognizer ctx type body position)
    (basis : GuardBasis ctx.target)
    (signed : ∃ side, ctx.geometry.map.thenMap found.head.position = endpointPosition ctx.new side) :
    ∃ packet, directAnswer found basis = some packet ∧ packet.reading = found.source.reading := by
  unfold directAnswer
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i absent _
    obtain ⟨side, selected⟩ := signed
    exact (absent side selected).elim

theorem rebuiltAnswer_available (found : RebuiltPathEndpoint.Packet host recognizer ctx type body position)
    (basis : GuardBasis ctx.target)
    (signed : ∃ side, ctx.geometry.map.thenMap found.head.direct.position = endpointPosition ctx.new side) :
    ∃ packet, rebuiltAnswer found basis = some packet ∧ packet.reading = found.head.reading := by
  unfold rebuiltAnswer
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i absent _
    obtain ⟨side, selected⟩ := signed
    exact (absent side selected).elim

end Direct

section Quoted

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
  {outer : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {code : Source (.russell .code) ctx.n ctx.source.dimensionCount}
  {body : Source .check ctx.n (ctx.source.dimensionCount + 1)} {position : Dimension ctx.source.dimensionCount}

def quotedEndpoint (found : QuotedPathEndpoint.Packet host recognizer ctx.sourceDecls outer code body position)
    (side : Bool) (selected : ctx.geometry.map.thenMap found.head.direct.position = endpointPosition ctx.new side) :
    Checked host recognizer ctx (QuotedPathEndpoint.rawSource outer code body position) := by
  refine ⟨found.head.reading, found.accepts, fromExactSpecialization (next := found.head.reduct (.single ctx) side selected) ?_⟩
  have move := Integrated.includes_quotedPath (QuotedPathEndpoint.Root.pushed found.head (.single ctx) side selected)
  change Integrated.Exact (ofReading (found.head.native.underSubstitution ctx.target ctx.geometry.code).normalReading)
    (found.head.reduct (.single ctx) side selected) at move
  rw [pushed_single] at move
  exact move

def quotedAnswer (found : QuotedPathEndpoint.Packet host recognizer ctx.sourceDecls outer code body position)
    (basis : GuardBasis ctx.target) : Option (Checked host recognizer ctx (QuotedPathEndpoint.rawSource outer code body position)) :=
  match found.head.select (.single ctx) basis with
  | .endpoint side selected => some (quotedEndpoint found side selected)
  | .openPosition _ => none

theorem quotedAnswer_available (found : QuotedPathEndpoint.Packet host recognizer ctx.sourceDecls outer code body position)
    (basis : GuardBasis ctx.target)
    (signed : ∃ side, ctx.geometry.map.thenMap found.head.direct.position = endpointPosition ctx.new side) :
    ∃ packet, quotedAnswer found basis = some packet ∧ packet.reading = found.head.reading := by
  unfold quotedAnswer
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i absent _
    obtain ⟨side, selected⟩ := signed
    exact (absent side selected).elim

end Quoted

variable (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names) (bases : GuardLookup)

private def endpointOr {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    (first later : Option (Checked host recognizer ctx body)) : Option (Checked host recognizer ctx body) :=
  first.orElse fun _ => later

private theorem endpointOr_reads {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {reading : SurfaceReading ctx.source} {first later : Option (Checked host recognizer ctx body)}
    (known : ∃ admitted, later = some admitted ∧ admitted.reading = reading) :
    ∃ selected, endpointOr host recognizer first later = some selected ∧ selected.reading = reading := by
  obtain ⟨admitted, found, same⟩ := known
  cases first with
  | none => exact ⟨admitted, found, same⟩
  | some selected =>
    have chosen := (run_iff host recognizer body .synth _).mpr selected.derives
    have original := (run_iff host recognizer body .synth _).mpr admitted.derives
    exact ⟨selected, rfl, (Option.some.inj (chosen.symm.trans original)).trans same⟩

private def directOrRebuilt (ctx : SubstitutionContext) (basis : GuardBasis ctx.target)
    (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (body : Source .check ctx.n (ctx.source.dimensionCount + 1)) (position : Dimension ctx.source.dimensionCount) :
    Option (Checked host recognizer ctx (MixedPathEndpoint.rawSource type body position)) :=
  endpointOr host recognizer
    ((MixedPathEndpoint.readCandidate host recognizer ctx type body position).bind (directAnswer · basis))
    ((RebuiltPathEndpoint.read host recognizer ctx type body position).bind (rebuiltAnswer · basis))

/-- Read whichever supported original Path application was written, with
    its signed target test at the exact current (possibly bound) telescope. -/
def readSource (ctx : SubstitutionContext) :
    (body : Source .synth ctx.n ctx.source.dimensionCount) → Option (Checked host recognizer ctx body)
  | .pathApply (.ascribe type (.path body)) position =>
    (bases.atScope ctx.target).bind (fun basis => directOrRebuilt host recognizer ctx basis type body position)
  | .pathApply (.ascribe outer (.convert (.ascribeCode code (.path body)))) position => do
    let basis ← bases.atScope ctx.target
    let packet ← QuotedPathEndpoint.read resolve host recognizer ctx.sourceDecls outer code body position
    quotedAnswer packet basis
  | _ => none

/-- Positive endpoint coverage records the actual checked source packet and
    the signed endpoint of its moved coordinate. -/
inductive EndpointSource (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (bases : GuardLookup) :
    (ctx : SubstitutionContext) → Source .synth ctx.n ctx.source.dimensionCount → SurfaceReading ctx.source → Prop where
  | direct {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {body : Source .check ctx.n (ctx.source.dimensionCount + 1)} {position : Dimension ctx.source.dimensionCount}
      (packet : MixedPathEndpoint.Candidate host recognizer ctx type body position)
      (checked : MixedPathEndpoint.readCandidate host recognizer ctx type body position = some packet)
      (basis : GuardBasis ctx.target) (offered : bases.atScope ctx.target = some basis)
      (signed : ∃ side, ctx.geometry.map.thenMap packet.head.position = endpointPosition ctx.new side) :
      EndpointSource host recognizer resolve bases ctx (MixedPathEndpoint.rawSource type body position) packet.source.reading
  | rebuilt {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {body : Source .check ctx.n (ctx.source.dimensionCount + 1)} {position : Dimension ctx.source.dimensionCount}
      (packet : RebuiltPathEndpoint.Packet host recognizer ctx type body position)
      (checked : RebuiltPathEndpoint.read host recognizer ctx type body position = some packet)
      (basis : GuardBasis ctx.target) (offered : bases.atScope ctx.target = some basis)
      (signed : ∃ side, ctx.geometry.map.thenMap packet.head.direct.position = endpointPosition ctx.new side) :
      EndpointSource host recognizer resolve bases ctx (MixedPathEndpoint.rawSource type body position) packet.head.reading
  | quoted {ctx : SubstitutionContext} {outer : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {code : Source (.russell .code) ctx.n ctx.source.dimensionCount}
      {body : Source .check ctx.n (ctx.source.dimensionCount + 1)} {position : Dimension ctx.source.dimensionCount}
      (packet : QuotedPathEndpoint.Packet host recognizer ctx.sourceDecls outer code body position)
      (checked : QuotedPathEndpoint.read resolve host recognizer ctx.sourceDecls outer code body position = some packet)
      (basis : GuardBasis ctx.target) (offered : bases.atScope ctx.target = some basis)
      (signed : ∃ side, ctx.geometry.map.thenMap packet.head.direct.position = endpointPosition ctx.new side) :
      EndpointSource host recognizer resolve bases ctx
        (QuotedPathEndpoint.rawSource outer code body position) packet.head.reading

theorem readSource_complete {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {reading : SurfaceReading ctx.source} (covered : EndpointSource host recognizer resolve bases ctx body reading) :
    ∃ packet, readSource host recognizer resolve bases ctx body = some packet ∧ packet.reading = reading := by
  cases covered with
  | direct packet checked basis offered signed =>
    obtain ⟨selected, found, same⟩ := directAnswer_available packet basis signed
    exact ⟨selected, by simp only [MixedPathEndpoint.rawSource, readSource, offered, Option.bind_some,
      directOrRebuilt, checked, found, endpointOr, Option.orElse_some], same⟩
  | rebuilt packet checked basis offered signed =>
    obtain ⟨selected, found, same⟩ := rebuiltAnswer_available packet basis signed
    simp only [MixedPathEndpoint.rawSource, readSource, offered, Option.bind_some, directOrRebuilt, checked]
    exact endpointOr_reads host recognizer ⟨selected, found, same⟩
  | quoted packet checked basis offered signed =>
    obtain ⟨selected, found, same⟩ := quotedAnswer_available packet basis signed
    exact ⟨selected, by simp only [QuotedPathEndpoint.rawSource, readSource, offered, checked,
      Option.bind_eq_bind, Option.bind_some, found], same⟩

/-- Keep the complete ordinary contextual grammar, with Path endpoint,
    full Kan wall, and ordinary beta choices at the same leaves. -/
def readTrail : (ctx : SubstitutionContext) → {body : Source .synth ctx.n ctx.source.dimensionCount} →
    Trail body → Option (Checked host recognizer ctx body)
  | ctx, body, .spine root =>
    endpointOr host recognizer (readSource host recognizer resolve bases ctx body)
      (ContextualFullKanReplay.readTrail host recognizer resolve bases ctx (.spine root))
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
/-- Independent coverage through the combined contexts and three supported leaf classes. The checking
    premises specify the actual selected judgments and conversion offers. -/
inductive Covers (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardLookup) :
    (ctx : SubstitutionContext) → {body : Source .synth ctx.n ctx.source.dimensionCount} →
    Trail body → SurfaceReading ctx.source → Prop where
  | spine {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
      {root : Spine body} {reading : SurfaceReading ctx.source}
      (covered : OrdinaryRightFibreSpines.Covers host recognizer (names := names) ctx root reading) :
      Covers host recognizer resolve bases ctx (.spine root) reading
  | wall {ctx : SubstitutionContext} {width : Nat}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
      {cap : Source .synth ctx.n ctx.source.dimensionCount}
      {guards : Fin width → Dimension ctx.source.dimensionCount}
      {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
      (basis : GuardBasis ctx.target) (offered : bases.atScope ctx.target = some basis)
      (full : ∃ i, FullWall (MixedKanFull.movedGuard ctx (guards i))) :
      Covers host recognizer resolve bases ctx (.spine (.leaf (.compose family cap guards walls))) head.reading
  | path {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
      {reading : SurfaceReading ctx.source}
      (covered : EndpointSource host recognizer resolve bases ctx body reading) :
      Covers host recognizer resolve bases ctx (.spine (.parse body)) reading
  | function {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {fn : Source .synth ctx.n ctx.source.dimensionCount} {arg : Source .check ctx.n ctx.source.dimensionCount}
      {lower : Trail fn} {inside : SurfaceReading ctx.source}
      {domain : Small ctx.old} {family : Small domain.family.total}
      {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
      {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi family, .pi head tail⟩)}
      {iso : FibrantIso inside.type (domain.pi family)} {rhs : SurfaceAt ctx.source head}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
        ⟨⟨_, .pi head tail⟩, metadata⟩)
      (child : Covers host recognizer resolve bases ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation (.pi head tail) = some iso)
      (other : Derives host recognizer (_decls := ctx.sourceDecls) arg (.check ⟨⟨_, head⟩, none⟩) rhs) :
      Covers host recognizer resolve bases ctx (.function type arg lower)
        (OrdinaryApplicationContexts.functionReading head tail iso rhs)
  | argument {ctx : SubstitutionContext} {fn arg : Source .synth ctx.n ctx.source.dimensionCount}
      {lower : Trail arg} {inside fnReading : SurfaceReading ctx.source}
      {product : SurfaceReading.ProductHead ctx.source} {iso : FibrantIso inside.type product.domain}
      (other : Derives host recognizer (_decls := ctx.sourceDecls) fn .synth fnReading)
      (chosen : fnReading.productHead = some product)
      (child : Covers host recognizer resolve bases ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation product.head = some iso) :
      Covers host recognizer resolve bases ctx (.argument fn lower)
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
      (child : Covers host recognizer resolve bases ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation head = some iso)
      (other : Derives host recognizer (_decls := ctx.sourceDecls) rhs
        (.check ⟨⟨_, .pull tail (DependentPiSigma.convert iso inside.member).member⟩, none⟩) right) :
      Covers host recognizer resolve bases ctx (.pairLeft type rhs lower)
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
      (child : Covers host recognizer resolve bases ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation (.pull tail left.member.member) = some iso) :
      Covers host recognizer resolve bases ctx (.pairRight type lhs lower)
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
      (child : Covers host recognizer resolve bases (binder ctx head) lower inside)
      (converted : host.lexical.conversions.query inside.formation tail = some iso) :
      Covers host recognizer resolve bases ctx (.lambda type lower) (OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso)
  | projection {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
      {lower : Trail body} {inside : SurfaceReading ctx.source} {head : SurfaceReading.SumHead ctx.source}
      (kind : Projection) (child : Covers host recognizer resolve bases ctx lower inside)
      (selected : inside.sumHead = some head) :
      Covers host recognizer resolve bases ctx (.projection kind lower) (kind.result head)
  | ascribe {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {body : Source .synth ctx.n ctx.source.dimensionCount} {lower : Trail body}
      {goal : Lexical.TypeReading ctx.old} {inside : SurfaceReading ctx.source}
      {iso : FibrantIso inside.type goal.expected.type}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) goal)
      (child : Covers host recognizer resolve bases ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation goal.expected.form = some iso) :
      Covers host recognizer resolve bases ctx (.ascribe type lower) (convertReading goal.expected.form iso)
  | ascribeCode {ctx : SubstitutionContext} {code : Source (.russell .code) ctx.n ctx.source.dimensionCount}
      {body : Source .synth ctx.n ctx.source.dimensionCount} {lower : Trail body}
      {value : Reading ctx.old} {inside : SurfaceReading ctx.source}
      {iso : FibrantIso inside.type value.formed.expected.type}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) code (.russell .code) value)
      (child : Covers host recognizer resolve bases ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation value.formed.expected.form = some iso) :
      Covers host recognizer resolve bases ctx (.ascribeCode code lower) (decodedReading value inside iso)


/-- Preserve every older full-wall or ordinary contextual coverage proof. -/
theorem Covers.ofKan {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {reading : SurfaceReading ctx.source}
    (covered : ContextualFullKanReplay.Covers host recognizer names bases ctx trail reading) :
    Covers host recognizer resolve bases ctx trail reading := by
  induction covered with
  | spine lower => exact .spine lower
  | wall head basis offered full => exact .wall head basis offered full
  | function formed _ converted other ih => exact .function formed ih converted other
  | argument other chosen _ converted ih => exact .argument other chosen ih converted
  | pairLeft formed _ converted other ih => exact .pairLeft formed ih converted other
  | pairRight formed other _ converted ih => exact .pairRight formed other ih converted
  | lambda formed _ converted ih => exact .lambda formed ih converted
  | projection kind _ selected ih => exact .projection kind ih selected
  | ascribe formed _ converted ih => exact .ascribe formed ih converted
  | ascribeCode formed _ converted ih => exact .ascribeCode formed ih converted

theorem Covers.enumerated {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {reading : SurfaceReading ctx.source}
    (covered : Covers host recognizer resolve bases ctx trail reading) : trail ∈ Trail.enumerate body := by
  induction covered with
  | spine root => rw [← root.parsed]; exact Trail.mem_spine _
  | @wall _ _ family cap guards walls _ _ _ _ =>
    simpa only [Spine.parse] using Trail.mem_spine (.compose family cap guards walls)
  | path _ => exact Trail.mem_spine _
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
    (covered : Covers host recognizer resolve bases ctx trail reading) (complete : resolve.Complete) :
    ∃ packet, readTrail host recognizer resolve bases ctx trail = some packet ∧ packet.reading = reading := by
  induction covered with
  | spine ordinary =>
    rw [readTrail]
    exact endpointOr_reads host recognizer
      (ContextualFullKanReplay.readTrail_complete host recognizer resolve bases (.spine ordinary) complete)
  | wall head basis offered full =>
    rw [readTrail]
    exact endpointOr_reads host recognizer
      (ContextualFullKanReplay.readTrail_complete host recognizer resolve bases (.wall head basis offered full) complete)
  | path supported =>
    obtain ⟨packet, found, same⟩ := readSource_complete host recognizer resolve bases supported
    exact ⟨packet, by simp only [readTrail, found, endpointOr, Option.orElse_some], same⟩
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
    (covered : Covers host recognizer resolve bases ctx trail reading) (complete : resolve.Complete) :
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
    (covered : Covers host recognizer resolve bases ctx trail reading) (complete : resolve.Complete) :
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



/-- An endpoint in the actual pulled λ body keeps both its checked source
    application and the exact outer dependent product reading. -/
theorem readCut_lambda_endpoint {ctx : SubstitutionContext}
    {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {body : Source .synth (ctx.n + 1) ctx.source.dimensionCount}
    {domain : Small ctx.old} {bodyType : Small domain.family.total}
    {head : Derivation ctx.old domain} {tail : Derivation domain.family.total bodyType}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi bodyType, .pi head tail⟩)}
    {inside : SurfaceReading (binder ctx head).source} {iso : FibrantIso inside.type bodyType}
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨_, .pi head tail⟩, metadata⟩)
    (supported : EndpointSource host recognizer resolve bases (binder ctx head) body inside)
    (converted : host.lexical.conversions.query inside.formation tail = some iso) (complete : resolve.Complete) :
    Derives host recognizer (_decls := ctx.sourceDecls) (.ascribe type (.lambda (.convert body))) .synth
      (OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso) ∧
    ∃ start, readCut host recognizer resolve bases ctx (.ascribe type (.lambda (.convert body))) = some start ∧
      start.reduct.inferredMember =
        (OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso).inferredMember.onPullback ctx.geometry.map := by
  let covered := Covers.lambda formed (Covers.path supported) converted
  exact ⟨Covers.accepts host recognizer resolve bases covered complete,
    readCut_complete host recognizer resolve bases covered complete⟩

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualPathReplay
