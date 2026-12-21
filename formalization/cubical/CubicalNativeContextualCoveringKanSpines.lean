import CubicalNativeContextualCoveringKanCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKan.Spines

open ExtendedHeadDecision (KanHead)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open NativeCutProof (ofReading)
open NativeCutProof.NatNormalization
open ResidualReceiptDiscovery (Hints)
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame)
open NativeJudgement (CompatibleStep)
open OrdinaryLambdaBodyReplay (binder lambdaFrame)
open OrdinaryProjectionContexts (Projection firstFrame secondFrame)
open OrdinaryRightFibreReplay.NativeFrame (specializeConvert)
open OrdinaryRightFibreSpines (specialize)
open ScheduledRussellProducts (Small)
open WrittenNat (Recognizer)

noncomputable section

set_option maxHeartbeats 1000000

section FrameComposition

variable {c₀ c₁ c₂ : Presheaf.{0}} {n₀ n₁ n₂ : Nat}
  {s₀ : Telescope c₀ n₀} {s₁ : Telescope c₁ n₁} {s₂ : Telescope c₂ n₂}
  {A₀ : Small c₀} {A₁ : Small c₁} {A₂ : Small c₂}
  {a₀ : Section A₀} {a₁ : Section A₁} {a₂ : Section A₂}
  {p₀ : NativeJudgement true s₀ a₀} {p₁ : NativeJudgement true s₁ a₁}
  {p₂ : NativeJudgement true s₂ a₂}

/-- Compose actual proof frames even when a binder changes the telescope,
base, and type of the focused occurrence. -/
def stack (inner : Frame p₀ p₁) (outer : Frame p₁ p₂) : Frame p₀ p₂ :=
  ⟨fun replacement => outer.rebuild (inner.rebuild replacement),
    (congrArg outer.rebuild inner.original).trans outer.original,
    fun step => outer.carry (inner.carry step)⟩

/-- Rebuild a whole native proof from a single checked covering root in any
actual typed frame. The enclosing judgment keeps its own inferred indices. -/
theorem carryCoveringRoot (frame : Frame p₀ p₁) (receipt : Receipt p₀) :
    Step (pack p₁) (pack (frame.rebuild receipt.val)) := by
  apply NativeCutProof.Compatible.atProof
  have carried := frame.carry (CompatibleStep.root receipt.property)
  rw [frame.original] at carried
  exact carried

end FrameComposition

/-- The original checked covering root and its frame in a whole native proof.
The local replacement is retained as the frame grows. -/
structure Location {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {A : Small c} {a : Section A} (whole : NativeJudgement true s a) where
  base : Presheaf.{0}
  count : Nat
  scope : Telescope base count
  type : Small base
  member : Section type
  premise : NativeJudgement true scope member
  receipt : Receipt premise
  frame : Frame premise whole

namespace Location

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
  {A : Small c} {a : Section A} {whole : NativeJudgement true s a}

def ofRoot (target : NativeCutProof s) (root : CoveringKan.Root (pack whole) target) : Location whole :=
  ⟨c, n, s, A, a, whole, (Receipt.ofRoot target root).val, ⟨id, rfl, fun step => step⟩⟩

theorem ofRoot_target (target : NativeCutProof s) (root : CoveringKan.Root (pack whole) target) :
    pack (ofRoot target root).receipt.val = target :=
  (Receipt.ofRoot target root).property

def through {d : Presheaf.{0}} {m : Nat} {t : Telescope d m}
    {B : Small d} {b : Section B} {outside : NativeJudgement true t b}
    (inside : Location whole) (frame : Frame whole outside) : Location outside :=
  ⟨inside.base, inside.count, inside.scope, inside.type, inside.member,
    inside.premise, inside.receipt, stack inside.frame frame⟩

def target (inside : Location whole) : NativeCutProof s :=
  pack (inside.frame.rebuild inside.receipt.val)

theorem contraction (inside : Location whole) : Step (pack whole) inside.target :=
  carryCoveringRoot inside.frame inside.receipt

end Location

section Written

variable {host : Host} {recognizer : Recognizer} {ctx : SubstitutionContext}

private theorem specialize_proof (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) :
    (specialize ctx reading).proof = (reading.term.read.eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  change (reading.term.read.allowCuts.normalizeCuts.eliminateAlong ctx.target ctx.geometry.map).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]

/-- The checker derivation of a written source along with the exact occurrence
of its covering Kan proof after moving the enclosing cut. -/
structure Checked (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (body : Source .synth ctx.n ctx.source.dimensionCount) where
  reading : SurfaceReading ctx.source
  derives : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading
  location : Location (specialize ctx reading).proof

namespace Checked

variable {body : Source .synth ctx.n ctx.source.dimensionCount}

/-- Add one checked source edge, allowing the lexical judgment to change
scope. The supplied frame must rebuild the literal checked specialization. -/
def inFrame {outer : SubstitutionContext} {term : Source .synth outer.n outer.source.dimensionCount}
    {reading : SurfaceReading outer.source} (inside : Checked host recognizer ctx body)
    (derives : Derives host recognizer (_decls := outer.sourceDecls) term .synth reading)
    (frame : Frame (specialize ctx inside.reading).proof (specialize outer reading).proof) :
    Checked host recognizer outer term :=
  ⟨reading, derives, inside.location.through frame⟩

def sourceStep (checked : Checked host recognizer ctx body) :
    SourceStep host recognizer (OrdinaryRightFibreSpines.written ctx body) := by
  let source := (ofReading checked.reading).underSubstitution ctx.target ctx.geometry.code
  refine ⟨source, specialize ctx checked.reading, checked.location.target, ?_, ?_, checked.location.contraction⟩
  · simp only [NativeTerms.compile, (run_iff host recognizer body .synth checked.reading).mpr checked.derives,
      Option.bind_some, NativeTerms.termReading, Option.map_some, source]
  · exact (ofReading checked.reading).structuralSpecialization_reaches ctx.target ctx.geometry.code

def complete (hints : Hints)
    (checks : Integrated.Partial.Query)
    (checked : Checked host recognizer ctx body) :=
  ContextualCoveringKanCompletion.normalize hints checks checked.sourceStep

end Checked

def atCompose {width : Nat} {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (cover : CoveringKan.JointCover ctx guards) :
    Checked host recognizer ctx (.compose family cap guards walls) := by
  have pushed : NestedKanFull.pushed (.single ctx) head = specialize ctx head.reading :=
    NativeCutProof.ofReading_normalReading (NestedKanFull.compiled (.single ctx) head)
  refine ⟨head.reading, head.accepts, Location.ofRoot (CoveringKan.assembled (.single ctx) head cover.covers) ?_⟩
  rw [← pushed]
  exact .pushed (.single ctx) head cover.covers

section Wrapping

variable {body : Source .synth ctx.n ctx.source.dimensionCount}
  {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}

def Checked.ascribe (inside : Checked host recognizer ctx body) {wanted : Lexical.TypeReading ctx.old}
    (wantedAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) wanted)
    (iso : FibrantIso inside.reading.type wanted.expected.type)
    (offered : host.lexical.conversions.query inside.reading.formation wanted.expected.form = some iso) :
    Checked host recognizer ctx (.ascribe type (.convert body)) := by
  have accepted : Derives host recognizer (_decls := ctx.sourceDecls) (.ascribe type (.convert body)) .synth
      (OrdinaryProjectionContexts.convertReading wanted.expected.form iso) :=
    .ascribe wantedAt (.convert inside.derives ((inside.reading.coerce_exact host.lexical.conversions wanted.expected.form _).mpr
      ⟨iso, offered, rfl⟩))
  apply inside.inFrame accepted
  rw [specialize_proof, specialize_proof]
  exact specializeConvert ctx.target ctx.geometry.map wanted.expected.form iso inside.reading.term.read

private def projectionFrame (kind : Projection) (head : SurfaceReading.SumHead ctx.source) :
    Frame (specialize ctx (.ofDecorated head.term)).proof (specialize ctx (kind.result head)).proof := by
  rw [specialize_proof, specialize_proof]
  cases kind
  · exact firstFrame ctx head.term.read head.head
  · exact secondFrame ctx head.term.read head.tail

private def exposeFrame (reading : SurfaceReading ctx.source) :
    Frame (specialize ctx reading).proof (specialize ctx reading.expose).proof := by
  rw [specialize_proof, specialize_proof]
  let rebuilt := reading.formation.rebuild (Map.identityMap ctx.old)
  let iso := rebuilt.comparison.identityIso
  let inverse : FibrantIso reading.type rebuilt.value :=
    ⟨iso.backward, iso.forward, iso.forward_backward, iso.backward_forward,
      iso.backward_preserves, iso.forward_preserves⟩
  exact specializeConvert ctx.target ctx.geometry.map rebuilt.tree inverse reading.term.read

private def projectAlong (kind : Projection) (head : SurfaceReading.SumHead ctx.source)
    {reading : SurfaceReading ctx.source} (agrees : SurfaceReading.ofDecorated head.term = reading) :
    Frame (specialize ctx reading).proof (specialize ctx (kind.result head)).proof :=
  Eq.mp (congrArg (fun operand => Frame (specialize ctx operand).proof (specialize ctx (kind.result head)).proof)
    agrees) (projectionFrame kind head)

private def selectedProjectionFrame (reading : SurfaceReading ctx.source) (kind : Projection)
    {head : SurfaceReading.SumHead ctx.source} (selected : reading.sumHead = some head) :
    Frame (specialize ctx reading).proof (specialize ctx (kind.result head)).proof := by
  cases visible : reading.visibleSum with
  | some found =>
    have same : found.val = head := Option.some.inj (by simpa only [SurfaceReading.sumHead, visible] using selected)
    subst head
    exact projectAlong kind found.val (SurfaceReading.visibleSum_operand visible)
  | none =>
    cases rebuilt : reading.expose.visibleSum with
    | none =>
      simp only [SurfaceReading.sumHead, visible, rebuilt, Option.map_none] at selected
      cases selected
    | some found =>
      have same : found.val = head := Option.some.inj (by simpa only [SurfaceReading.sumHead, visible, rebuilt, Option.map_some] using selected)
      subst head
      exact stack (exposeFrame (ctx := ctx) reading)
        (projectAlong kind found.val (SurfaceReading.visibleSum_operand rebuilt))

/-- The original checker chooses the sum head of this complete operand.
When inference rebuilds the head, the frame includes the exact exposure
conversion and retains the dependent fibre of a second projection. -/
def Checked.project (inside : Checked host recognizer ctx body) (kind : Projection)
    {head : SurfaceReading.SumHead ctx.source}
    (chosen : inside.reading.sumHead = some head) :
    Checked host recognizer ctx (kind.source body) :=
  inside.inFrame (kind.derives inside.derives chosen) (selectedProjectionFrame inside.reading kind chosen)

def Checked.lambda {domain : Small ctx.old} {family : Small domain.family.total}
    (head : Derivation ctx.old domain) (tail : Derivation domain.family.total family)
    {under : Source .synth (ctx.n + 1) ctx.source.dimensionCount}
    (inside : Checked host recognizer (binder ctx head) under)
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi family, .pi head tail⟩)}
    (wantedAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.pi family, .pi head tail⟩, metadata⟩)
    (iso : FibrantIso inside.reading.type family)
    (offered : host.lexical.conversions.query inside.reading.formation tail = some iso) :
    Checked host recognizer ctx (.ascribe type (.lambda (.convert under))) := by
  have accepted : Derives host recognizer (_decls := ctx.sourceDecls) (.ascribe type (.lambda (.convert under))) .synth
      (OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso) :=
    .ascribe wantedAt (Derives.lambda (goal := ⟨⟨domain.pi family, .pi head tail⟩, metadata⟩)
      (site := Lexical.IntroductionSite.direct) rfl
      (.convert inside.derives ((inside.reading.coerce_exact host.lexical.conversions tail _).mpr ⟨iso, offered, rfl⟩)))
  apply inside.inFrame accepted
  rw [specialize_proof, specialize_proof]
  exact stack (specializeConvert (binder ctx head).target (binder ctx head).geometry.map tail iso inside.reading.term.read)
    (lambdaFrame ctx head (.convert tail iso inside.reading.term.read))

end Wrapping

section Reader

/-- A supported route descends through actual written projections,
ascriptions and lambda bodies to one original Kan composition. -/
inductive Trail : {n d : Nat} → Source .synth n d → Type where
  | compose (family : Source (.russell .formation) n (d+1)) (cap : Source .synth n d)
      (guards : Fin width → BoundSides.Dimension d) (walls : Fin width → Source .synth n (d+1)) :
      Trail (.compose family cap guards walls)
  | ascribe (type : Source (.russell .formation) n d) {body : Source .synth n d} (lower : Trail body) :
      Trail (.ascribe type (.convert body))
  | project (kind : Projection) {body : Source .synth n d} (lower : Trail body) : Trail (kind.source body)
  | lambda (type : Source (.russell .formation) n d) {body : Source .synth (n+1) d} (lower : Trail body) :
      Trail (.ascribe type (.lambda (.convert body)))

namespace Trail

def parse (body : Source .synth n d) : Option (Trail body) :=
  match body with
  | .compose family cap guards walls => some (.compose family cap guards walls)
  | .ascribe type (.lambda (.convert inner)) => (parse inner).map (.lambda type)
  | .ascribe type (.convert inner) => (parse inner).map (.ascribe type)
  | .first inner => (parse inner).map (.project .first)
  | .second inner => (parse inner).map (.project .second)
  | _ => none
termination_by body.nodes
decreasing_by all_goals simp only [Source.nodes] <;> omega

def depth : {n d : Nat} → {body : Source .synth n d} → Trail body → Nat
  | _, _, _, .compose _ _ _ _ => 0
  | _, _, _, .ascribe _ rest | _, _, _, .project _ rest | _, _, _, .lambda _ rest => rest.depth + 1


theorem parse_recovers {body : Source .synth n d} (trail : Trail body) : parse body = some trail := by
  induction trail with
  | compose => rw [parse]
  | ascribe _ _ ih => simp only [parse, ih, Option.map_some]
  | project kind _ ih =>
    cases kind <;> simp only [Projection.source, parse, ih] <;> rfl
  | lambda _ _ ih => simp only [parse, ih, Option.map_some]

end Trail

private def withRead {A : Type u} {B : Type v} (input : Option A)
    (next : (value : A) → input = some value → Option B) : Option B :=
  match input with
  | none => none
  | some value => next value rfl

private theorem withRead_some {A : Type u} {B : Type v} {input : Option A}
    {next : (value : A) → input = some value → Option B} {value : A} (seen : input = some value) :
    withRead input next = next value seen := by
  cases seen
  rfl

variable (host : Host) (recognizer : Recognizer) {ctx : SubstitutionContext}

private def readAscription (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    {body : Source .synth ctx.n ctx.source.dimensionCount} (packet : Checked host recognizer ctx body) :
    Option (Checked host recognizer ctx (.ascribe type (.convert body))) :=
  withRead (Unified.run host recognizer ctx.source ctx.sourceDecls type (.russell .formation)) fun wanted formed =>
    withRead (host.lexical.conversions.query packet.reading.formation wanted.expected.form) fun iso offered =>
      some (packet.ascribe ((run_iff host recognizer type (.russell .formation) wanted).mp formed) iso offered)

private def readProjection (kind : Projection) {body : Source .synth ctx.n ctx.source.dimensionCount}
    (packet : Checked host recognizer ctx body) : Option (Checked host recognizer ctx (kind.source body)) :=
  withRead packet.reading.sumHead fun _ chosen => some (packet.project kind chosen)

private def readBinder (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    {body : Source .synth (ctx.n + 1) ctx.source.dimensionCount}
    (down : ∀ {domain : Small ctx.old} (head : Derivation ctx.old domain),
      Option (Checked host recognizer (binder ctx head) body)) :
    Option (Checked host recognizer ctx (.ascribe type (.lambda (.convert body)))) :=
  withRead (Unified.run host recognizer ctx.source ctx.sourceDecls type (.russell .formation)) fun
  | ⟨⟨_, .pi head tail⟩, metadata⟩, formed =>
    (down head).bind fun packet =>
      withRead (host.lexical.conversions.query packet.reading.formation tail) fun iso offered =>
        let wanted : Lexical.TypeReading ctx.old := ⟨⟨_, .pi head tail⟩, metadata⟩
        some (Checked.lambda head tail packet ((run_iff host recognizer type (.russell .formation) wanted).mp formed) iso offered)
  | _, _ => none

/-- Recheck the literal Kan formation, cap and walls, then carry the checked
root through each original source rule. The available target basis determines
whether the moved walls give a proper joint cover at the final occurrence. -/
def readTrail (bases : CoveringKan.Bases) :
    (ctx : SubstitutionContext) →
    {body : Source .synth ctx.n ctx.source.dimensionCount} →
    Trail body → Option (Checked host recognizer ctx body)
  | ctx, _, .compose family cap guards walls =>
    withRead (bases ctx.target) fun basis _ =>
      withRead (CoveringKan.testJoint ctx guards basis) fun cover _ =>
        (KanHead.check host recognizer ctx.sourceDecls family cap guards walls).map fun head =>
          atCompose (ctx := ctx) head cover.down
  | ctx, _, .ascribe type lower => (readTrail bases ctx lower).bind (readAscription host recognizer type)
  | ctx, _, .project kind lower => (readTrail bases ctx lower).bind (readProjection host recognizer kind)
  | ctx, _, .lambda type lower => readBinder host recognizer type (fun head => readTrail bases (binder ctx head) lower)
termination_by _ _ trail => trail.depth
decreasing_by
  all_goals simp only [Trail.depth]
  all_goals exact Nat.lt_succ_self _

theorem readTrail_compose (bases : CoveringKan.Bases) {width : Nat}
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (cover : CoveringKan.JointCover ctx guards)
    (basis : FiniteGenerators ctx.new) (available : bases ctx.target = some basis) :
    readTrail host recognizer bases ctx (.compose family cap guards walls) = some (atCompose (ctx := ctx) head cover) := by
  have positive := (CoveringKan.testJoint_exact ctx guards basis).mpr cover
  obtain ⟨accepted, selected⟩ := Option.isSome_iff_exists.mp positive
  rw [readTrail, withRead_some available, withRead_some selected, KanHead.check_complete head]
  rfl

theorem readTrail_ascribe (bases : CoveringKan.Bases) {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {packet : Checked host recognizer ctx body}
    (found : readTrail host recognizer bases ctx trail = some packet)
    {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount} {wanted : Lexical.TypeReading ctx.old}
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) wanted)
    (iso : FibrantIso packet.reading.type wanted.expected.type)
    (offered : host.lexical.conversions.query packet.reading.formation wanted.expected.form = some iso) :
    readTrail host recognizer bases ctx (.ascribe type trail) = some (packet.ascribe formed iso offered) := by
  rw [readTrail, found, Option.bind_some, readAscription, withRead_some ((run_iff _ _ _ _ _).mpr formed), withRead_some offered]

theorem readTrail_project (bases : CoveringKan.Bases) {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {packet : Checked host recognizer ctx body}
    (found : readTrail host recognizer bases ctx trail = some packet) (kind : Projection)
    {head : SurfaceReading.SumHead ctx.source} (chosen : packet.reading.sumHead = some head) :
    readTrail host recognizer bases ctx (.project kind trail) = some (packet.project kind chosen) := by
  rw [readTrail, found, Option.bind_some, readProjection, withRead_some chosen]

theorem readTrail_lambda (bases : CoveringKan.Bases) {domain : Small ctx.old} {family : Small domain.family.total}
    (head : Derivation ctx.old domain) (tail : Derivation domain.family.total family)
    {body : Source .synth (ctx.n + 1) ctx.source.dimensionCount}
    {trail : Trail body} {packet : Checked host recognizer (binder ctx head) body}
    (found : readTrail host recognizer bases (binder ctx head) trail = some packet)
    {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi family, .pi head tail⟩)}
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.pi family, .pi head tail⟩, metadata⟩)
    (iso : FibrantIso packet.reading.type family)
    (offered : host.lexical.conversions.query packet.reading.formation tail = some iso) :
    readTrail host recognizer bases ctx (.lambda type trail) = some (Checked.lambda head tail packet formed iso offered) := by
  rw [readTrail, readBinder, withRead_some ((run_iff _ _ _ _ _).mpr formed)]
  simp only [found, Option.bind_some, withRead_some offered]

def readChecked (bases : CoveringKan.Bases) (ctx : SubstitutionContext)
    (body : Source .synth ctx.n ctx.source.dimensionCount) : Option (Checked host recognizer ctx body) :=
  (Trail.parse body).bind (readTrail host recognizer bases ctx)

def readSource (bases : CoveringKan.Bases) (ctx : SubstitutionContext)
    (body : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (SourceStep host recognizer (OrdinaryRightFibreSpines.written ctx body)) :=
  (readChecked host recognizer bases ctx body).map Checked.sourceStep


theorem readSource_of_trail (bases : CoveringKan.Bases) {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {packet : Checked host recognizer ctx body}
    (found : readTrail host recognizer bases ctx trail = some packet) :
    readSource host recognizer bases ctx body = some packet.sourceStep := by
  simp only [readSource, readChecked, trail.parse_recovers, Option.bind_some, found, Option.map_some]

end Reader

end Written
end

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKan.Spines
