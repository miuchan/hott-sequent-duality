import CubicalNativeOrdinaryMixedContexts

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryProjectionContexts

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame)
open NativeJudgement (CompatibleStep)
open OrdinaryRightFibreReplay.NativeFrame (castValue specializeConvert through)
open OrdinaryRightFibreSpines (specialize)
open OrdinaryMixedContexts (Replay Checked)

noncomputable section

private theorem specialize_proof (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) :
    (specialize ctx reading).proof =
      (reading.term.read.eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  change (reading.term.read.allowCuts.normalizeCuts.eliminateAlong ctx.target ctx.geometry.map).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]

private def finishFrame {old new : Presheaf.{0}} {scope : Telescope new n} {source : Small old}
    {localType : Small new} {change : Map new old} (comparison : Comparison localType source change)
    (form : Derivation old source) {original : Section source} {current : Section localType}
    (built : NativeJudgement false scope current) (agrees : Section.Compares comparison original current) :
    Frame built.allowCuts (NativeJudgement.finish comparison form built agrees).allowCuts :=
  through (OrdinaryRightFibreReplay.NativeFrame.convert (.pull form change) comparison.iso built)
    (castValue (.convert (.pull form change) comparison.iso built)
      (CutFreeJudgement.convert_to_pull comparison agrees))

section Native

variable (ctx : SubstitutionContext) {domain : Small ctx.old} {codomain : Small domain.family.total}
  {original : Section (domain.sigma codomain)} (pair : NativeJudgement false ctx.source original)

private abbrev domainMap := Comparison.canonical domain ctx.geometry.map
private abbrev codomainMap := Comparison.canonical codomain (domainMap (domain := domain) ctx).map.value

/-- Follow the actual registrar-free native localization of the projected pair. -/
def firstFrame (head : Derivation ctx.old domain) :
    Frame (pair.eliminateAlong ctx.target ctx.geometry.map).allowCuts
      ((NativeJudgement.first head pair).eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  let headMap := domainMap (domain := domain) ctx
  let tailMap := codomainMap (codomain := codomain) ctx
  let comparison := headMap.sigma tailMap
  let chosen := Derivation.sigma (.pull head ctx.geometry.map) (.pull (.given codomain) headMap.map.value)
  let localPair := NativeJudgement.localizeProof comparison original chosen
    (pair.eliminateAlong ctx.target ctx.geometry.map)
  let projected := NativeJudgement.first (.pull head ctx.geometry.map) localPair
  have step : Frame localPair.allowCuts projected.allowCuts :=
    ⟨.first (.pull head ctx.geometry.map), rfl, CompatibleStep.first (.pull head ctx.geometry.map)⟩
  exact through
    (OrdinaryRightFibreReplay.NativeFrame.convert chosen (CutFreeJudgement.reverseIso comparison.iso)
      (pair.eliminateAlong ctx.target ctx.geometry.map))
    (through step (finishFrame headMap head projected
      (sigma_substitute_first headMap tailMap original _ (CutFreeJudgement.localize_compares comparison original))))

/-- The second projection uses the actual first component of the localized
    pair to choose its codomain fibre, then restores the pulled result. -/
def secondFrame (tail : Derivation domain.family.total codomain) :
    Frame (pair.eliminateAlong ctx.target ctx.geometry.map).allowCuts
      ((NativeJudgement.second tail pair).eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  let headMap := domainMap (domain := domain) ctx
  let tailMap := codomainMap (codomain := codomain) ctx
  let comparison := headMap.sigma tailMap
  let chosen := Derivation.sigma (.pull (.given domain) ctx.geometry.map) (.pull tail headMap.map.value)
  let localMember := CutFreeJudgement.localize comparison original
  let localPair := NativeJudgement.localizeProof comparison original chosen
    (pair.eliminateAlong ctx.target ctx.geometry.map)
  have pairMatch : Section.Compares comparison original localMember := CutFreeJudgement.localize_compares _ _
  let selected := selectedBody headMap tailMap (sigmaFirst original) (sigmaFirst localMember)
    (sigma_substitute_first headMap tailMap original localMember pairMatch)
  let projected := NativeJudgement.second (.pull tail headMap.map.value) localPair
  have step : Frame localPair.allowCuts projected.allowCuts :=
    ⟨.second (.pull tail headMap.map.value), rfl, CompatibleStep.second (.pull tail headMap.map.value)⟩
  exact through
    (OrdinaryRightFibreReplay.NativeFrame.convert chosen (CutFreeJudgement.reverseIso comparison.iso)
      (pair.eliminateAlong ctx.target ctx.geometry.map))
    (through step (finishFrame selected (.pull tail (sigmaFirst original).member) projected
      (sigma_substitute_second headMap tailMap original localMember pairMatch)))

end Native

section Replay

variable {ctx : SubstitutionContext} {reading : SurfaceReading ctx.source}

def convertReading {type : Small ctx.old} (form : Derivation ctx.old type)
    (iso : FibrantIso reading.type type) : SurfaceReading ctx.source :=
  .ofDecorated (.convert form iso reading.term)

def convertReplay {type : Small ctx.old} (form : Derivation ctx.old type)
    (iso : FibrantIso reading.type type) (replay : Replay ctx reading) : Replay ctx (convertReading form iso) := by
  apply replay.inFrame
  rw [specialize_proof, specialize_proof]
  exact specializeConvert ctx.target ctx.geometry.map form iso reading.term.read

/-- Rebuilt-head resolution is an actual conversion of the old proof.
    Contextual reduction commutes with that conversion as well. -/
def exposeReplay (replay : Replay ctx reading) : Replay ctx reading.expose :=
  let rebuilt := reading.formation.rebuild (Map.identityMap ctx.old)
  let iso := rebuilt.comparison.identityIso
  let inverse : FibrantIso reading.type rebuilt.value :=
    ⟨iso.backward, iso.forward, iso.forward_backward, iso.backward_forward,
      iso.backward_preserves, iso.forward_preserves⟩
  convertReplay rebuilt.tree inverse replay

def firstReplay (head : SurfaceReading.SumHead ctx.source)
    (replay : Replay ctx (.ofDecorated head.term)) : Replay ctx head.firstExact := by
  apply replay.inFrame
  rw [specialize_proof, specialize_proof]
  exact firstFrame ctx head.term.read head.head

def secondReplay (head : SurfaceReading.SumHead ctx.source)
    (replay : Replay ctx (.ofDecorated head.term)) : Replay ctx head.secondExact := by
  apply replay.inFrame
  rw [specialize_proof, specialize_proof]
  exact secondFrame ctx head.term.read head.tail

/-- In the dependent projection case the whole result keeps the exact
    selected section and two successive pulls of the written formation. -/
theorem secondReplay_reads (head : SurfaceReading.SumHead ctx.source)
    (replay : Replay ctx (.ofDecorated head.term)) :
    (pack (secondReplay head replay).reduct).inferredMember =
      (InferredMember.mk (head.codomain.reindex (sigmaFirst head.member).member)
        (sigmaSecond head.member) (.pull head.tail (sigmaFirst head.member).member)).onPullback
        ctx.geometry.map := by
  refine (Integrated.trace_reads (secondReplay head replay).schedule).symm.trans ?_
  rw [OrdinaryRightFibreSpines.Plan.source, NativeCutProof.underSubstitution_inferred_exact,
    NativeCutProof.ofReading_inferred_exact, SurfaceReading.SumHead.secondExact_reading]

end Replay

private def observe {A : Type u} {B : Type v} (reading : A) (use : (observed : A) → reading = observed → B) : B :=
  use reading rfl

private theorem observe_eq {A : Type u} {B : Type v} {reading : A}
    {use : (observed : A) → reading = observed → B} {observed : A} (seen : reading = observed) :
    observe reading use = use observed seen := by
  cases seen
  rfl

private def observeSome {A : Type u} {B : Type v} (reading : Option A)
    (use : (observed : A) → reading = some observed → Option B) : Option B :=
  observe reading fun
  | none, _ => none
  | some item, seen => use item seen

theorem observeSome_eq {A : Type u} {B : Type v} {reading : Option A}
    {use : (observed : A) → reading = some observed → Option B} {observed : A} (seen : reading = some observed) :
    observeSome reading use = use observed seen := by
  cases seen
  rfl

/-- Accompany the selected head with the exact old replay, with the exposure
    conversion inserted only when the normal checker selected that branch. -/
structure SelectedSum {ctx : SubstitutionContext} (reading : SurfaceReading ctx.source) where
  head : SurfaceReading.SumHead ctx.source
  chosen : reading.sumHead = some head
  replay : Replay ctx (.ofDecorated head.term)

def selectSum {ctx : SubstitutionContext} {reading : SurfaceReading ctx.source} (replay : Replay ctx reading) :
    Option (SelectedSum reading) :=
  observe reading.visibleSum fun
  | some head, visible =>
    some ⟨head.val, (reading.sumHead_source _).mpr (.inl ⟨head, visible, rfl⟩),
      Eq.mp (congrArg (Replay ctx) (SurfaceReading.visibleSum_operand visible).symm) replay⟩
  | none, missing =>
    observeSome reading.expose.visibleSum fun head exposed =>
      some ⟨head.val, (reading.sumHead_source _).mpr (.inr ⟨missing, head, exposed, rfl⟩),
        Eq.mp (congrArg (Replay ctx) (SurfaceReading.visibleSum_operand exposed).symm) (exposeReplay replay)⟩

theorem selectSum_complete {ctx : SubstitutionContext} {reading : SurfaceReading ctx.source}
    (replay : Replay ctx reading) {head : SurfaceReading.SumHead ctx.source} (chosen : reading.sumHead = some head) :
    ∃ selected, selectSum replay = some selected ∧ selected.head = head := by
  rcases (reading.sumHead_source head).mp chosen with ⟨_, visible, rfl⟩ | ⟨missing, _, exposed, rfl⟩
  · unfold selectSum
    rw [observe_eq visible]
    exact ⟨_, rfl, rfl⟩
  · unfold selectSum
    rw [observe_eq missing]
    dsimp only
    rw [observeSome_eq exposed]
    exact ⟨_, rfl, rfl⟩

inductive Projection where
  | first
  | second

namespace Projection

def source (projection : Projection) (body : Source .synth n d) : Source .synth n d :=
  match projection with
  | .first => .first body
  | .second => .second body

def result (projection : Projection) (head : SurfaceReading.SumHead scope) : SurfaceReading scope :=
  match projection with
  | .first => head.firstExact
  | .second => head.secondExact

def replay (projection : Projection) {ctx : SubstitutionContext} (head : SurfaceReading.SumHead ctx.source)
    (step : Replay ctx (.ofDecorated head.term)) : Replay ctx (projection.result head) :=
  match projection with
  | .first => firstReplay head step
  | .second => secondReplay head step

theorem derives (projection : Projection) {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
    {body : Source .synth ctx.n ctx.source.dimensionCount} {reading : SurfaceReading ctx.source}
    {head : SurfaceReading.SumHead ctx.source}
    (operand : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading)
    (chosen : reading.sumHead = some head) :
    Derives host recognizer (_decls := ctx.sourceDecls) (projection.source body) .synth (projection.result head) := by
  cases projection
  · exact .first operand (by simp only [SurfaceReading.first, chosen, Option.map_some, result])
  · exact .second operand (by simp only [SurfaceReading.second, chosen, Option.map_some, result])

end Projection

section Readers

variable (host : Host) (recognizer : Recognizer) {ctx : SubstitutionContext}
  {body : Source .synth ctx.n ctx.source.dimensionCount}

def readProjection (projection : Projection) (packet : Checked host recognizer ctx body) :
    Option (Checked host recognizer ctx (projection.source body)) :=
  (selectSum packet.replay).map fun picked =>
    ⟨projection.result picked.head, projection.derives packet.derives picked.chosen,
      projection.replay picked.head picked.replay⟩

theorem readProjection_complete (projection : Projection) (packet : Checked host recognizer ctx body)
    {head : SurfaceReading.SumHead ctx.source} (chosen : packet.reading.sumHead = some head) :
    ∃ result, readProjection host recognizer projection packet = some result ∧
      result.reading = projection.result head := by
  obtain ⟨selected, got, same⟩ := selectSum_complete packet.replay chosen
  let output : Checked host recognizer ctx (projection.source body) :=
    ⟨projection.result selected.head, projection.derives packet.derives selected.chosen,
      projection.replay selected.head selected.replay⟩
  refine ⟨output, ?_, congrArg projection.result same⟩
  rw [readProjection, got]
  rfl

private def converted {scope : Telescope c n} {domain : Small c} (head : Derivation c domain)
    (reading : SurfaceReading scope) (iso : FibrantIso reading.type domain) : SurfaceAt scope head :=
  ⟨DependentPiSigma.convert iso reading.member, .convert head iso reading.term, rfl⟩

private theorem converted_reads {scope : Telescope c n} {domain : Small c} (head : Derivation c domain)
    (reading : SurfaceReading scope) {iso : FibrantIso reading.type domain}
    (offered : host.lexical.conversions.query reading.formation head = some iso) :
    reading.coerce host.lexical.conversions head = some (converted head reading iso) :=
  (reading.coerce_exact _ _ _).mpr ⟨iso, offered, rfl⟩

def readAscribe (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (packet : Checked host recognizer ctx body) :
    Option (Checked host recognizer ctx (.ascribe type (.convert body))) :=
  observeSome (run host recognizer ctx.source ctx.sourceDecls type (.russell .formation)) fun goal formed =>
    observeSome (host.lexical.conversions.query packet.reading.formation goal.expected.form) fun iso offered =>
      some ⟨convertReading goal.expected.form iso,
        .ascribe ((run_iff host recognizer type (.russell .formation) goal).mp formed)
          (.convert packet.derives (converted_reads host goal.expected.form packet.reading offered)),
        convertReplay goal.expected.form iso packet.replay⟩

private def decodeIso {c : Presheaf.{0}} (code : Reading c) : FibrantIso code.formed.expected.type code.asType.type :=
  cast (congrArg (FibrantIso code.formed.expected.type) code.decodes.symm)
    (FibrantIso.identity code.formed.expected.type)

def decodedReading (code : Reading ctx.old) (reading : SurfaceReading ctx.source)
    (iso : FibrantIso reading.type code.formed.expected.type) : SurfaceReading ctx.source :=
  convertReading code.asType.form (decodeIso code) (reading := convertReading code.formed.expected.form iso)

def readAscribeCode (code : Source (.russell .code) ctx.n ctx.source.dimensionCount)
    (packet : Checked host recognizer ctx body) :
    Option (Checked host recognizer ctx (.ascribeCode code (.convert body))) :=
  observeSome (run host recognizer ctx.source ctx.sourceDecls code (.russell .code)) fun value formed =>
    observeSome (host.lexical.conversions.query packet.reading.formation value.formed.expected.form) fun iso offered =>
      some ⟨decodedReading value packet.reading iso,
        .ascribeCode ((run_iff host recognizer code (.russell .code) value).mp formed)
          (.convert packet.derives (converted_reads host value.formed.expected.form packet.reading offered)),
        convertReplay value.asType.form (decodeIso value)
          (reading := convertReading value.formed.expected.form iso)
          (convertReplay value.formed.expected.form iso packet.replay)⟩

end Readers

private theorem Projection.invert (projection : Projection) {ctx : SubstitutionContext} {host : Host}
    {recognizer : Recognizer} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {reading : SurfaceReading ctx.source}
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls) (projection.source body) .synth reading) :
    ∃ inside head, Derives host recognizer (_decls := ctx.sourceDecls) body .synth inside ∧
      inside.sumHead = some head := by
  cases projection with
  | first =>
    cases accepted with
    | first checked inferred =>
      obtain ⟨head, found, _⟩ := Option.map_eq_some_iff.mp inferred
      exact ⟨_, head, checked, found⟩
  | second =>
    cases accepted with
    | second checked inferred =>
      obtain ⟨head, found, _⟩ := Option.map_eq_some_iff.mp inferred
      exact ⟨_, head, checked, found⟩

/-- The new edges can surround any of the previously covered mixed ordinary
    routes, including λ scopes and either field of a dependent pair. -/
inductive Trail {n d : Nat} : Source .synth n d → Type where
  | mixed {body : Source .synth n d} (lower : OrdinaryMixedContexts.Trail body) : Trail body
  | projection (kind : Projection) {body : Source .synth n d} (lower : Trail body) : Trail (kind.source body)
  | ascribe (type : Source (.russell .formation) n d) {body : Source .synth n d} (lower : Trail body) :
      Trail (.ascribe type (.convert body))
  | ascribeCode (code : Source (.russell .code) n d) {body : Source .synth n d} (lower : Trail body) :
      Trail (.ascribeCode code (.convert body))

namespace Trail

private def descend : (body : Source .synth n d) →
    ((child : Source .synth n d) → child.nodes < body.nodes → List (Trail child)) → List (Trail body)
  | .first body, visit => (visit body (by simp only [Source.nodes]; omega)).map (.projection .first)
  | .second body, visit => (visit body (by simp only [Source.nodes]; omega)).map (.projection .second)
  | .ascribe type (.convert body), visit =>
    (visit body (by simp only [Source.nodes]; omega)).map (.ascribe type)
  | .ascribeCode code (.convert body), visit =>
    (visit body (by simp only [Source.nodes]; omega)).map (.ascribeCode code)
  | _, _ => []

/-- Retain old root candidates as well as the properly smaller operand
    candidates, so an unsuccessful descent cannot hide an ordinary root. -/
def enumerate (body : Source .synth n d) : List (Trail body) :=
  descend body (fun child _ => enumerate child) ++ (OrdinaryMixedContexts.Trail.enumerate body).map .mixed
termination_by body.nodes
decreasing_by assumption

theorem mem_mixed {body : Source .synth n d} {lower : OrdinaryMixedContexts.Trail body}
    (found : lower ∈ OrdinaryMixedContexts.Trail.enumerate body) : .mixed lower ∈ enumerate body := by
  rw [enumerate]
  exact List.mem_append_right _ (List.mem_map_of_mem found)

theorem mem_projection (kind : Projection) {body : Source .synth n d} {lower : Trail body}
    (found : lower ∈ enumerate body) : .projection kind lower ∈ enumerate (kind.source body) := by
  cases kind <;> rw [enumerate]
  all_goals exact List.mem_append_left _ (List.mem_map_of_mem found)

theorem mem_ascribe (type : Source (.russell .formation) n d) {body : Source .synth n d} {lower : Trail body}
    (found : lower ∈ enumerate body) : .ascribe type lower ∈ enumerate (.ascribe type (.convert body)) := by
  rw [enumerate]
  exact List.mem_append_left _ (List.mem_map_of_mem found)

theorem mem_ascribeCode (code : Source (.russell .code) n d) {body : Source .synth n d} {lower : Trail body}
    (found : lower ∈ enumerate body) : .ascribeCode code lower ∈ enumerate (.ascribeCode code (.convert body)) := by
  rw [enumerate]
  exact List.mem_append_left _ (List.mem_map_of_mem found)

end Trail

section Search

variable (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names) (ctx : SubstitutionContext)

def readTrail : {body : Source .synth ctx.n ctx.source.dimensionCount} →
    Trail body → Option (Checked host recognizer ctx body)
  | _, .mixed lower => OrdinaryMixedContexts.readTrail host recognizer resolve ctx lower
  | _, .projection kind lower => (readTrail lower).bind (readProjection host recognizer kind)
  | _, .ascribe type lower => (readTrail lower).bind (readAscribe host recognizer type)
  | _, .ascribeCode code lower => (readTrail lower).bind (readAscribeCode host recognizer code)
termination_by structural _ trail => trail

/-- At the old leaf use the independent ordinary source class. New edges
    require only that the original full written source is accepted. -/
inductive Covers : {body : Source .synth ctx.n ctx.source.dimensionCount} → Trail body → Prop where
  | mixed {body : Source .synth ctx.n ctx.source.dimensionCount}
      {lower : OrdinaryMixedContexts.Trail body} {reading : SurfaceReading ctx.source}
      (covered : OrdinaryMixedContexts.Covers host recognizer names ctx lower reading) : Covers (.mixed lower)
  | projection (kind : Projection) {body : Source .synth ctx.n ctx.source.dimensionCount} {lower : Trail body}
      (covered : Covers lower) : Covers (.projection kind lower)
  | ascribe (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
      {body : Source .synth ctx.n ctx.source.dimensionCount} {lower : Trail body}
      (covered : Covers lower) : Covers (.ascribe type lower)
  | ascribeCode (code : Source (.russell .code) ctx.n ctx.source.dimensionCount)
      {body : Source .synth ctx.n ctx.source.dimensionCount} {lower : Trail body}
      (covered : Covers lower) : Covers (.ascribeCode code lower)

theorem Covers.enumerated {body : Source .synth ctx.n ctx.source.dimensionCount} {trail : Trail body}
    (covered : Covers host recognizer (names := names) ctx trail) : trail ∈ Trail.enumerate body := by
  induction covered with
  | mixed lower => exact Trail.mem_mixed lower.enumerated
  | projection kind _ ih => exact Trail.mem_projection kind ih
  | ascribe type _ ih => exact Trail.mem_ascribe type ih
  | ascribeCode code _ ih => exact Trail.mem_ascribeCode code ih

private theorem same_synthesis {body : Source .synth ctx.n ctx.source.dimensionCount} {left right : SurfaceReading ctx.source}
    (first : Derives host recognizer (_decls := ctx.sourceDecls) body .synth left)
    (second : Derives host recognizer (_decls := ctx.sourceDecls) body .synth right) : left = right :=
  Option.some.inj (((run_iff host recognizer body .synth _).mpr first).symm.trans
    ((run_iff host recognizer body .synth _).mpr second))

theorem readTrail_available {body : Source .synth ctx.n ctx.source.dimensionCount} {trail : Trail body}
    {reading : SurfaceReading ctx.source} (covered : Covers host recognizer (names := names) ctx trail)
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading)
    (complete : resolve.Complete) : ∃ packet, readTrail host recognizer resolve ctx trail = some packet := by
  induction covered generalizing reading with
  | mixed previous =>
    obtain ⟨packet, found, _⟩ := OrdinaryMixedContexts.readTrail_complete host recognizer resolve previous complete
    exact ⟨packet, found⟩
  | projection kind _ ih =>
    obtain ⟨inside, head, original, chosen⟩ := kind.invert accepted
    obtain ⟨packet, found⟩ := ih original
    have same := same_synthesis host recognizer ctx original packet.derives
    obtain ⟨output, exactRead, _⟩ := readProjection_complete host recognizer kind packet (same ▸ chosen)
    exact ⟨output, by simp only [readTrail, found, Option.bind_some, exactRead]⟩
  | ascribe type _ ih =>
    cases accepted with
    | ascribe formed checked =>
      cases checked with
      | convert inferred coerced =>
        obtain ⟨packet, found⟩ := ih inferred
        have same := same_synthesis host recognizer ctx inferred packet.derives
        cases same
        obtain ⟨_, offered, _⟩ := (SurfaceReading.coerce_exact _ host.lexical.conversions _ _).mp coerced
        have formation := (run_iff host recognizer _ _ _).mpr formed
        simp only [readTrail, found, Option.bind_some, readAscribe]
        rw [observeSome_eq formation, observeSome_eq offered]
        exact ⟨_, rfl⟩
  | ascribeCode code _ ih =>
    cases accepted with
    | ascribeCode formed checked =>
      cases checked with
      | convert inferred coerced =>
        obtain ⟨packet, found⟩ := ih inferred
        have same := same_synthesis host recognizer ctx inferred packet.derives
        cases same
        obtain ⟨_, offered, _⟩ := (SurfaceReading.coerce_exact _ host.lexical.conversions _ _).mp coerced
        have formation := (run_iff host recognizer _ _ _).mpr formed
        simp only [readTrail, found, Option.bind_some, readAscribeCode]
        rw [observeSome_eq formation, observeSome_eq offered]
        exact ⟨_, rfl⟩

def readCut (body : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (NativeTerms.CompiledPrefix host recognizer (OrdinaryRightFibreSpines.written ctx body)) :=
  ((Trail.enumerate body).findSome? (readTrail host recognizer resolve ctx)).map Checked.prefix

/-- A covered accepted source yields a replay prefix with the exact original
    inference pulled along the actual enclosing mixed cut. -/
theorem readCut_complete {body : Source .synth ctx.n ctx.source.dimensionCount} {trail : Trail body}
    {reading : SurfaceReading ctx.source} (covered : Covers host recognizer (names := names) ctx trail)
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading)
    (complete : resolve.Complete) :
    ∃ start, readCut host recognizer resolve ctx body = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨packet, found⟩ := readTrail_available host recognizer resolve ctx covered accepted complete
  have ready : ((Trail.enumerate body).findSome? (readTrail host recognizer resolve ctx)).isSome :=
    List.findSome?_isSome_iff.mpr ⟨trail, covered.enumerated, by simp only [found, Option.isSome_some]⟩
  obtain ⟨selected, actual⟩ := Option.isSome_iff_exists.mp ready
  have same := same_synthesis host recognizer ctx selected.derives accepted
  refine ⟨selected.prefix, ?_, ?_⟩
  · unfold readCut
    rw [actual]
    rfl
  · refine (Integrated.trace_reads selected.replay.schedule).symm.trans ?_
    rw [OrdinaryRightFibreSpines.Plan.source, NativeCutProof.underSubstitution_inferred_exact,
      NativeCutProof.ofReading_inferred_exact, same]

end Search
end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryProjectionContexts
