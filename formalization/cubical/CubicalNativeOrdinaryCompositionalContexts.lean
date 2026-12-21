import CubicalNativeOrdinaryProjectionContexts

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryCompositionalContexts

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open OrdinaryRightFibreSpines (Spine)
open OrdinaryLambdaBodyReplay (binder)
open OrdinaryMixedContexts (Replay Checked readFn readArg readLeft readRight readLambda withRead_some)
open OrdinaryProjectionContexts (Projection readProjection readProjection_complete readAscribe readAscribeCode
  convertReading decodedReading observeSome_eq)
open NativeCutProof.NatNormalization

noncomputable section

/-- The same descent can repeatedly cross a binder, a dependent application,
    a pair field, a projection, and an ordinary or decoded ascription. -/
inductive Trail : {n d : Nat} → Source .synth n d → Type where
  | spine {body : Source .synth n d} (root : Spine body) : Trail body
  | function (type : Source (.russell .formation) n d) (arg : Source .check n d)
      {fn : Source .synth n d} (lower : Trail fn) : Trail (.apply (.ascribe type (.convert fn)) arg)
  | argument (fn : Source .synth n d) {arg : Source .synth n d} (lower : Trail arg) :
      Trail (.apply fn (.convert arg))
  | pairLeft (type : Source (.russell .formation) n d) (right : Source .check n d)
      {left : Source .synth n d} (lower : Trail left) : Trail (.ascribe type (.pair (.convert left) right))
  | pairRight (type : Source (.russell .formation) n d) (left : Source .check n d)
      {right : Source .synth n d} (lower : Trail right) : Trail (.ascribe type (.pair left (.convert right)))
  | lambda (type : Source (.russell .formation) n d) {body : Source .synth (n + 1) d} (lower : Trail body) :
      Trail (.ascribe type (.lambda (.convert body)))
  | projection (kind : Projection) {body : Source .synth n d} (lower : Trail body) : Trail (kind.source body)
  | ascribe (type : Source (.russell .formation) n d) {body : Source .synth n d} (lower : Trail body) :
      Trail (.ascribe type (.convert body))
  | ascribeCode (code : Source (.russell .code) n d) {body : Source .synth n d} (lower : Trail body) :
      Trail (.ascribeCode code (.convert body))

namespace Trail

/-- Treat a previously covered mixed route as one of the combined routes. -/
def ofMixed : {body : Source .synth n d} → OrdinaryMixedContexts.Trail body → Trail body
  | _, .spine root => .spine root
  | _, .function type arg lower => .function type arg (ofMixed lower)
  | _, .argument fn lower => .argument fn (ofMixed lower)
  | _, .pairLeft type right lower => .pairLeft type right (ofMixed lower)
  | _, .pairRight type left lower => .pairRight type left (ofMixed lower)
  | _, .lambda type lower => .lambda type (ofMixed lower)
termination_by structural _ trail => trail

/-- The former outer projection routes are included in the combined routes. -/
def ofProjection : {body : Source .synth n d} → OrdinaryProjectionContexts.Trail body → Trail body
  | _, .mixed lower => ofMixed lower
  | _, .projection kind lower => .projection kind (ofProjection lower)
  | _, .ascribe type lower => .ascribe type (ofProjection lower)
  | _, .ascribeCode code lower => .ascribeCode code (ofProjection lower)
termination_by structural _ trail => trail

def depth : {body : Source .synth n d} → Trail body → Nat
  | _, .spine _ => 0
  | _, .function _ _ lower | _, .argument _ lower | _, .pairLeft _ _ lower | _, .pairRight _ _ lower |
      _, .lambda _ lower | _, .projection _ lower | _, .ascribe _ lower | _, .ascribeCode _ lower =>
    lower.depth + 1
termination_by structural _ trail => trail

end Trail

variable (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)

/-- Read the proposed route using the same checker at every premise. In the
    λ case the checker and recursive reader enter the same selected binder. -/
def readTrail : (ctx : SubstitutionContext) → {body : Source .synth ctx.n ctx.source.dimensionCount} →
    Trail body → Option (Checked host recognizer ctx body)
  | ctx, _, .spine root =>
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

namespace Trail

private abbrev Smaller {n d : Nat} (body : Source .synth n d) :=
  (k : Nat) → (child : Source .synth k d) → child.nodes < body.nodes → List (Trail child)

private def functions : (body : Source .synth n d) → Smaller body → List (Trail body)
  | .apply (.ascribe type (.convert fn)) arg, descend =>
    (descend _ fn (by simp only [Source.nodes]; omega)).map (.function type arg)
  | _, _ => []

private def arguments : (body : Source .synth n d) → Smaller body → List (Trail body)
  | .apply fn (.convert arg), descend =>
    (descend _ arg (by simp only [Source.nodes]; omega)).map (.argument fn)
  | _, _ => []

private def lefts : (body : Source .synth n d) → Smaller body → List (Trail body)
  | .ascribe type (.pair (.convert lhs) rhs), descend =>
    (descend _ lhs (by simp only [Source.nodes]; omega)).map (.pairLeft type rhs)
  | _, _ => []

private def rights : (body : Source .synth n d) → Smaller body → List (Trail body)
  | .ascribe type (.pair lhs (.convert rhs)), descend =>
    (descend _ rhs (by simp only [Source.nodes]; omega)).map (.pairRight type lhs)
  | _, _ => []

private def lambdas : (body : Source .synth n d) → Smaller body → List (Trail body)
  | .ascribe type (.lambda (.convert body)), descend =>
    (descend _ body (by simp only [Source.nodes]; omega)).map (.lambda type)
  | _, _ => []

private def projections : (body : Source .synth n d) → Smaller body → List (Trail body)
  | .first body, next => (next _ body (by simp only [Source.nodes]; omega)).map (.projection .first)
  | .second body, next => (next _ body (by simp only [Source.nodes]; omega)).map (.projection .second)
  | _, _ => []

private def ascriptions : (body : Source .synth n d) → Smaller body → List (Trail body)
  | .ascribe type (.convert body), next =>
    (next _ body (by simp only [Source.nodes]; omega)).map (.ascribe type)
  | _, _ => []

private def codeAscriptions : (body : Source .synth n d) → Smaller body → List (Trail body)
  | .ascribeCode code (.convert body), next =>
    (next _ body (by simp only [Source.nodes]; omega)).map (.ascribeCode code)
  | _, _ => []

/-- Try every written contextual direction, including both possible
    children of an application or a pair, and retain the old root. -/
def enumerate (body : Source .synth n d) : List (Trail body) :=
  let next : Smaller body := fun _ child _ => enumerate child
  [functions body next, arguments body next, lefts body next, rights body next, lambdas body next,
    projections body next, ascriptions body next, codeAscriptions body next, [.spine (.parse body)]].flatten
termination_by body.nodes
decreasing_by all_goals assumption

theorem mem_spine (body : Source .synth n d) : .spine (.parse body) ∈ enumerate body := by
  rw [enumerate]
  exact List.mem_flatten.mpr ⟨[.spine (.parse body)], by simp, List.mem_cons_self⟩

theorem mem_function {fn : Source .synth n d} {lower : Trail fn}
    (type : Source (.russell .formation) n d) (arg : Source .check n d) (found : lower ∈ enumerate fn) :
    .function type arg lower ∈ enumerate (.apply (.ascribe type (.convert fn)) arg) := by
  rw [enumerate]
  exact List.mem_flatten.mpr ⟨functions _ (fun _ child _ => enumerate child), by simp, List.mem_map_of_mem found⟩

theorem mem_argument {arg : Source .synth n d} {lower : Trail arg}
    (fn : Source .synth n d) (found : lower ∈ enumerate arg) :
    .argument fn lower ∈ enumerate (.apply fn (.convert arg)) := by
  rw [enumerate]
  exact List.mem_flatten.mpr ⟨arguments _ (fun _ child _ => enumerate child), by simp, List.mem_map_of_mem found⟩

theorem mem_left {lhs : Source .synth n d} {lower : Trail lhs}
    (type : Source (.russell .formation) n d) (rhs : Source .check n d) (found : lower ∈ enumerate lhs) :
    .pairLeft type rhs lower ∈ enumerate (.ascribe type (.pair (.convert lhs) rhs)) := by
  rw [enumerate]
  exact List.mem_flatten.mpr ⟨lefts _ (fun _ child _ => enumerate child), by simp, List.mem_map_of_mem found⟩

theorem mem_right {rhs : Source .synth n d} {lower : Trail rhs}
    (type : Source (.russell .formation) n d) (lhs : Source .check n d) (found : lower ∈ enumerate rhs) :
    .pairRight type lhs lower ∈ enumerate (.ascribe type (.pair lhs (.convert rhs))) := by
  rw [enumerate]
  exact List.mem_flatten.mpr ⟨rights _ (fun _ child _ => enumerate child), by simp, List.mem_map_of_mem found⟩

theorem mem_lambda {body : Source .synth (n+1) d} {lower : Trail body}
    (type : Source (.russell .formation) n d) (found : lower ∈ enumerate body) :
    .lambda type lower ∈ enumerate (.ascribe type (.lambda (.convert body))) := by
  rw [enumerate]
  exact List.mem_flatten.mpr ⟨lambdas _ (fun _ child _ => enumerate child), by simp, List.mem_map_of_mem found⟩

theorem mem_projection (kind : Projection) {body : Source .synth n d} {lower : Trail body}
    (found : lower ∈ enumerate body) : .projection kind lower ∈ enumerate (kind.source body) := by
  cases kind <;> rw [enumerate]
  all_goals
    exact List.mem_flatten.mpr ⟨projections _ (fun _ child _ => enumerate child), by simp, List.mem_map_of_mem found⟩

theorem mem_ascribe (type : Source (.russell .formation) n d) {body : Source .synth n d} {lower : Trail body}
    (found : lower ∈ enumerate body) : .ascribe type lower ∈ enumerate (.ascribe type (.convert body)) := by
  rw [enumerate]
  exact List.mem_flatten.mpr ⟨ascriptions _ (fun _ child _ => enumerate child), by simp, List.mem_map_of_mem found⟩

theorem mem_ascribeCode (code : Source (.russell .code) n d) {body : Source .synth n d} {lower : Trail body}
    (found : lower ∈ enumerate body) : .ascribeCode code lower ∈ enumerate (.ascribeCode code (.convert body)) := by
  rw [enumerate]
  exact List.mem_flatten.mpr ⟨codeAscriptions _ (fun _ child _ => enumerate child), by simp, List.mem_map_of_mem found⟩

end Trail

/-- Independent coverage through the combined contextual rules. The checking
    premises specify the actual selected judgments and conversion offers. -/
inductive Covers (host : Host) (recognizer : Recognizer) (names : Names) :
    (ctx : SubstitutionContext) → {body : Source .synth ctx.n ctx.source.dimensionCount} →
    Trail body → SurfaceReading ctx.source → Prop where
  | spine {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
      {root : Spine body} {reading : SurfaceReading ctx.source}
      (covered : OrdinaryRightFibreSpines.Covers host recognizer (names := names) ctx root reading) :
      Covers host recognizer names ctx (.spine root) reading
  | function {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {fn : Source .synth ctx.n ctx.source.dimensionCount} {arg : Source .check ctx.n ctx.source.dimensionCount}
      {lower : Trail fn} {inside : SurfaceReading ctx.source}
      {domain : Small ctx.old} {family : Small domain.family.total}
      {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
      {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi family, .pi head tail⟩)}
      {iso : FibrantIso inside.type (domain.pi family)} {rhs : SurfaceAt ctx.source head}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
        ⟨⟨_, .pi head tail⟩, metadata⟩)
      (child : Covers host recognizer names ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation (.pi head tail) = some iso)
      (other : Derives host recognizer (_decls := ctx.sourceDecls) arg (.check ⟨⟨_, head⟩, none⟩) rhs) :
      Covers host recognizer names ctx (.function type arg lower)
        (OrdinaryApplicationContexts.functionReading head tail iso rhs)
  | argument {ctx : SubstitutionContext} {fn arg : Source .synth ctx.n ctx.source.dimensionCount}
      {lower : Trail arg} {inside fnReading : SurfaceReading ctx.source}
      {product : SurfaceReading.ProductHead ctx.source} {iso : FibrantIso inside.type product.domain}
      (other : Derives host recognizer (_decls := ctx.sourceDecls) fn .synth fnReading)
      (chosen : fnReading.productHead = some product)
      (child : Covers host recognizer names ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation product.head = some iso) :
      Covers host recognizer names ctx (.argument fn lower)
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
      (child : Covers host recognizer names ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation head = some iso)
      (other : Derives host recognizer (_decls := ctx.sourceDecls) rhs
        (.check ⟨⟨_, .pull tail (DependentPiSigma.convert iso inside.member).member⟩, none⟩) right) :
      Covers host recognizer names ctx (.pairLeft type rhs lower)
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
      (child : Covers host recognizer names ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation (.pull tail left.member.member) = some iso) :
      Covers host recognizer names ctx (.pairRight type lhs lower)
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
      (child : Covers host recognizer names (binder ctx head) lower inside)
      (converted : host.lexical.conversions.query inside.formation tail = some iso) :
      Covers host recognizer names ctx (.lambda type lower) (OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso)
  | projection {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
      {lower : Trail body} {inside : SurfaceReading ctx.source} {head : SurfaceReading.SumHead ctx.source}
      (kind : Projection) (child : Covers host recognizer names ctx lower inside)
      (selected : inside.sumHead = some head) :
      Covers host recognizer names ctx (.projection kind lower) (kind.result head)
  | ascribe {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {body : Source .synth ctx.n ctx.source.dimensionCount} {lower : Trail body}
      {goal : Lexical.TypeReading ctx.old} {inside : SurfaceReading ctx.source}
      {iso : FibrantIso inside.type goal.expected.type}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) goal)
      (child : Covers host recognizer names ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation goal.expected.form = some iso) :
      Covers host recognizer names ctx (.ascribe type lower) (convertReading goal.expected.form iso)
  | ascribeCode {ctx : SubstitutionContext} {code : Source (.russell .code) ctx.n ctx.source.dimensionCount}
      {body : Source .synth ctx.n ctx.source.dimensionCount} {lower : Trail body}
      {value : Reading ctx.old} {inside : SurfaceReading ctx.source}
      {iso : FibrantIso inside.type value.formed.expected.type}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) code (.russell .code) value)
      (child : Covers host recognizer names ctx lower inside)
      (converted : host.lexical.conversions.query inside.formation value.formed.expected.form = some iso) :
      Covers host recognizer names ctx (.ascribeCode code lower) (decodedReading value inside iso)

/-- Existing mixed coverage supplies precisely the same accepted reading in
    the combined search, including when the old route enters a λ. -/
theorem Covers.ofMixed {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryMixedContexts.Trail body} {reading : SurfaceReading ctx.source}
    (covered : OrdinaryMixedContexts.Covers host recognizer names ctx trail reading) :
    Covers host recognizer names ctx (Trail.ofMixed trail) reading := by
  induction covered with
  | spine root => exact .spine root
  | function formed _ converted other ih => exact .function formed ih converted other
  | argument other chosen _ converted ih => exact .argument other chosen ih converted
  | pairLeft formed _ converted other ih => exact .pairLeft formed ih converted other
  | pairRight formed other _ converted ih => exact .pairRight formed other ih converted
  | lambda formed _ converted ih => exact .lambda formed ih converted

private theorem projection_inversion (kind : Projection) {ctx : SubstitutionContext}
    {operand : Source .synth ctx.n ctx.source.dimensionCount} {result : SurfaceReading ctx.source}
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls) (kind.source operand) .synth result) :
    ∃ inside head, Derives host recognizer (_decls := ctx.sourceDecls) operand .synth inside ∧
      inside.sumHead = some head ∧ kind.result head = result := by
  cases kind with
  | first =>
    cases accepted with
    | first checked inferred =>
      obtain ⟨head, found, same⟩ := Option.map_eq_some_iff.mp inferred
      exact ⟨_, head, checked, found, same⟩
  | second =>
    cases accepted with
    | second checked inferred =>
      obtain ⟨head, found, same⟩ := Option.map_eq_some_iff.mp inferred
      exact ⟨_, head, checked, found, same⟩

/-- The prior projection coverage already suffices for the combined reader.
    The accepted ambient derivation supplies all of its selected heads,
    conversions and the exact written result. -/
theorem Covers.ofProjection {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryProjectionContexts.Trail body} {reading : SurfaceReading ctx.source}
    (covered : OrdinaryProjectionContexts.Covers host recognizer (names := names) ctx trail)
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading)
    (complete : resolve.Complete) : Covers host recognizer names ctx (Trail.ofProjection trail) reading := by
  induction covered generalizing reading with
  | mixed lower =>
    obtain ⟨packet, _, same⟩ := OrdinaryMixedContexts.readTrail_complete host recognizer resolve lower complete
    have oldReads := (run_iff host recognizer _ _ _).mpr packet.derives
    rw [same] at oldReads
    have acceptedReads := (run_iff host recognizer _ _ _).mpr accepted
    exact Option.some.inj (oldReads.symm.trans acceptedReads) ▸ Covers.ofMixed host recognizer lower
  | projection kind _ ih =>
    obtain ⟨inside, head, operand, selected, same⟩ := projection_inversion host recognizer kind accepted
    exact same ▸ Covers.projection kind (ih operand) selected
  | ascribe type _ ih =>
    cases accepted with
    | ascribe formed checked =>
      cases checked with
      | convert inferred converted =>
        obtain ⟨iso, offered, rfl⟩ := (SurfaceReading.coerce_exact _ host.lexical.conversions _ _).mp converted
        exact .ascribe formed (ih inferred) offered
  | ascribeCode code _ ih =>
    cases accepted with
    | ascribeCode formed checked =>
      cases checked with
      | convert inferred converted =>
        obtain ⟨iso, offered, rfl⟩ := (SurfaceReading.coerce_exact _ host.lexical.conversions _ _).mp converted
        exact .ascribeCode formed (ih inferred) offered


theorem Covers.enumerated {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {reading : SurfaceReading ctx.source}
    (covered : Covers host recognizer names ctx trail reading) : trail ∈ Trail.enumerate body := by
  induction covered with
  | spine root => rw [← root.parsed]; exact Trail.mem_spine _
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
    (covered : Covers host recognizer names ctx trail reading) (complete : resolve.Complete) :
    ∃ packet, readTrail host recognizer resolve ctx trail = some packet ∧ packet.reading = reading := by
  induction covered with
  | spine root =>
    obtain ⟨packet, found, same⟩ := OrdinaryRightFibreSpines.read_complete host recognizer resolve _ complete root
    exact ⟨⟨packet.reading, packet.derives, Replay.fromSpine packet.plan⟩,
      by simp only [readTrail, found, Option.map_some], same⟩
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

/-- Automatic enumeration and replay for one actual written mixed cut.
    No semantic equality test is needed to choose a contextual position. -/
def readCut (ctx : SubstitutionContext) (body : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (NativeTerms.CompiledPrefix host recognizer (OrdinaryRightFibreSpines.written ctx body)) :=
  ((Trail.enumerate body).findSome? (readTrail host recognizer resolve ctx)).map Checked.prefix

theorem readCut_complete {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {reading : SurfaceReading ctx.source}
    (covered : Covers host recognizer names ctx trail reading) (complete : resolve.Complete) :
    ∃ start, readCut host recognizer resolve ctx body = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨coveredPacket, found, same⟩ := readTrail_complete host recognizer resolve covered complete
  have ready : ((Trail.enumerate body).findSome? (readTrail host recognizer resolve ctx)).isSome :=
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

/-- The old accepted projection class reaches the unified default entry,
    with the same full pulled inference as before. -/
theorem readCut_projection_covered {ctx : SubstitutionContext}
    {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryProjectionContexts.Trail body} {reading : SurfaceReading ctx.source}
    (covered : OrdinaryProjectionContexts.Covers host recognizer (names := names) ctx trail)
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading)
    (complete : resolve.Complete) :
    ∃ start, readCut host recognizer resolve ctx body = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map :=
  readCut_complete host recognizer resolve (Covers.ofProjection host recognizer resolve covered accepted complete) complete

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryCompositionalContexts
