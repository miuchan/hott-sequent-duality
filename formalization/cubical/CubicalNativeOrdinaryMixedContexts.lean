import CubicalNativeOrdinaryApplicationContexts
import CubicalNativeOrdinaryLambdaBodyReplay
import CubicalNativeOrdinaryLeftFibreReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryMixedContexts

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open NativeCutProof (Step ofReading)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame)
open NativeJudgement (CompatibleStep)
open OrdinaryRightFibreReplay.NativeFrame (specializeConvert specializePairRight through)
open OrdinaryRightFibreSpines (Spine specialize)
open OrdinaryLambdaBodyReplay (binder)
open SimpleFunctions (ReductionPath)

noncomputable section

/-- A single native contextual step after specializing the accepted reading.
    Its reduct is indexed by the exact same selected member. -/
structure Replay (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) where
  reduct : NativeJudgement true ctx.target (specialize ctx reading).member
  step : CompatibleStep Integrated.searchRoots (specialize ctx reading).proof reduct

namespace Replay

variable {ctx innerCtx : SubstitutionContext} {reading : SurfaceReading ctx.source}
  {inner : SurfaceReading innerCtx.source}

private theorem unpack_step {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
    {before after : NativeJudgement true scope a}
    (step : NativeCutProof.Compatible Integrated.searchRoots (pack before) (pack after)) :
    CompatibleStep Integrated.searchRoots before after := by
  cases step with
  | atProof moved => exact moved

def fromSpine (plan : OrdinaryRightFibreSpines.Plan ctx reading) : Replay ctx reading :=
  ⟨plan.reduct.proof, unpack_step (Integrated.exact_iff_compatible.mp plan.contextual_step)⟩

/-- A frame may cross a binder. The rebuilt step remains indexed by the
    exact outer checking judgment in its own telescope. -/
def inFrame (replay : Replay innerCtx inner)
    (frame : Frame (specialize innerCtx inner).proof (specialize ctx reading).proof) : Replay ctx reading :=
  ⟨frame.rebuild replay.reduct,
    Eq.mp (congrArg (fun first => CompatibleStep Integrated.searchRoots first (frame.rebuild replay.reduct))
      frame.original) (frame.carry replay.step)⟩

theorem contextual_step (replay : Replay ctx reading) :
    Integrated.Exact (specialize ctx reading) (pack replay.reduct) :=
  Integrated.exact_iff_compatible.mpr (.atProof replay.step)

theorem schedule (replay : Replay ctx reading) :
    ReductionPath Integrated.Exact (OrdinaryRightFibreSpines.Plan.source reading) (pack replay.reduct) := by
  have structural : ReductionPath Step (OrdinaryRightFibreSpines.Plan.source reading) (specialize ctx reading) :=
    (ofReading reading).structuralSpecialization_reaches ctx.target ctx.geometry.code
  exact (structural.lift id (fun step => .single (.inl (.inl (.inl step))))).trans (.single replay.contextual_step)

end Replay

private theorem specialize_proof (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) :
    (specialize ctx reading).proof =
      (reading.term.read.eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  change (reading.term.read.allowCuts.normalizeCuts.eliminateAlong ctx.target ctx.geometry.map).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]

section Frames

variable {ctx : SubstitutionContext} {domain : Small ctx.old} {family : Small domain.family.total}
  (head : Derivation ctx.old domain) (tail : Derivation domain.family.total family)

def Replay.lambda {inside : SurfaceReading (binder ctx head).source}
    (iso : FibrantIso inside.type family) (step : Replay (binder ctx head) inside) :
    Replay ctx (OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso) := by
  apply step.inFrame
  rw [specialize_proof, specialize_proof]
  let moved := binder ctx head
  let before := specializeConvert moved.target moved.geometry.map tail iso inside.term.read
  let after := OrdinaryLambdaBodyReplay.lambdaFrame ctx head (.convert tail iso inside.term.read)
  exact ⟨fun replacement => after.rebuild (before.rebuild replacement),
    (congrArg after.rebuild before.original).trans after.original,
    fun reduction => after.carry (before.carry reduction)⟩

def Replay.pairLeft {inside : SurfaceReading ctx.source} (iso : FibrantIso inside.type domain)
    (right : SurfaceAt ctx.source (.pull tail (DependentPiSigma.convert iso inside.member).member))
    (step : Replay ctx inside) : Replay ctx (OrdinaryLeftFibreReplay.Plan.pairReading head tail iso right) := by
  apply step.inFrame
  rw [specialize_proof, specialize_proof]
  exact through (specializeConvert ctx.target ctx.geometry.map head iso inside.term.read)
    (OrdinaryLeftFibreReplay.pairLeftFrame ctx tail right.term.read (.convert head iso inside.term.read))

def Replay.pairRight {inside : SurfaceReading ctx.source} (left : SurfaceAt ctx.source head)
    (iso : FibrantIso inside.type (family.reindex left.member.member)) (step : Replay ctx inside) :
    Replay ctx (OrdinaryRightFibreSpines.Plan.pairReading tail left iso) := by
  apply step.inFrame
  rw [specialize_proof, specialize_proof]
  let selected := Derivation.pull tail left.member.member
  exact through (specializeConvert ctx.target ctx.geometry.map selected iso inside.term.read)
    (specializePairRight ctx.target ctx.geometry.map tail left.term.read (.convert selected iso inside.term.read))

def Replay.function {inside : SurfaceReading ctx.source} (iso : FibrantIso inside.type (domain.pi family))
    (arg : SurfaceAt ctx.source head) (step : Replay ctx inside) :
    Replay ctx (OrdinaryApplicationContexts.functionReading head tail iso arg) := by
  apply step.inFrame
  rw [specialize_proof, specialize_proof]
  exact through (specializeConvert ctx.target ctx.geometry.map (.pi head tail) iso inside.term.read)
    (OrdinaryApplicationContexts.functionFrame ctx tail (.convert (.pi head tail) iso inside.term.read) arg.term.read)

end Frames

def Replay.argument {ctx : SubstitutionContext} {inside : SurfaceReading ctx.source}
    (product : SurfaceReading.ProductHead ctx.source) (iso : FibrantIso inside.type product.domain)
    (step : Replay ctx inside) :
    Replay ctx (OrdinaryApplicationArgumentReplay.Plan.applicationReading product iso) := by
  apply step.inFrame
  rw [specialize_proof, specialize_proof]
  exact through (specializeConvert ctx.target ctx.geometry.map product.head iso inside.term.read)
    (OrdinaryApplicationArgumentReplay.applicationFrame ctx product.tail product.term.read
      (.convert product.head iso inside.term.read))

/-- One original, independently checked source and its native replay. -/
structure Checked (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (body : Source .synth ctx.n ctx.source.dimensionCount) where
  reading : SurfaceReading ctx.source
  derives : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading
  replay : Replay ctx reading

def Checked.prefix {host : Host} {recognizer : Recognizer} {ctx : SubstitutionContext}
    {body : Source .synth ctx.n ctx.source.dimensionCount} (packet : Checked host recognizer ctx body) :
    NativeTerms.CompiledPrefix host recognizer (OrdinaryRightFibreSpines.written ctx body) :=
  ⟨OrdinaryRightFibreSpines.Plan.source packet.reading, pack packet.replay.reduct,
    by simp only [NativeTerms.compile, (run_iff host recognizer body .synth packet.reading).mpr packet.derives,
      Option.bind_some, NativeTerms.termReading, Option.map_some, OrdinaryRightFibreSpines.Plan.source],
    packet.replay.schedule⟩

/-- The grammar marks a single descent through the written syntax. Term
    scope changes exactly at the λ edge. -/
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
  | lambda (type : Source (.russell .formation) n d) {body : Source .synth (n+1) d} (lower : Trail body) :
      Trail (.ascribe type (.lambda (.convert body)))

/-- Keep a successful checker observation in scope without deciding
    equality on native readings, and allow low-universe conversion offers. -/
private def withRead {A : Type u} {B : Type v} (available : Option A)
    (use : (item : A) → available = some item → Option B) : Option B :=
  match available with
  | none => none
  | some item => use item rfl

theorem withRead_some {A : Type u} {B : Type v} {available : Option A}
    {use : (item : A) → available = some item → Option B} {item : A} (found : available = some item) :
    withRead available use = use item found := by
  cases found
  rfl

section Readers

variable (host : Host) (recognizer : Recognizer) {ctx : SubstitutionContext}
  {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {fn left right : Source .synth ctx.n ctx.source.dimensionCount}
  {arg keep : Source .check ctx.n ctx.source.dimensionCount}
  {lambdaBody : Source .synth (ctx.n + 1) ctx.source.dimensionCount}

private def converted {scope : Telescope c n} {domain : Small c} (head : Derivation c domain)
    (reading : SurfaceReading scope) (iso : FibrantIso reading.type domain) : SurfaceAt scope head :=
  ⟨DependentPiSigma.convert iso reading.member, .convert head iso reading.term, rfl⟩

private theorem converted_reads {scope : Telescope c n} {domain : Small c} (head : Derivation c domain)
    (reading : SurfaceReading scope) {iso : FibrantIso reading.type domain}
    (offered : host.lexical.conversions.query reading.formation head = some iso) :
    reading.coerce host.lexical.conversions head = some (converted head reading iso) :=
  (reading.coerce_exact _ _ _).mpr ⟨iso, offered, rfl⟩

def readFn (inner : Checked host recognizer ctx fn) :
    Option (Checked host recognizer ctx (.apply (.ascribe type (.convert fn)) arg)) :=
  withRead (run host recognizer ctx.source ctx.sourceDecls type (.russell .formation)) fun
  | ⟨⟨_, .pi head tail⟩, metadata⟩, formed =>
    withRead (host.lexical.conversions.query inner.reading.formation (.pi head tail)) fun iso offered =>
      withRead (run host recognizer ctx.source ctx.sourceDecls arg (.check ⟨⟨_, head⟩, none⟩)) fun rhs checked =>
        have fnAt := Derives.ascribe
          ((run_iff host recognizer type (.russell .formation) ⟨⟨_, .pi head tail⟩, metadata⟩).mp formed)
          (Derives.convert inner.derives (converted_reads host (.pi head tail) inner.reading offered))
        some ⟨OrdinaryApplicationContexts.functionReading head tail iso rhs,
          .apply fnAt rfl ((run_iff host recognizer arg (.check ⟨⟨_, head⟩, none⟩) rhs).mp checked),
          inner.replay.function head tail iso rhs⟩
  | _, _ => none

def readArg (inner : Checked host recognizer ctx right) :
    Option (Checked host recognizer ctx (.apply fn (.convert right))) :=
  withRead (run host recognizer ctx.source ctx.sourceDecls fn .synth) fun fnReading inferred =>
    withRead fnReading.productHead fun product chosen =>
      withRead (host.lexical.conversions.query inner.reading.formation product.head) fun iso offered =>
        some ⟨OrdinaryApplicationArgumentReplay.Plan.applicationReading product iso,
          .apply ((run_iff host recognizer fn .synth fnReading).mp inferred) chosen
            (.convert inner.derives (converted_reads host product.head inner.reading offered)),
          inner.replay.argument product iso⟩

def readLeft (inner : Checked host recognizer ctx left) :
    Option (Checked host recognizer ctx (.ascribe type (.pair (.convert left) keep))) :=
  withRead (run host recognizer ctx.source ctx.sourceDecls type (.russell .formation)) fun
  | ⟨⟨_, .sigma head tail⟩, metadata⟩, formed =>
    withRead (host.lexical.conversions.query inner.reading.formation head) fun iso offered =>
      let selected := Derivation.pull tail (DependentPiSigma.convert iso inner.reading.member).member
      withRead (run host recognizer ctx.source ctx.sourceDecls keep (.check ⟨⟨_, selected⟩, none⟩)) fun rhs checked =>
        let goal : Lexical.TypeReading ctx.old := ⟨⟨_, .sigma head tail⟩, metadata⟩
        some ⟨OrdinaryLeftFibreReplay.Plan.pairReading head tail iso rhs,
          .ascribe ((run_iff host recognizer type (.russell .formation) goal).mp formed)
            (Derives.pair (goal := goal) (site := Lexical.IntroductionSite.direct) rfl
              (.convert inner.derives (converted_reads host head inner.reading offered))
              ((run_iff host recognizer keep (.check ⟨⟨_, selected⟩, none⟩) rhs).mp checked)),
          inner.replay.pairLeft head tail iso rhs⟩
  | _, _ => none

def readRight (inner : Checked host recognizer ctx right) :
    Option (Checked host recognizer ctx (.ascribe type (.pair keep (.convert right)))) :=
  withRead (run host recognizer ctx.source ctx.sourceDecls type (.russell .formation)) fun
  | ⟨⟨_, .sigma head tail⟩, metadata⟩, formed =>
    withRead (run host recognizer ctx.source ctx.sourceDecls keep (.check ⟨⟨_, head⟩, none⟩)) fun lhs checked =>
      let selected := Derivation.pull tail lhs.member.member
      withRead (host.lexical.conversions.query inner.reading.formation selected) fun iso offered =>
        let goal : Lexical.TypeReading ctx.old := ⟨⟨_, .sigma head tail⟩, metadata⟩
        some ⟨OrdinaryRightFibreSpines.Plan.pairReading tail lhs iso,
          .ascribe ((run_iff host recognizer type (.russell .formation) goal).mp formed)
            (Derives.pair (goal := goal) (site := Lexical.IntroductionSite.direct) rfl
              ((run_iff host recognizer keep (.check ⟨⟨_, head⟩, none⟩) lhs).mp checked)
              (.convert inner.derives (converted_reads host selected inner.reading offered))),
          inner.replay.pairRight head tail lhs iso⟩
  | _, _ => none

def readLambda (down : ∀ {domain : Small ctx.old} (head : Derivation ctx.old domain),
    Option (Checked host recognizer (binder ctx head) lambdaBody)) :
    Option (Checked host recognizer ctx (.ascribe type (.lambda (.convert lambdaBody)))) :=
  withRead (run host recognizer ctx.source ctx.sourceDecls type (.russell .formation)) fun
  | ⟨⟨_, .pi head tail⟩, metadata⟩, formed =>
    (down head).bind fun inner =>
      withRead (host.lexical.conversions.query inner.reading.formation tail) fun iso offered =>
        let goal : Lexical.TypeReading ctx.old := ⟨⟨_, .pi head tail⟩, metadata⟩
        some ⟨OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso,
          .ascribe ((run_iff host recognizer type (.russell .formation) goal).mp formed)
            (Derives.lambda (goal := goal) (site := Lexical.IntroductionSite.direct) rfl
              (.convert inner.derives (converted_reads host tail inner.reading offered))),
          inner.replay.lambda head tail iso⟩
  | _, _ => none

end Readers

namespace Trail

def depth : {body : Source .synth n d} → Trail body → Nat
  | _, .spine _ => 0
  | _, .function _ _ lower | _, .argument _ lower | _, .pairLeft _ _ lower | _, .pairRight _ _ lower |
      _, .lambda _ lower => lower.depth + 1
termination_by structural _ trail => trail

end Trail

variable (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)

/-- Read the proposed route using the real checker at every premise. In the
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

/-- Include both children whenever both are supported positions. Unsupported
    branches contribute no candidate, and the existing spine remains a leaf. -/
def enumerate (body : Source .synth n d) : List (Trail body) :=
  let descend : Smaller body := fun _ child _ => enumerate child
  functions body descend ++ arguments body descend ++ lefts body descend ++ rights body descend ++
    lambdas body descend ++ [.spine (.parse body)]
termination_by body.nodes
decreasing_by all_goals assumption

theorem mem_spine (body : Source .synth n d) : .spine (.parse body) ∈ enumerate body := by
  rw [enumerate]
  exact List.mem_append_right _ List.mem_cons_self

theorem mem_function {fn : Source .synth n d} {lower : Trail fn}
    (type : Source (.russell .formation) n d) (arg : Source .check n d) (found : lower ∈ enumerate fn) :
    .function type arg lower ∈ enumerate (.apply (.ascribe type (.convert fn)) arg) := by
  rw [enumerate]
  apply List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ _)))
  exact List.mem_append_left _ (List.mem_map_of_mem found)

theorem mem_argument {arg : Source .synth n d} {lower : Trail arg}
    (fn : Source .synth n d) (found : lower ∈ enumerate arg) :
    .argument fn lower ∈ enumerate (.apply fn (.convert arg)) := by
  rw [enumerate]
  apply List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ _)))
  exact List.mem_append_right _ (List.mem_map_of_mem found)

theorem mem_left {lhs : Source .synth n d} {lower : Trail lhs}
    (type : Source (.russell .formation) n d) (rhs : Source .check n d) (found : lower ∈ enumerate lhs) :
    .pairLeft type rhs lower ∈ enumerate (.ascribe type (.pair (.convert lhs) rhs)) := by
  rw [enumerate]
  apply List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ _))
  exact List.mem_append_right _ (List.mem_map_of_mem found)

theorem mem_right {rhs : Source .synth n d} {lower : Trail rhs}
    (type : Source (.russell .formation) n d) (lhs : Source .check n d) (found : lower ∈ enumerate rhs) :
    .pairRight type lhs lower ∈ enumerate (.ascribe type (.pair lhs (.convert rhs))) := by
  rw [enumerate]
  apply List.mem_append_left _ (List.mem_append_left _ _)
  exact List.mem_append_right _ (List.mem_map_of_mem found)

theorem mem_lambda {body : Source .synth (n+1) d} {lower : Trail body}
    (type : Source (.russell .formation) n d) (found : lower ∈ enumerate body) :
    .lambda type lower ∈ enumerate (.ascribe type (.lambda (.convert body))) := by
  rw [enumerate]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem found))

end Trail

/-- Independent coverage through all five contextual rules. The checking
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
    dsimp only [converted]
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
    dsimp only [converted]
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

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryMixedContexts
