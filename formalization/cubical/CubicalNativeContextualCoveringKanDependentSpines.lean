import CubicalNativeContextualCoveringKanSpines

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKan.DependentSpines

open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame)
open OrdinaryLambdaBodyReplay (binder)
open OrdinaryProjectionContexts (Projection)
open OrdinaryRightFibreReplay.NativeFrame (specializeConvert specializePairRight)
open OrdinaryRightFibreSpines (specialize)
open ScheduledRussellProducts (Small)
open Spines (Checked stack)
open WrittenNat (Recognizer)

noncomputable section

set_option maxHeartbeats 1200000

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}

private theorem specialize_proof (reading : SurfaceReading ctx.source) :
    (specialize ctx reading).proof =
      (reading.term.read.eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  change (reading.term.read.allowCuts.normalizeCuts.eliminateAlong ctx.target ctx.geometry.map).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]

private def converted {scope : Telescope c n} {A : Small c} (form : Derivation c A)
    (reading : SurfaceReading scope) (iso : FibrantIso reading.type A) : SurfaceAt scope form :=
  ⟨DependentPiSigma.convert iso reading.member, .convert form iso reading.term, rfl⟩

private theorem converted_reads {scope : Telescope c n} {A : Small c} (form : Derivation c A)
    (reading : SurfaceReading scope) {iso : FibrantIso reading.type A}
    (offered : host.lexical.conversions.query reading.formation form = some iso) :
    reading.coerce host.lexical.conversions form = some (converted form reading iso) :=
  (reading.coerce_exact _ _ _).mpr ⟨iso, offered, rfl⟩

section Function

private def exactFunctionFrame (product : SurfaceReading.ProductHead ctx.source)
    (arg : SurfaceAt ctx.source product.head) :
    Frame (specialize ctx (.ofDecorated product.term)).proof
      (specialize ctx (product.applyExact arg.term)).proof := by
  rw [specialize_proof, specialize_proof]
  exact OrdinaryApplicationContexts.functionFrame ctx product.tail product.term.read arg.term.read

private def exposeFrame (reading : SurfaceReading ctx.source) :
    Frame (specialize ctx reading).proof (specialize ctx reading.expose).proof := by
  rw [specialize_proof, specialize_proof]
  let rebuilt := reading.formation.rebuild (Map.identityMap ctx.old)
  let iso := rebuilt.comparison.identityIso
  let inverse : FibrantIso reading.type rebuilt.value :=
    ⟨iso.backward, iso.forward, iso.forward_backward, iso.backward_forward,
      iso.backward_preserves, iso.forward_preserves⟩
  exact specializeConvert ctx.target ctx.geometry.map rebuilt.tree inverse reading.term.read

private def functionAlong (product : SurfaceReading.ProductHead ctx.source)
    (arg : SurfaceAt ctx.source product.head) {reading : SurfaceReading ctx.source}
    (agrees : SurfaceReading.ofDecorated product.term = reading) :
    Frame (specialize ctx reading).proof (specialize ctx (product.applyExact arg.term)).proof :=
  Eq.mp (congrArg (fun start => Frame (specialize ctx start).proof
    (specialize ctx (product.applyExact arg.term)).proof) agrees) (exactFunctionFrame product arg)

/-- The chosen function frame includes exposure precisely when the
original application checker rebuilds the product head. -/
def functionFrame (reading : SurfaceReading ctx.source)
    {product : SurfaceReading.ProductHead ctx.source}
    (chosen : reading.productHead = some product) (arg : SurfaceAt ctx.source product.head) :
    Frame (specialize ctx reading).proof (specialize ctx (product.applyExact arg.term)).proof := by
  cases visible : reading.visibleProduct with
  | some found =>
    have same : found.val = product := Option.some.inj (by simpa only [SurfaceReading.productHead, visible] using chosen)
    subst product
    exact functionAlong found.val arg (SurfaceReading.visibleProduct_operand visible)
  | none =>
    cases rebuilt : reading.expose.visibleProduct with
    | none =>
      simp only [SurfaceReading.productHead, visible, rebuilt, Option.map_none] at chosen
      cases chosen
    | some found =>
      have same : found.val = product := Option.some.inj (by simpa only [SurfaceReading.productHead, visible, rebuilt, Option.map_some] using chosen)
      subst product
      exact stack (exposeFrame (ctx := ctx) reading)
        (functionAlong found.val arg (SurfaceReading.visibleProduct_operand rebuilt))

def applyFunction {fn : Source .synth ctx.n ctx.source.dimensionCount}
    {argument : Source .check ctx.n ctx.source.dimensionCount} (inside : Checked host recognizer ctx fn)
    {product : SurfaceReading.ProductHead ctx.source} (chosen : inside.reading.productHead = some product)
    {arg : SurfaceAt ctx.source product.head}
    (checked : Derives host recognizer (_decls := ctx.sourceDecls) argument (.check ⟨⟨_, product.head⟩, none⟩) arg) :
    Checked host recognizer ctx (.apply fn argument) :=
  inside.inFrame (.apply inside.derives chosen checked) (functionFrame inside.reading chosen arg)

end Function

/-- The argument conversion and the function's independently synthesized
product head determine the exact pulled codomain fibre. -/
def applyArgument {fn body : Source .synth ctx.n ctx.source.dimensionCount}
    (inside : Checked host recognizer ctx body) {reading : SurfaceReading ctx.source}
    (function : Derives host recognizer (_decls := ctx.sourceDecls) fn .synth reading)
    {product : SurfaceReading.ProductHead ctx.source} (chosen : reading.productHead = some product)
    (iso : FibrantIso inside.reading.type product.domain)
    (offered : host.lexical.conversions.query inside.reading.formation product.head = some iso) :
    Checked host recognizer ctx (.apply fn (.convert body)) := by
  have accepted : Derives host recognizer (_decls := ctx.sourceDecls) (.apply fn (.convert body)) .synth
      (OrdinaryApplicationArgumentReplay.Plan.applicationReading product iso) :=
    .apply function chosen (.convert inside.derives (converted_reads product.head inside.reading offered))
  apply inside.inFrame accepted
  rw [specialize_proof, specialize_proof]
  exact stack (specializeConvert ctx.target ctx.geometry.map product.head iso inside.reading.term.read)
    (OrdinaryApplicationArgumentReplay.applicationFrame ctx product.tail product.term.read
      (.convert product.head iso inside.reading.term.read))

section Pair

variable {domain : Small ctx.old} {family : Small domain.family.total}
  {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
  {metadata : Option (ExpectedType.StandardPathHead ⟨domain.sigma family, .sigma head tail⟩)}
  {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {body : Source .synth ctx.n ctx.source.dimensionCount} {other : Source .check ctx.n ctx.source.dimensionCount}

/-- A covered left premise is preserved in the ambient pair, and the right
premise is the original check at its selected dependent fibre. -/
def pairLeft (inside : Checked host recognizer ctx body)
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩)
    (iso : FibrantIso inside.reading.type domain)
    (offered : host.lexical.conversions.query inside.reading.formation head = some iso)
    {rhs : SurfaceAt ctx.source (.pull tail (DependentPiSigma.convert iso inside.reading.member).member)}
    (checked : Derives host recognizer (_decls := ctx.sourceDecls) other
      (.check ⟨⟨_, .pull tail (DependentPiSigma.convert iso inside.reading.member).member⟩, none⟩) rhs) :
    Checked host recognizer ctx (.ascribe type (.pair (.convert body) other)) := by
  let goal : Lexical.TypeReading ctx.old := ⟨⟨_, .sigma head tail⟩, metadata⟩
  have accepted : Derives host recognizer (_decls := ctx.sourceDecls)
      (.ascribe type (.pair (.convert body) other)) .synth (OrdinaryLeftFibreReplay.Plan.pairReading head tail iso rhs) :=
    .ascribe formed (Derives.pair (goal := goal) (site := Lexical.IntroductionSite.direct) rfl
      (.convert inside.derives (converted_reads head inside.reading offered)) checked)
  apply inside.inFrame accepted
  rw [specialize_proof, specialize_proof]
  exact stack (specializeConvert ctx.target ctx.geometry.map head iso inside.reading.term.read)
    (OrdinaryLeftFibreReplay.pairLeftFrame ctx tail rhs.term.read (.convert head iso inside.reading.term.read))

def pairRight (inside : Checked host recognizer ctx body)
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩)
    {lhs : SurfaceAt ctx.source head}
    (checked : Derives host recognizer (_decls := ctx.sourceDecls) other (.check ⟨⟨_, head⟩, none⟩) lhs)
    (iso : FibrantIso inside.reading.type (family.reindex lhs.member.member))
    (offered : host.lexical.conversions.query inside.reading.formation (.pull tail lhs.member.member) = some iso) :
    Checked host recognizer ctx (.ascribe type (.pair other (.convert body))) := by
  let goal : Lexical.TypeReading ctx.old := ⟨⟨_, .sigma head tail⟩, metadata⟩
  let selected := Derivation.pull tail lhs.member.member
  have accepted : Derives host recognizer (_decls := ctx.sourceDecls)
      (.ascribe type (.pair other (.convert body))) .synth (OrdinaryRightFibreSpines.Plan.pairReading tail lhs iso) :=
    .ascribe formed (Derives.pair (goal := goal) (site := Lexical.IntroductionSite.direct) rfl checked
      (.convert inside.derives (converted_reads selected inside.reading offered)))
  apply inside.inFrame accepted
  rw [specialize_proof, specialize_proof]
  exact stack (specializeConvert ctx.target ctx.geometry.map selected iso inside.reading.term.read)
    (specializePairRight ctx.target ctx.geometry.map tail lhs.term.read (.convert selected iso inside.reading.term.read))

end Pair

section Search

/-- A route can follow either child of a dependent application or pair,
and can pass through the existing unary written frames. -/
inductive Trail : {n d : Nat} → Source .synth n d → Type where
  | compose (family : Source (.russell .formation) n (d+1)) (cap : Source .synth n d)
      (guards : Fin width → BoundSides.Dimension d) (walls : Fin width → Source .synth n (d+1)) :
      Trail (.compose family cap guards walls)
  | ascribe (type : Source (.russell .formation) n d) {body : Source .synth n d} (lower : Trail body) :
      Trail (.ascribe type (.convert body))
  | project (kind : Projection) {body : Source .synth n d} (lower : Trail body) : Trail (kind.source body)
  | lambda (type : Source (.russell .formation) n d) {body : Source .synth (n+1) d} (lower : Trail body) :
      Trail (.ascribe type (.lambda (.convert body)))
  | function (arg : Source .check n d) {fn : Source .synth n d} (lower : Trail fn) :
      Trail (.apply fn arg)
  | argument (fn : Source .synth n d) {arg : Source .synth n d} (lower : Trail arg) :
      Trail (.apply fn (.convert arg))
  | pairLeft (type : Source (.russell .formation) n d) (right : Source .check n d)
      {left : Source .synth n d} (lower : Trail left) : Trail (.ascribe type (.pair (.convert left) right))
  | pairRight (type : Source (.russell .formation) n d) (left : Source .check n d)
      {right : Source .synth n d} (lower : Trail right) : Trail (.ascribe type (.pair left (.convert right)))

namespace Trail

def depth : {n d : Nat} → {body : Source .synth n d} → Trail body → Nat
  | _, _, _, .compose _ _ _ _ => 0
  | _, _, _, .ascribe _ lower | _, _, _, .project _ lower | _, _, _, .lambda _ lower
  | _, _, _, .function _ lower | _, _, _, .argument _ lower
  | _, _, _, .pairLeft _ _ lower | _, _, _, .pairRight _ _ lower => lower.depth + 1

private abbrev Descend {n d : Nat} (body : Source .synth n d) :=
  (k : Nat) → (child : Source .synth k d) → child.nodes < body.nodes → List (Trail child)

private def applications : (body : Source .synth n d) → Descend body → List (Trail body)
  | .apply fn arg, descend => (descend _ fn (by simp only [Source.nodes]; omega)).map (.function arg)
  | _, _ => []

private def arguments : (body : Source .synth n d) → Descend body → List (Trail body)
  | .apply fn (.convert arg), descend => (descend _ arg (by simp only [Source.nodes]; omega)).map (.argument fn)
  | _, _ => []

private def lefts : (body : Source .synth n d) → Descend body → List (Trail body)
  | .ascribe type (.pair (.convert left) right), descend =>
    (descend _ left (by simp only [Source.nodes]; omega)).map (.pairLeft type right)
  | _, _ => []

private def rights : (body : Source .synth n d) → Descend body → List (Trail body)
  | .ascribe type (.pair left (.convert right)), descend =>
    (descend _ right (by simp only [Source.nodes]; omega)).map (.pairRight type left)
  | _, _ => []

private def unary : (body : Source .synth n d) → Descend body → List (Trail body)
  | .first inner, descend => (descend _ inner (by simp only [Source.nodes]; omega)).map (.project .first)
  | .second inner, descend => (descend _ inner (by simp only [Source.nodes]; omega)).map (.project .second)
  | .ascribe type (.convert inner), descend =>
    (descend _ inner (by simp only [Source.nodes]; omega)).map (.ascribe type)
  | .ascribe type (.lambda (.convert inner)), descend =>
    (descend _ inner (by simp only [Source.nodes]; omega)).map (.lambda type)
  | .compose family cap guards walls, _ => [.compose family cap guards walls]
  | _, _ => []

/-- Enumerate both application and pair operands when they are eligible.
The first successful checked route is chosen in written operand order. -/
def enumerate (body : Source .synth n d) : List (Trail body) :=
  let descend : Descend body := fun _ child _ => enumerate child
  applications body descend ++ arguments body descend ++ lefts body descend ++ rights body descend ++ unary body descend
termination_by body.nodes
decreasing_by all_goals assumption

theorem mem_enumerate {body : Source .synth n d} (trail : Trail body) : trail ∈ enumerate body := by
  induction trail with
  | compose => simp only [enumerate, applications, arguments, lefts, rights, unary, List.nil_append, List.mem_cons_self]
  | ascribe type _ ih =>
    rw [enumerate]
    apply List.mem_append_right
    exact List.mem_map_of_mem ih
  | project kind _ ih =>
    cases kind <;> rw [enumerate] <;> apply List.mem_append_right <;> exact List.mem_map_of_mem ih
  | lambda type _ ih =>
    rw [enumerate]
    apply List.mem_append_right
    exact List.mem_map_of_mem ih
  | function arg _ ih =>
    rw [enumerate]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem ih))))
  | argument fn _ ih =>
    rw [enumerate]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem ih))))
  | pairLeft type right _ ih =>
    rw [enumerate]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ih)))
  | pairRight type left _ ih =>
    rw [enumerate]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ih))

end Trail

private def withRead {A : Type u} {B : Type v} (result : Option A)
    (use : (value : A) → result = some value → Option B) : Option B :=
  match result with
  | none => none
  | some value => use value rfl

private theorem withRead_some {A : Type u} {B : Type v} {result : Option A}
    {use : (value : A) → result = some value → Option B} {value : A} (shown : result = some value) :
    withRead result use = use value shown := by
  cases shown
  rfl

private abbrev runHere (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (term : Source mode ctx.n ctx.source.dimensionCount) (goal : Goal ctx.old mode) :=
  Unified.run host recognizer ctx.source ctx.sourceDecls term goal

variable (host : Host) (recognizer : Recognizer)
  {fn arg body : Source .synth ctx.n ctx.source.dimensionCount}
  {other : Source .check ctx.n ctx.source.dimensionCount}
  {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}

def readFunction (inside : Checked host recognizer ctx fn) :
    Option (Checked host recognizer ctx (.apply fn other)) :=
  withRead inside.reading.productHead fun product chosen =>
    withRead (runHere host recognizer ctx other (.check ⟨⟨_, product.head⟩, none⟩)) fun output accepted =>
      some (applyFunction inside chosen ((run_iff host recognizer other _ output).mp accepted))

def readArgument (inside : Checked host recognizer ctx arg) :
    Option (Checked host recognizer ctx (.apply fn (.convert arg))) :=
  withRead (runHere host recognizer ctx fn .synth) fun reading inferred =>
    withRead reading.productHead fun product chosen =>
      withRead (host.lexical.conversions.query inside.reading.formation product.head) fun iso offered =>
        some (applyArgument inside ((run_iff host recognizer fn .synth reading).mp inferred) chosen iso offered)

def readPairLeft (inside : Checked host recognizer ctx body) :
    Option (Checked host recognizer ctx (.ascribe type (.pair (.convert body) other))) :=
  withRead (runHere host recognizer ctx type (.russell .formation)) fun
  | ⟨⟨_, .sigma head tail⟩, metadata⟩, formed =>
    withRead (host.lexical.conversions.query inside.reading.formation head) fun iso offered =>
      let selected := Derivation.pull tail (DependentPiSigma.convert iso inside.reading.member).member
      withRead (runHere host recognizer ctx other (.check ⟨⟨_, selected⟩, none⟩)) fun rhs checked =>
        let sum : Lexical.TypeReading ctx.old := ⟨⟨_, .sigma head tail⟩, metadata⟩
        some (pairLeft inside ((run_iff host recognizer type (.russell .formation) sum).mp formed) iso offered
          ((run_iff host recognizer other (.check ⟨⟨_, selected⟩, none⟩) rhs).mp checked))
  | _, _ => none

def readPairRight (inside : Checked host recognizer ctx body) :
    Option (Checked host recognizer ctx (.ascribe type (.pair other (.convert body)))) :=
  withRead (runHere host recognizer ctx type (.russell .formation)) fun
  | ⟨⟨_, .sigma head tail⟩, metadata⟩, formed =>
    withRead (runHere host recognizer ctx other (.check ⟨⟨_, head⟩, none⟩)) fun lhs checked =>
      let selected := Derivation.pull tail lhs.member.member
      withRead (host.lexical.conversions.query inside.reading.formation selected) fun iso offered =>
        let sum : Lexical.TypeReading ctx.old := ⟨⟨_, .sigma head tail⟩, metadata⟩
        some (pairRight inside ((run_iff host recognizer type (.russell .formation) sum).mp formed)
          ((run_iff host recognizer other (.check ⟨⟨_, head⟩, none⟩) lhs).mp checked) iso offered)
  | _, _ => none

theorem readFunction_exact (inside : Checked host recognizer ctx fn)
    {product : SurfaceReading.ProductHead ctx.source} (chosen : inside.reading.productHead = some product)
    {value : SurfaceAt ctx.source product.head}
    (checked : Derives host recognizer (_decls := ctx.sourceDecls) other (.check ⟨⟨_, product.head⟩, none⟩) value) :
    readFunction host recognizer inside = some (applyFunction inside chosen checked) := by
  rw [readFunction, withRead_some chosen, withRead_some ((run_iff _ _ _ _ _).mpr checked)]

theorem readArgument_exact (inside : Checked host recognizer ctx arg) {reading : SurfaceReading ctx.source}
    (function : Derives host recognizer (_decls := ctx.sourceDecls) fn .synth reading)
    {product : SurfaceReading.ProductHead ctx.source} (chosen : reading.productHead = some product)
    (iso : FibrantIso inside.reading.type product.domain)
    (offered : host.lexical.conversions.query inside.reading.formation product.head = some iso) :
    readArgument host recognizer inside = some (applyArgument inside function chosen iso offered) := by
  rw [readArgument, withRead_some ((run_iff _ _ _ _ _).mpr function), withRead_some chosen, withRead_some offered]

section PairExact

variable {domain : Small ctx.old} {family : Small domain.family.total}
  {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
  {metadata : Option (ExpectedType.StandardPathHead ⟨domain.sigma family, .sigma head tail⟩)}

theorem readPairLeft_exact (inside : Checked host recognizer ctx body)
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩)
    (iso : FibrantIso inside.reading.type domain)
    (offered : host.lexical.conversions.query inside.reading.formation head = some iso)
    {rhs : SurfaceAt ctx.source (.pull tail (DependentPiSigma.convert iso inside.reading.member).member)}
    (checked : Derives host recognizer (_decls := ctx.sourceDecls) other
      (.check ⟨⟨_, .pull tail (DependentPiSigma.convert iso inside.reading.member).member⟩, none⟩) rhs) :
    readPairLeft host recognizer inside = some (pairLeft inside formed iso offered checked) := by
  rw [readPairLeft, withRead_some ((run_iff _ _ _ _ _).mpr formed)]
  simp only [withRead_some offered, withRead_some ((run_iff _ _ _ _ _).mpr checked)]

theorem readPairRight_exact (inside : Checked host recognizer ctx body)
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩)
    {lhs : SurfaceAt ctx.source head}
    (checked : Derives host recognizer (_decls := ctx.sourceDecls) other (.check ⟨⟨_, head⟩, none⟩) lhs)
    (iso : FibrantIso inside.reading.type (family.reindex lhs.member.member))
    (offered : host.lexical.conversions.query inside.reading.formation (.pull tail lhs.member.member) = some iso) :
    readPairRight host recognizer inside = some (pairRight inside formed checked iso offered) := by
  rw [readPairRight, withRead_some ((run_iff _ _ _ _ _).mpr formed)]
  simp only [withRead_some ((run_iff _ _ _ _ _).mpr checked), withRead_some offered]

end PairExact

private def readAscribe (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (inside : Checked host recognizer ctx body) :
    Option (Checked host recognizer ctx (.ascribe type (.convert body))) :=
  withRead (runHere host recognizer ctx type (.russell .formation)) fun wanted formed =>
    withRead (host.lexical.conversions.query inside.reading.formation wanted.expected.form) fun iso offered =>
      some (inside.ascribe ((run_iff host recognizer type (.russell .formation) wanted).mp formed) iso offered)

private def readProject (kind : Projection) (inside : Checked host recognizer ctx body) :
    Option (Checked host recognizer ctx (kind.source body)) :=
  withRead inside.reading.sumHead fun _ chosen => some (inside.project kind chosen)

private def readBinder (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    {under : Source .synth (ctx.n + 1) ctx.source.dimensionCount}
    (down : ∀ {domain : Small ctx.old} (head : Derivation ctx.old domain),
      Option (Checked host recognizer (binder ctx head) under)) :
    Option (Checked host recognizer ctx (.ascribe type (.lambda (.convert under)))) :=
  withRead (runHere host recognizer ctx type (.russell .formation)) fun
  | ⟨⟨_, .pi head tail⟩, metadata⟩, formed =>
    (down head).bind fun inner =>
      withRead (host.lexical.conversions.query inner.reading.formation tail) fun iso offered =>
        let product : Lexical.TypeReading ctx.old := ⟨⟨_, .pi head tail⟩, metadata⟩
        some (Checked.lambda head tail inner ((run_iff host recognizer type (.russell .formation) product).mp formed) iso offered)
  | _, _ => none

def readTrail (bases : CoveringKan.Bases) : (ctx : SubstitutionContext) →
    {body : Source .synth ctx.n ctx.source.dimensionCount} → Trail body → Option (Checked host recognizer ctx body)
  | ctx, _, .compose family cap guards walls =>
    Spines.readTrail host recognizer bases ctx (.compose family cap guards walls)
  | ctx, _, .ascribe type lower => (readTrail bases ctx lower).bind (readAscribe host recognizer type)
  | ctx, _, .project kind lower => (readTrail bases ctx lower).bind (readProject host recognizer kind)
  | ctx, _, .lambda type lower => readBinder host recognizer type (fun head => readTrail bases (binder ctx head) lower)
  | ctx, _, .function _ lower => (readTrail bases ctx lower).bind (readFunction host recognizer)
  | ctx, _, .argument _ lower => (readTrail bases ctx lower).bind (readArgument host recognizer)
  | ctx, _, .pairLeft _ _ lower => (readTrail bases ctx lower).bind (readPairLeft host recognizer)
  | ctx, _, .pairRight _ _ lower => (readTrail bases ctx lower).bind (readPairRight host recognizer)
termination_by _ _ trail => trail.depth
decreasing_by
  all_goals simp only [Trail.depth]
  all_goals exact Nat.lt_succ_self _

theorem readTrail_compose (bases : CoveringKan.Bases)
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount}
    {guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : ExtendedHeadDecision.KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (cover : CoveringKan.JointCover ctx guards)
    (basis : FiniteGenerators ctx.new) (available : bases ctx.target = some basis) :
    readTrail host recognizer bases ctx (.compose family cap guards walls) =
      some (Spines.atCompose (ctx := ctx) head cover) := by
  rw [readTrail]
  exact Spines.readTrail_compose host recognizer bases head cover basis available

theorem readTrail_function (bases : CoveringKan.Bases) (lower : Trail fn) (arg : Source .check ctx.n ctx.source.dimensionCount) :
    readTrail host recognizer bases ctx (.function arg lower) =
      (readTrail host recognizer bases ctx lower).bind (readFunction host recognizer) := by
  rw [readTrail]

theorem readTrail_argument (bases : CoveringKan.Bases) (fn : Source .synth ctx.n ctx.source.dimensionCount) (lower : Trail arg) :
    readTrail host recognizer bases ctx (.argument fn lower) =
      (readTrail host recognizer bases ctx lower).bind (readArgument host recognizer) := by
  rw [readTrail]

theorem readTrail_pairLeft (bases : CoveringKan.Bases) (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (other : Source .check ctx.n ctx.source.dimensionCount) (lower : Trail body) :
    readTrail host recognizer bases ctx (.pairLeft type other lower) =
      (readTrail host recognizer bases ctx lower).bind (readPairLeft host recognizer) := by
  rw [readTrail]

theorem readTrail_pairRight (bases : CoveringKan.Bases) (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (other : Source .check ctx.n ctx.source.dimensionCount) (lower : Trail body) :
    readTrail host recognizer bases ctx (.pairRight type other lower) =
      (readTrail host recognizer bases ctx lower).bind (readPairRight host recognizer) := by
  rw [readTrail]

def readChecked (bases : CoveringKan.Bases) (ctx : SubstitutionContext)
    (body : Source .synth ctx.n ctx.source.dimensionCount) : Option (Checked host recognizer ctx body) :=
  (Trail.enumerate body).findSome? (readTrail host recognizer bases ctx)

theorem readChecked_iff (bases : CoveringKan.Bases) (ctx : SubstitutionContext)
    (body : Source .synth ctx.n ctx.source.dimensionCount) :
    (readChecked host recognizer bases ctx body).isSome = true ↔
      ∃ trail : Trail body, (readTrail host recognizer bases ctx trail).isSome = true := by
  unfold readChecked
  exact List.findSome?_isSome_iff.trans ⟨fun ⟨trail, _, found⟩ => ⟨trail, found⟩,
    fun ⟨trail, found⟩ => ⟨trail, trail.mem_enumerate, found⟩⟩

def readSource (bases : CoveringKan.Bases) (ctx : SubstitutionContext)
    (body : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (SourceStep host recognizer (OrdinaryRightFibreSpines.written ctx body)) :=
  (readChecked host recognizer bases ctx body).map Checked.sourceStep

theorem readSource_iff (bases : CoveringKan.Bases) (ctx : SubstitutionContext)
    (body : Source .synth ctx.n ctx.source.dimensionCount) :
    (readSource host recognizer bases ctx body).isSome = true ↔
      ∃ trail : Trail body, (readTrail host recognizer bases ctx trail).isSome = true := by
  rw [readSource, Option.isSome_map, readChecked_iff]

/-- Any selected route reads the exact complete inference of the original
accepted source, irrespective of which eligible operand supplied the route. -/
theorem readSource_reads (bases : CoveringKan.Bases)
    {step : SourceStep host recognizer (OrdinaryRightFibreSpines.written ctx body)}
    (selected : readSource host recognizer bases ctx body = some step)
    {reading : SurfaceReading ctx.source}
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading) :
    step.target.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨packet, _, rfl⟩ := Option.map_eq_some_iff.mp selected
  have same : packet.reading = reading :=
    Option.some.inj (((run_iff _ _ _ _ _).mpr packet.derives).symm.trans ((run_iff _ _ _ _ _).mpr accepted))
  refine packet.sourceStep.reads.symm.trans ?_
  change ((NativeCutProof.ofReading packet.reading).underSubstitution ctx.target ctx.geometry.code).inferredMember =
    reading.inferredMember.onPullback ctx.geometry.map
  rw [NativeCutProof.underSubstitution_inferred_exact, NativeCutProof.ofReading_inferred_exact, same]


end Search


end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKan.DependentSpines
