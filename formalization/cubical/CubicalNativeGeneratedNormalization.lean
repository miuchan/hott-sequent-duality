import CubicalNativeWrittenOrdinaryStrategy
import CubicalNativeUnifiedPrincipalScheduler
import CubicalNativeOrdinaryRightFibreSpines
import CubicalNativeOrdinaryLambdaBodyReplay
import CubicalNativeOrdinaryLeftFibreReplay
import CubicalNativeOrdinaryApplicationArgumentReplay
import CubicalNativeOrdinaryApplicationContexts
import CubicalNativeOrdinaryMixedContexts
import CubicalNativeOrdinaryProjectionContexts
import CubicalNativeOrdinaryCompositionalContexts
import CubicalNativeUnifiedQuotedPathInterior
import CubicalNativeWrittenCutSpine
import CubicalNativeUniformNatHead

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeTerms

open NativeCutProof.NatNormalization
open GeneratedFormation (Names Resolver)
open ExtendedHeadDecision (GuardBasis RecursorHead)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer}

/-- Local finite quotients are indexed by the actual scopes encountered
    by the written checker, including the target of each cut. -/
abbrev GuardBases :=
  ∀ {c : Presheaf.{0}} {n : Nat}, (scope : Telescope c n) → Option (GuardBasis scope)

def CompiledPrefix.ofKan {ctx : Lexical.SubstitutionContext} {width : Nat}
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount}
    {guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (packet : MixedKanFull.Packet host recognizer ctx family cap guards walls)
    (target : {next // MixedKanFull.Root (MixedKanFull.compiledCut ctx packet.checked) next}) :
    CompiledPrefix host recognizer (MixedKanFull.writtenCut ctx family cap guards walls) :=
  ⟨MixedKanFull.compiledCut ctx packet.checked, target.val, packet.compiles,
    .single (Integrated.includes_mixedKan target.property)⟩

private noncomputable def readKan (host : Host) (recognizer : Recognizer) (bases : GuardBases)
    (ctx : Lexical.SubstitutionContext) {width : Nat}
    (family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1))
    (cap : Source .synth ctx.n ctx.source.dimensionCount)
    (guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount)
    (walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)) :
    Option (CompiledPrefix host recognizer (MixedKanFull.writtenCut ctx family cap guards walls)) := do
  let basis ← bases ctx.target
  let packet ← MixedKanFull.check host recognizer ctx family cap guards walls basis
  let target ← packet.reduct ctx
  return CompiledPrefix.ofKan packet target

private noncomputable def readCutKan (host : Host) (recognizer : Recognizer) (bases : GuardBases)
    (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    (body : Written ctx.source ctx.sourceDecls goal) : Option (CompiledPrefix host recognizer (.cut ctx body)) :=
  match body with
  | .raw term => match mode, goal, term with
    | .synth, .synth, .compose family cap guards walls => readKan host recognizer bases ctx family cap guards walls
    | _, _, _ => none
  | _ => none

/-- A full face can first appear at an enclosing written cut. Analyze that
    cut before the recursion tries an older checked source. -/
noncomputable def readMixedKan (host : Host) (recognizer : Recognizer) (bases : GuardBases) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) →
    Option (CompiledPrefix host recognizer written)
  | _, _, _, _, _, _, @Written.cut _ ctx _ body =>
    (readCutKan host recognizer bases ctx body).orElse fun _ =>
      (readMixedKan host recognizer bases body).map (CompiledPrefix.underCut ctx)
  | _, _, _, _, _, _, _ => none
termination_by structural _ _ _ _ _ _ written => written

theorem readMixedKan_full (bases : GuardBases) {ctx : Lexical.SubstitutionContext} {width : Nat}
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount}
    {guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : ExtendedHeadDecision.KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (basis : GuardBasis ctx.target) (known : bases ctx.target = some basis)
    (full : ∃ row, CutBoundary.FullWall (MixedKanFull.movedGuard ctx (guards row))) :
    ∃ start, readMixedKan host recognizer bases (MixedKanFull.writtenCut ctx family cap guards walls) = some start := by
  let packet : MixedKanFull.Packet host recognizer ctx family cap guards walls :=
    ⟨head, MixedKanFull.decide ctx guards basis⟩
  obtain ⟨chosen, target⟩ := Option.isSome_iff_exists.mp ((packet.reduct_iff ctx).mpr full)
  have checked : MixedKanFull.check host recognizer ctx family cap guards walls basis = some packet :=
    MixedKanFull.check_complete ctx head basis
  have readHere : readKan host recognizer bases ctx family cap guards walls = some (CompiledPrefix.ofKan packet chosen) := by
    simp only [readKan, Option.bind_eq_bind, known, Option.bind_some, checked, target, Option.pure_def]
  refine ⟨CompiledPrefix.ofKan packet chosen, ?_⟩
  refine (readMixedKan.eq_1 host recognizer bases .synth ctx .synth (.raw (.compose family cap guards walls))).trans ?_
  change (readKan host recognizer bases ctx family cap guards walls).orElse _ = _
  rw [readHere]
  rfl

open BoundSides (Dimension)
open ExtendedHeadDecision (KanHead)

/-- A parsed source retains the checked Kan head and, once a cut is
    encountered, the literal cut chain indexed by its composite context. -/
inductive KanSource (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1 where
  | raw {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {width : Nat}
      {family : Source (.russell .formation) n (scope.dimensionCount + 1)}
      {cap : Source .synth n scope.dimensionCount} {guards : Fin width → Dimension scope.dimensionCount}
      {walls : Fin width → Source .synth n (scope.dimensionCount + 1)}
      (head : KanHead host recognizer decls family cap guards walls) :
      KanSource host recognizer (Written.raw (.compose family cap guards walls) : Written scope decls .synth)
  | cuts {ctx : Lexical.SubstitutionContext} {width : Nat}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
      {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → Dimension ctx.source.dimensionCount}
      {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (chain : NestedKanFull.Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
      KanSource host recognizer (NestedKanFull.written chain family cap guards walls)

private def KanSource.push (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    {body : Written ctx.source ctx.sourceDecls goal} (found : KanSource host recognizer body) :
    KanSource host recognizer (.cut ctx body) := by
  cases ctx with
  | @mk old new n m source target written geometry sourceDecls targetDecls =>
    cases found with
    | raw head => exact .cuts (.single ⟨source, target, written, geometry, sourceDecls, targetDecls⟩) head
    | cuts chain head => exact .cuts (.append chain target targetDecls geometry) head

def KanSource.assemble :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → {written : Written scope decls goal} →
    NestedKanFull.Parsed host recognizer written → KanSource host recognizer written
  | _, _, _, _, _, _, _, .kan head => .raw head
  | _, _, _, _, _, _, _, .cut ctx prior => (assemble prior).push ctx

def KanSource.start (bases : GuardBases) {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal} :
    KanSource host recognizer written → Option (CompiledPrefix host recognizer written)
  | .raw _ => none
  | .cuts (ctx := ctx) chain head => do
    let basis ← bases ctx.target
    let packet := ⟨head, MixedKanFull.decide ctx _ basis⟩
    let target ← NestedKanFull.selectedReduct chain packet
    return ⟨NestedKanFull.compiled chain head, target.val, NestedKanFull.compiles chain head,
      .single (Integrated.includes_nestedKan target.property)⟩

noncomputable def readNestedKan (host : Host) (recognizer : Recognizer) (bases : GuardBases)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  (NestedKanFull.parse host recognizer written).bind fun found => (KanSource.assemble found).start bases

theorem KanSource.assemble_compiles {ctx : Lexical.SubstitutionContext} (chain : NestedKanFull.Chain ctx) {width : Nat}
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    (NestedKanFull.parse host recognizer (NestedKanFull.written chain family cap guards walls)).map KanSource.assemble =
      some (.cuts chain head) := by
  induction chain with
  | single ctx =>
    let body : Written ctx.source ctx.sourceDecls .synth := .raw (.compose family cap guards walls)
    have raw : NestedKanFull.parse host recognizer body = some (.kan head) := by
      refine (NestedKanFull.parse.eq_1 host recognizer ctx.old ctx.n ctx.source ctx.sourceDecls .synth .synth _).trans ?_
      change (KanHead.check host recognizer ctx.sourceDecls family cap guards walls).map NestedKanFull.Parsed.kan = _
      rw [KanHead.check_complete head]
      rfl
    have cut : NestedKanFull.parse host recognizer (NestedKanFull.written (.single ctx) family cap guards walls) =
        some (NestedKanFull.Parsed.cut ctx (.kan head)) :=
      (NestedKanFull.parse.eq_3 host recognizer .synth ctx .synth body).trans
        (congrArg (Option.map (NestedKanFull.Parsed.cut ctx)) raw)
    refine (congrArg (Option.map KanSource.assemble) cut).trans ?_
    cases ctx
    rfl
  | @append priorCtx prior new k target targetDecls moved geometry ih =>
    let outer := priorCtx.next target targetDecls geometry
    obtain ⟨found, parsed, assembled⟩ := Option.map_eq_some_iff.mp (ih head)
    have pushed := congrArg (KanSource.push outer) assembled
    have actual : NestedKanFull.parse host recognizer (NestedKanFull.written (.append prior target targetDecls geometry)
        family cap guards walls) = some (NestedKanFull.Parsed.cut outer found) :=
      congrArg (Option.map (NestedKanFull.Parsed.cut outer)) parsed
    refine (congrArg (Option.map KanSource.assemble) actual).trans ?_
    exact congrArg some pushed

theorem readNestedKan_full (bases : GuardBases) {ctx : Lexical.SubstitutionContext} (chain : NestedKanFull.Chain ctx)
    {width : Nat} {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (basis : GuardBasis ctx.target) (known : bases ctx.target = some basis)
    (full : ∃ row, CutBoundary.FullWall (MixedKanFull.movedGuard ctx (guards row))) :
    ∃ start, readNestedKan host recognizer bases (NestedKanFull.written chain family cap guards walls) = some start := by
  let packet : MixedKanFull.Packet host recognizer ctx family cap guards walls :=
    ⟨head, MixedKanFull.decide ctx guards basis⟩
  obtain ⟨candidate, chosen⟩ := Option.isSome_iff_exists.mp ((NestedKanFull.selectedReduct_iff chain packet).mpr full)
  obtain ⟨found, parsed, assembled⟩ := Option.map_eq_some_iff.mp (KanSource.assemble_compiles chain head)
  unfold readNestedKan
  rw [parsed, Option.bind_some, assembled]
  unfold KanSource.start
  simp only [known, Option.bind_eq_bind, Option.bind_some]
  change ∃ start, (NestedKanFull.selectedReduct chain packet).bind _ = some start
  simp only [chosen, Option.bind_some, Option.pure_def]
  exact ⟨_, rfl⟩

private def CompiledPrefix.ofPrincipal {term : Source .synth n scope.dimensionCount}
    (root : PrincipalScheduler.Root host recognizer decls term) :
    Option (CompiledPrefix host recognizer (.raw term : Written scope decls .synth)) :=
  match root.test with
  | .absent _ => none
  | .found candidate =>
    let reduced := RecursiveSystemTerms.pack candidate.val
    let proof : NativeCutProof.Compatible strategyRoots root.proof reduced :=
      .atProof (.root candidate.property)
    some ⟨root.proof, reduced, root.compiled,
      .single (.inl (.inl (.inr (proof.weakenRoots (larger := Rebuilt.exactRoots) Or.inl))))⟩

/-- The source tests can retain a checked Nat method, a full Kan wall, or
    a direct Path or Glue premise before a mixed cut hides the head. -/
noncomputable def readPrincipal (host : Host) (recognizer : Recognizer) (bases : GuardBases) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) →
    Option (CompiledPrefix host recognizer written)
  | _, _, scope, decls, mode, goal, .raw term => match mode, goal, term with
    | .synth, .synth, term => (PrincipalScheduler.readRoot host recognizer decls (bases scope) term).bind CompiledPrefix.ofPrincipal
    | .check, .check _, _ | .russell _, .russell _, _ => none
  | _, _, _, _, _, _, @Written.cut _ ctx _ body =>
    (readPrincipal host recognizer bases body).map (CompiledPrefix.underCut ctx)
  | _, _, _, _, _, _, _ => none
termination_by structural _ _ _ _ _ _ written => written

private noncomputable def readRightFibreCut (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    (body : Written ctx.source ctx.sourceDecls goal) : Option (CompiledPrefix host recognizer (.cut ctx body)) :=
  match body with
  | .raw term => match mode, goal, term with
    | .synth, .synth, .ascribe type (.pair left (.convert right)) =>
      OrdinaryRightFibreSpines.readCut host recognizer resolve ctx type left right
    | _, _, _ => none
  | _ => none

/-- A source reader at a cut can retain its exact proof through all
    additional enclosing cuts. -/
abbrev CutReader (host : Host) (recognizer : Recognizer) :=
  ∀ (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    (body : Written ctx.source ctx.sourceDecls goal), Option (CompiledPrefix host recognizer (.cut ctx body))

noncomputable def readUnderCuts {host : Host} {recognizer : Recognizer} (choose : CutReader host recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) →
    Option (CompiledPrefix host recognizer written)
  | _, _, _, _, _, _, @Written.cut _ ctx _ body =>
    (choose ctx body).orElse fun _ => (readUnderCuts choose body).map (CompiledPrefix.underCut ctx)
  | _, _, _, _, _, _, _ => none
termination_by structural _ _ _ _ _ _ written => written

/-- Read the actual ordinary redex under the checked right-fibre conversions. -/
noncomputable def readRightFibre (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  readUnderCuts (readRightFibreCut host recognizer resolve) written

theorem readRightFibre_cut (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (ctx : Lexical.SubstitutionContext) (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (left : Source .check ctx.n ctx.source.dimensionCount) (right : Source .synth ctx.n ctx.source.dimensionCount)
    {start : CompiledPrefix host recognizer (OrdinaryRightFibreReplay.writtenCut ctx type left right)}
    (checked : OrdinaryRightFibreSpines.readCut host recognizer resolve ctx type left right = some start) :
    readRightFibre host recognizer resolve (OrdinaryRightFibreReplay.writtenCut ctx type left right) = some start := by
  refine (readUnderCuts.eq_1 (readRightFibreCut host recognizer resolve) .synth ctx .synth _).trans ?_
  change (OrdinaryRightFibreSpines.readCut host recognizer resolve ctx type left right).orElse _ = _
  rw [checked]
  rfl

theorem readRightFibre_covered (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (ctx : Lexical.SubstitutionContext) (complete : resolve.Complete)
    {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {left : Source .check ctx.n ctx.source.dimensionCount} {right : Source .synth ctx.n ctx.source.dimensionCount}
    {rest : OrdinaryRightFibreSpines.Spine right} {reading : SurfaceReading ctx.source}
    (covered : OrdinaryRightFibreSpines.Covers host recognizer (names := names) ctx (.pair type left rest) reading) :
    ∃ start, readRightFibre host recognizer resolve (OrdinaryRightFibreReplay.writtenCut ctx type left right) = some start := by
  obtain ⟨start, found⟩ := OrdinaryRightFibreSpines.readCut_of_covered host recognizer resolve ctx complete covered
  exact ⟨start, readRightFibre_cut host recognizer resolve ctx type left right found⟩

theorem readRightFibre_enclosing (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    {body : Written ctx.source ctx.sourceDecls goal}
    (visible : (readRightFibre host recognizer resolve body).isSome = true) :
    (readRightFibre host recognizer resolve (.cut ctx body)).isSome = true := by
  refine (congrArg Option.isSome (readUnderCuts.eq_1 (readRightFibreCut host recognizer resolve) mode ctx goal body)).trans ?_
  cases readRightFibreCut host recognizer resolve ctx body with
  | some start => rfl
  | none => exact Option.isSome_map.trans visible

private noncomputable def readLambdaCut (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    (body : Written ctx.source ctx.sourceDecls goal) : Option (CompiledPrefix host recognizer (.cut ctx body)) :=
  match body with
  | .raw term => match mode, goal, term with
    | .synth, .synth, .ascribe type (.lambda (.convert body)) =>
      OrdinaryLambdaBodyReplay.readCut host recognizer resolve ctx type body
    | _, _, _ => none
  | _ => none

/-- Check under the actual λ binder, including the compiler's dependent
    codomain conversion and any checked right-fibre frame in its body. -/
noncomputable def readLambdaBody (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  readUnderCuts (readLambdaCut host recognizer resolve) written

theorem readLambdaBody_cut (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (ctx : Lexical.SubstitutionContext) (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (body : Source .synth (ctx.n + 1) ctx.source.dimensionCount)
    {start : CompiledPrefix host recognizer (OrdinaryLambdaBodyReplay.written ctx type body)}
    (checked : OrdinaryLambdaBodyReplay.readCut host recognizer resolve ctx type body = some start) :
    readLambdaBody host recognizer resolve (OrdinaryLambdaBodyReplay.written ctx type body) = some start := by
  refine (readUnderCuts.eq_1 (readLambdaCut host recognizer resolve) .synth ctx .synth _).trans ?_
  change (OrdinaryLambdaBodyReplay.readCut host recognizer resolve ctx type body).orElse _ = _
  rw [checked]
  rfl

private noncomputable def readLeftFibreCut (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    (body : Written ctx.source ctx.sourceDecls goal) : Option (CompiledPrefix host recognizer (.cut ctx body)) :=
  match body with
  | .raw term => match mode, goal, term with
    | .synth, .synth, .ascribe type (.pair (.convert left) right) =>
      OrdinaryLeftFibreReplay.readCut host recognizer resolve ctx type left right
    | _, _, _ => none
  | _ => none

/-- Replay in the converted first component of a dependent pair while
    retaining the checked right proof in the exact same moved fibre. -/
noncomputable def readLeftFibre (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  readUnderCuts (readLeftFibreCut host recognizer resolve) written

theorem readLeftFibre_cut (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (ctx : Lexical.SubstitutionContext) (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (left : Source .synth ctx.n ctx.source.dimensionCount) (right : Source .check ctx.n ctx.source.dimensionCount)
    {start : CompiledPrefix host recognizer (OrdinaryLeftFibreReplay.written ctx type left right)}
    (checked : OrdinaryLeftFibreReplay.readCut host recognizer resolve ctx type left right = some start) :
    readLeftFibre host recognizer resolve (OrdinaryLeftFibreReplay.written ctx type left right) = some start := by
  refine (readUnderCuts.eq_1 (readLeftFibreCut host recognizer resolve) .synth ctx .synth _).trans ?_
  change (OrdinaryLeftFibreReplay.readCut host recognizer resolve ctx type left right).orElse _ = _
  rw [checked]
  rfl

private noncomputable def readApplicationCut (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    (body : Written ctx.source ctx.sourceDecls goal) : Option (CompiledPrefix host recognizer (.cut ctx body)) :=
  match body with
  | .raw term => match mode, goal, term with
    | .synth, .synth, .apply fn (.convert arg) =>
      OrdinaryApplicationArgumentReplay.readCut host recognizer resolve ctx fn arg
    | _, _, _ => none
  | _ => none

/-- Run the original product-head and argument checkers before replaying
    the argument computation in the actual dependent application. -/
noncomputable def readApplicationArgument (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  readUnderCuts (readApplicationCut host recognizer resolve) written

theorem readApplicationArgument_cut (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (ctx : Lexical.SubstitutionContext) (fn arg : Source .synth ctx.n ctx.source.dimensionCount)
    {start : CompiledPrefix host recognizer (OrdinaryApplicationArgumentReplay.written ctx fn arg)}
    (checked : OrdinaryApplicationArgumentReplay.readCut host recognizer resolve ctx fn arg = some start) :
    readApplicationArgument host recognizer resolve (OrdinaryApplicationArgumentReplay.written ctx fn arg) = some start := by
  refine (readUnderCuts.eq_1 (readApplicationCut host recognizer resolve) .synth ctx .synth _).trans ?_
  change (OrdinaryApplicationArgumentReplay.readCut host recognizer resolve ctx fn arg).orElse _ = _
  rw [checked]
  rfl

private noncomputable def readApplicationContextCut (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    (body : Written ctx.source ctx.sourceDecls goal) : Option (CompiledPrefix host recognizer (.cut ctx body)) :=
  match body with
  | .raw term => match mode, goal, term with
    | .synth, .synth, .apply fn arg => OrdinaryApplicationContexts.readCut host recognizer resolve ctx (.apply fn arg)
    | _, _, _ => none
  | _ => none

/-- Try registered computations along the actual function and argument
    positions of a dependent application, through any enclosing cuts. -/
noncomputable def readApplicationContexts (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  readUnderCuts (readApplicationContextCut host recognizer resolve) written

theorem readApplicationContexts_covered (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (ctx : Lexical.SubstitutionContext) {fn : Source .synth ctx.n ctx.source.dimensionCount}
    {arg : Source .check ctx.n ctx.source.dimensionCount} {trail : OrdinaryApplicationContexts.Trail (.apply fn arg)}
    {reading : SurfaceReading ctx.source}
    (covered : OrdinaryApplicationContexts.Covers host recognizer (names := names) ctx trail reading)
    (complete : resolve.Complete) :
    ∃ start, readApplicationContexts host recognizer resolve
      (OrdinaryRightFibreSpines.written ctx (.apply fn arg)) = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨start, available, exactMember⟩ :=
    OrdinaryApplicationContexts.readCut_complete host recognizer resolve ctx covered complete
  refine ⟨start, (readUnderCuts.eq_1 (readApplicationContextCut host recognizer resolve) .synth ctx .synth _).trans ?_, exactMember⟩
  change (OrdinaryApplicationContexts.readCut host recognizer resolve ctx (.apply fn arg)).orElse _ = _
  rw [available]
  rfl

private noncomputable def readOrdinaryContextCut (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    (body : Written ctx.source ctx.sourceDecls goal) : Option (CompiledPrefix host recognizer (.cut ctx body)) :=
  match body with
  | .raw term => match mode, goal, term with
    | .synth, .synth, term => OrdinaryMixedContexts.readCut host recognizer resolve ctx term
    | _, _, _ => none
  | _ => none

/-- Search checked application, pair and lambda frames with the actual
    substitution at each occurrence, including below any outer cuts. -/
noncomputable def readOrdinaryContexts (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  readUnderCuts (readOrdinaryContextCut host recognizer resolve) written

theorem readOrdinaryContexts_covered (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {ctx : Lexical.SubstitutionContext} {term : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryMixedContexts.Trail term} {reading : SurfaceReading ctx.source}
    (covered : OrdinaryMixedContexts.Covers host recognizer names ctx trail reading) (complete : resolve.Complete) :
    ∃ start, readOrdinaryContexts host recognizer resolve (OrdinaryRightFibreSpines.written ctx term) = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨start, available, exactMember⟩ := OrdinaryMixedContexts.readCut_complete host recognizer resolve covered complete
  refine ⟨start, (readUnderCuts.eq_1 (readOrdinaryContextCut host recognizer resolve) .synth ctx .synth _).trans ?_, exactMember⟩
  change (OrdinaryMixedContexts.readCut host recognizer resolve ctx term).orElse _ = _
  rw [available]
  rfl

/-- Retain the ranked branch selected after assigning the actual written
    Nat argument and applying the subsequent mixed cut. -/
def readMovedNat {c' : Presheaf.{0}} {k : Nat} {target : Telescope c' k} {targetDecls : VariableDeclarations target}
    (program : NatCutHeads.Program host recognizer decls target targetDecls) :
    Option (CompiledPrefix host recognizer program.written) :=
  program.rankedReduct.map fun selected =>
    ⟨program.compiled, selected.val, program.compiles, .single (Integrated.includes_movedNat selected.property)⟩

theorem readMovedNat_available {c' : Presheaf.{0}} {k : Nat} {target : Telescope c' k}
    {targetDecls : VariableDeclarations target} (program : NatCutHeads.Program host recognizer decls target targetDecls) :
    (readMovedNat program).isSome = program.leafBeta.isSome := by
  simp only [readMovedNat, Option.isSome_map]
  unfold NatCutHeads.Program.rankedReduct
  split
  · rename_i selected
    exact (congrArg Option.isSome selected).symm
  · rename_i answer selected
    exact (congrArg Option.isSome selected).symm

private def wholeGenerators : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    GuardBasis scope → Option (FiniteGenerators c)
  | _, _, _, .finite probes => some probes
  | _, _, _, .split _ _ => none

private noncomputable def readWrappedHead (host : Host) (recognizer : Recognizer) (bases : GuardBases)
    {ctx : Lexical.SubstitutionContext} (chain : NestedKanFull.Chain ctx)
    (term : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (CompiledPrefix host recognizer (chain.applyWritten (.raw term : Written ctx.source ctx.sourceDecls .synth))) :=
  match term with
  | .compose family cap guards walls => do
    let basis ← bases ctx.target
    let packet ← NestedKanFull.check host recognizer chain family cap guards walls basis
    let target ← NestedKanFull.selectedReduct chain packet
    return ⟨NestedKanFull.compiled chain packet.checked, target.val, NestedKanFull.compiles chain packet.checked,
      .single (Integrated.includes_nestedKan target.property)⟩
  | .recursor motive base step operand => do
    let head ← RecursorHead.check host recognizer ctx.sourceDecls motive base step operand
    let plan : NatCutHeads.RecursorCut host recognizer ctx := ⟨chain, motive, base, step, operand, head⟩
    let chosen ← UniformNatHead.ranked plan ((bases ctx.target).bind wholeGenerators)
    return ⟨plan.compiled, chosen.val, plan.compiles, .single (Integrated.includes_movedNat chosen.property)⟩
  | .pathApply (.ascribe type (.path body)) position => do
    let basis ← bases ctx.target
    match MixedPathEndpoint.read host recognizer chain basis type body position with
    | some packet => do
      let chosen ← packet.reduct chain
      return ⟨packet.candidate.head.compiled chain, chosen.val, packet.candidate.compiles chain,
        .single (Integrated.includes_mixedPath chosen.property)⟩
    | none => do
      let packet ← RebuiltPathEndpoint.read host recognizer ctx type body position
      let chosen ← packet.reduct chain basis
      return ⟨packet.head.compiled chain, chosen.val, packet.compiles chain,
        .single (Integrated.includes_rebuiltPath chosen.property)⟩
  | .unglue (.ascribe type (.glue base part)) => do
    let packet ← MixedGlueBeta.read host recognizer ctx type base part
    let chosen := packet.reduct chain
    return ⟨packet.head.compiled chain, chosen.val, packet.compiles chain,
      .single (Integrated.includes_mixedGlue chosen.property)⟩
  | _ => none

/-- Read the literal written cut stack once, then test the original Kan,
    Nat, or declared Path head at its actual final scope. -/
noncomputable def readCutGenerated (host : Host) (recognizer : Recognizer) (bases : GuardBases)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  (WrittenCutSpine.read written).bind fun spine =>
    match spine with
    | .raw _ => none
    | .cuts chain term => readWrappedHead host recognizer bases chain term

theorem readCutGenerated_nat (bases : GuardBases) {ctx : Lexical.SubstitutionContext}
    (plan : NatCutHeads.RecursorCut host recognizer ctx) (probes : FiniteGenerators ctx.new)
    (basis : bases ctx.target = some (.finite probes)) :
    (readCutGenerated host recognizer bases plan.written).isSome = true ↔
      plan.moved.value = (Scoped.Read.zero ctx.target).value ∨
        ∃ pred : Scoped.Read ctx.target, plan.moved.value = pred.successor.value := by
  have ready := UniformNatHead.ranked_exact plan probes
  unfold readCutGenerated
  rw [NatCutHeads.RecursorCut.written, WrittenCutSpine.read_chain, Option.bind_some]
  change (readWrappedHead host recognizer bases plan.chain (.recursor plan.motive plan.base plan.step plan.operand)).isSome = true ↔ _
  simp only [readWrappedHead, basis, Option.bind_eq_bind, Option.bind_some, wholeGenerators,
    RecursorHead.check_complete plan.recursor, Option.pure_def]
  change ((UniformNatHead.ranked plan (some probes)).bind _).isSome = true ↔ _
  cases selected : UniformNatHead.ranked plan (some probes) <;> rw [selected] at ready <;> exact ready

theorem readCutGenerated_nat_source (bases : GuardBases) {ctx : Lexical.SubstitutionContext}
    (plan : NatCutHeads.RecursorCut host recognizer ctx)
    (head : NatCutHeads.Head host recognizer ctx.sourceDecls plan.operand)
    (constructor : (NatCutHeads.select ctx.target ctx.geometry.code 0 head).active = true) :
    (readCutGenerated host recognizer bases plan.written).isSome = true := by
  have visible := (UniformNatHead.rankedFromSource_available plan head).trans constructor
  obtain ⟨selected, found⟩ := Option.isSome_iff_exists.mp visible
  unfold readCutGenerated
  rw [NatCutHeads.RecursorCut.written, WrittenCutSpine.read_chain, Option.bind_some]
  change (readWrappedHead host recognizer bases plan.chain (.recursor plan.motive plan.base plan.step plan.operand)).isSome = true
  simp only [readWrappedHead, RecursorHead.check_complete plan.recursor, Option.bind_eq_bind, Option.bind_some,
    UniformNatHead.ranked, found, Option.orElse_some, Option.pure_def, Option.isSome_some]

theorem readCutGenerated_path (bases : GuardBases) {ctx : Lexical.SubstitutionContext}
    (chain : NestedKanFull.Chain ctx) {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {body : Source .check ctx.n (ctx.source.dimensionCount + 1)} {position : Dimension ctx.source.dimensionCount}
    (basis : GuardBasis ctx.target) (known : bases ctx.target = some basis)
    (packet : MixedPathEndpoint.Packet host recognizer ctx type body position)
    (checked : MixedPathEndpoint.read host recognizer chain basis type body position = some packet) :
    (readCutGenerated host recognizer bases (MixedPathEndpoint.written chain type body position)).isSome = true ↔
      ∃ side, ctx.geometry.map.thenMap packet.candidate.head.position = DependentPaths.endpointPosition ctx.new side := by
  have ready := packet.reduct_iff chain
  unfold readCutGenerated MixedPathEndpoint.written
  rw [WrittenCutSpine.read_chain, Option.bind_some]
  change (readWrappedHead host recognizer bases chain (.pathApply (.ascribe type (.path body)) position)).isSome = true ↔ _
  simp only [readWrappedHead, known, Option.bind_eq_bind, Option.bind_some, checked, Option.pure_def]
  cases selected : packet.reduct chain <;> rw [selected] at ready <;> exact ready

theorem readCutGenerated_rebuiltPath (bases : GuardBases) {ctx : Lexical.SubstitutionContext}
    (chain : NestedKanFull.Chain ctx) {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {body : Source .check ctx.n (ctx.source.dimensionCount + 1)} {position : Dimension ctx.source.dimensionCount}
    (basis : GuardBasis ctx.target) (known : bases ctx.target = some basis)
    (direct : MixedPathEndpoint.read host recognizer chain basis type body position = none)
    (packet : RebuiltPathEndpoint.Packet host recognizer ctx type body position)
    (checked : RebuiltPathEndpoint.read host recognizer ctx type body position = some packet) :
    (readCutGenerated host recognizer bases (MixedPathEndpoint.written chain type body position)).isSome = true ↔
      ∃ side, ctx.geometry.map.thenMap packet.head.direct.position = DependentPaths.endpointPosition ctx.new side := by
  have ready := packet.reduct_iff chain basis
  unfold readCutGenerated MixedPathEndpoint.written
  rw [WrittenCutSpine.read_chain, Option.bind_some]
  change (readWrappedHead host recognizer bases chain (.pathApply (.ascribe type (.path body)) position)).isSome = true ↔ _
  simp only [readWrappedHead, known, Option.bind_eq_bind, Option.bind_some, direct, checked, Option.pure_def]
  cases selected : packet.reduct chain basis <;> rw [selected] at ready <;> exact ready

theorem readCutGenerated_glue (bases : GuardBases) {ctx : Lexical.SubstitutionContext}
    (chain : NestedKanFull.Chain ctx) {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {base part : Source .check ctx.n ctx.source.dimensionCount}
    (packet : MixedGlueBeta.Packet host recognizer ctx type base part)
    (checked : MixedGlueBeta.read host recognizer ctx type base part = some packet) :
    (readCutGenerated host recognizer bases (MixedGlueBeta.written chain type base part)).isSome = true := by
  unfold readCutGenerated MixedGlueBeta.written
  rw [WrittenCutSpine.read_chain, Option.bind_some]
  change (readWrappedHead host recognizer bases chain (.unglue (.ascribe type (.glue base part)))).isSome = true
  simp only [readWrappedHead, checked, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]

/-- Replay the original inverse pair and whole-base β below each actual
    written cut before the structural search can hide the source head. -/
noncomputable def readRebuiltGlue (host : Host) (recognizer : Recognizer)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  (RebuiltGlueBeta.parse host recognizer written).map fun parsed =>
    ⟨parsed.spine.proofs.initial, parsed.spine.proofs.base, parsed.compiles,
      parsed.spine.forward.lift id (fun edge => .single (Integrated.includes_glue_trace edge))⟩

theorem readRebuiltGlue_available (host : Host) (recognizer : Recognizer)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    (readRebuiltGlue host recognizer written).isSome = (RebuiltGlueBeta.parse host recognizer written).isSome :=
  Option.isSome_map

/-- Keep the checker's two original projection steps under the written
    cuts before any structural cuts are spent. -/
noncomputable def readRebuiltSigma (host : Host) (recognizer : Recognizer)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  (RebuiltSigmaProjection.parse host recognizer written).map fun parsed =>
    ⟨parsed.replay.initial, parsed.replay.reduct, parsed.compiles,
      parsed.replay.forward.lift id (fun edge => .single (Integrated.includes_sigma_trace edge))⟩

theorem readRebuiltSigma_available (host : Host) (recognizer : Recognizer)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    (readRebuiltSigma host recognizer written).isSome = (RebuiltSigmaProjection.parse host recognizer written).isSome :=
  Option.isSome_map

/-- Replay native Π exposure and λ beta at the exact written source,
    including all cuts the original compiler has kept around it. -/
noncomputable def readRebuiltPi (host : Host) (recognizer : Recognizer)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  (RebuiltPiApplication.parse host recognizer written).map fun parsed =>
    ⟨parsed.replay.initial, parsed.replay.reduct, parsed.compiles,
      parsed.replay.forward.lift id (fun edge => .single (Integrated.includes_sigma_trace edge))⟩

theorem readRebuiltPi_available (host : Host) (recognizer : Recognizer)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    (readRebuiltPi host recognizer written).isSome = (RebuiltPiApplication.parse host recognizer written).isSome :=
  Option.isSome_map

/-- Read the independently checked code and outer formation, then replay
    the original quoted Path at the signed endpoint of the written cuts. -/
noncomputable def readQuotedPath (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  (QuotedPathEndpoint.readWritten resolve host recognizer bases written).map fun checked =>
    ⟨checked.initial, checked.target, checked.compiles, .single (Integrated.includes_quotedPath checked.endpoint)⟩

theorem readQuotedPath_available (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    (readQuotedPath host recognizer resolve bases written).isSome =
      (QuotedPathEndpoint.readWritten resolve host recognizer bases written).isSome := Option.isSome_map

/-- A checked quoted Path can compute its original body at an open
    coordinate. The common scheduler uses the two original contextual
    steps, with a separately verified one-cut reading in the packet. -/
noncomputable def readQuotedPathBody (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  (QuotedPathInterior.readWritten resolve host recognizer written).map fun checked =>
    ⟨checked.initial, checked.literal, checked.compiles,
      checked.literalTrace.lift id (fun edge => .single (Integrated.includes_principalRetag edge))⟩

theorem readQuotedPathBody_available (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    (readQuotedPathBody host recognizer resolve written).isSome =
      (QuotedPathInterior.readWritten resolve host recognizer written).isSome := Option.isSome_map

private noncomputable def readProjectionContextCut (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    (body : Written ctx.source ctx.sourceDecls goal) : Option (CompiledPrefix host recognizer (.cut ctx body)) :=
  match body with
  | .raw term => match mode, goal, term with
    | .synth, .synth, term => OrdinaryProjectionContexts.readCut host recognizer resolve ctx term
    | _, _, _ => none
  | _ => none

/-- Extend the ordinary mixed search through checked projections and
    ordinary or Russell ascriptions before moving the original cut. -/
noncomputable def readProjectionContexts (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  readUnderCuts (readProjectionContextCut host recognizer resolve) written

theorem readProjectionContexts_covered (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {ctx : Lexical.SubstitutionContext} {term : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryProjectionContexts.Trail term} {reading : SurfaceReading ctx.source}
    (covered : OrdinaryProjectionContexts.Covers host recognizer (names := names) ctx trail)
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls) term .synth reading) (complete : resolve.Complete) :
    ∃ start, readProjectionContexts host recognizer resolve (OrdinaryRightFibreSpines.written ctx term) = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨start, available, exactMember⟩ := OrdinaryProjectionContexts.readCut_complete host recognizer resolve ctx
    covered accepted complete
  refine ⟨start, (readUnderCuts.eq_1 (readProjectionContextCut host recognizer resolve) .synth ctx .synth _).trans ?_, exactMember⟩
  change (OrdinaryProjectionContexts.readCut host recognizer resolve ctx term).orElse _ = _
  rw [available]
  rfl

private noncomputable def readCompositionalContextCut (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (ctx : Lexical.SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    (body : Written ctx.source ctx.sourceDecls goal) : Option (CompiledPrefix host recognizer (.cut ctx body)) :=
  match body with
  | .raw term => match mode, goal, term with
    | .synth, .synth, term => OrdinaryCompositionalContexts.readCut host recognizer resolve ctx term
    | _, _, _ => none
  | _ => none

/-- The supported ordinary contexts may interleave freely, with the same
    original substitution lifted through each checked binder. -/
noncomputable def readCompositionalContexts (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  readUnderCuts (readCompositionalContextCut host recognizer resolve) written

theorem readCompositionalContexts_covered (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) {ctx : Lexical.SubstitutionContext} {term : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryCompositionalContexts.Trail term} {reading : SurfaceReading ctx.source}
    (covered : OrdinaryCompositionalContexts.Covers host recognizer names ctx trail reading) (complete : resolve.Complete) :
    ∃ start, readCompositionalContexts host recognizer resolve (OrdinaryRightFibreSpines.written ctx term) = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨start, available, exactMember⟩ := OrdinaryCompositionalContexts.readCut_complete host recognizer resolve covered complete
  refine ⟨start, (readUnderCuts.eq_1 (readCompositionalContextCut host recognizer resolve) .synth ctx .synth _).trans ?_, exactMember⟩
  change (OrdinaryCompositionalContexts.readCut host recognizer resolve ctx term).orElse _ = _
  rw [available]
  rfl

/-- Select available checked source evidence before the common proof search.
    An absent prefix falls through to the original compiler. -/
noncomputable def readGenerated (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  (readCutGenerated host recognizer bases written).orElse fun _ =>
    (readQuotedPath host recognizer resolve bases written).orElse fun _ =>
      (readQuotedPathBody host recognizer resolve written).orElse fun _ =>
        (readRebuiltGlue host recognizer written).orElse fun _ =>
          (readRebuiltSigma host recognizer written).orElse fun _ =>
            (readRebuiltPi host recognizer written).orElse fun _ =>
              (readRetag host recognizer written).orElse fun _ =>
                (readCompositionalContexts host recognizer resolve written).orElse fun _ =>
                  (WrittenOrdinaryStrategy.readPrefix resolve host recognizer written).orElse fun _ =>
                    readPrincipal host recognizer bases written

private theorem some_with_fallback {α : Type _} {first : Option α} {fallback : Unit → Option α}
    (available : (fallback ()).isSome) : (first.orElse fallback).isSome := by
  cases first
  · exact available
  · rfl

/-- The unified entry returns a checked reduction prefix on every
    covered mixed ordinary source. If it selects an earlier reader,
    both prefixes still have the same full inferred member. -/
theorem readGenerated_compositionalContexts_covered (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (bases : GuardBases)
    {ctx : Lexical.SubstitutionContext} {term : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryCompositionalContexts.Trail term} {reading : SurfaceReading ctx.source}
    (covered : OrdinaryCompositionalContexts.Covers host recognizer names ctx trail reading) (complete : resolve.Complete) :
    ∃ start, readGenerated host recognizer resolve bases (OrdinaryRightFibreSpines.written ctx term) = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨ordinary, found, reads⟩ := readCompositionalContexts_covered host recognizer resolve covered complete
  have available : (readGenerated host recognizer resolve bases (OrdinaryRightFibreSpines.written ctx term)).isSome := by
    unfold readGenerated
    apply some_with_fallback
    apply some_with_fallback
    apply some_with_fallback
    apply some_with_fallback
    apply some_with_fallback
    apply some_with_fallback
    apply some_with_fallback
    rw [found]
    rfl
  obtain ⟨chosen, selected⟩ := Option.isSome_iff_exists.mp available
  have source := Option.some.inj (chosen.compiles.symm.trans ordinary.compiles)
  exact ⟨chosen, selected, (Integrated.trace_reads chosen.trace).symm.trans
    ((congrArg NativeCutProof.inferredMember source).trans ((Integrated.trace_reads ordinary.trace).trans reads))⟩

theorem readGenerated_projectionContexts_covered (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (bases : GuardBases)
    {ctx : Lexical.SubstitutionContext} {term : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryProjectionContexts.Trail term} {reading : SurfaceReading ctx.source}
    (covered : OrdinaryProjectionContexts.Covers host recognizer (names := names) ctx trail)
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls) term .synth reading) (complete : resolve.Complete) :
    ∃ start, readGenerated host recognizer resolve bases (OrdinaryRightFibreSpines.written ctx term) = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map :=
  readGenerated_compositionalContexts_covered host recognizer resolve bases
    (OrdinaryCompositionalContexts.Covers.ofProjection host recognizer resolve covered accepted complete) complete

theorem readGenerated_ordinaryContexts_covered (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (bases : GuardBases)
    {ctx : Lexical.SubstitutionContext} {term : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryMixedContexts.Trail term} {reading : SurfaceReading ctx.source}
    (covered : OrdinaryMixedContexts.Covers host recognizer names ctx trail reading) (complete : resolve.Complete) :
    ∃ start, readGenerated host recognizer resolve bases (OrdinaryRightFibreSpines.written ctx term) = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map :=
  readGenerated_compositionalContexts_covered host recognizer resolve bases
    (OrdinaryCompositionalContexts.Covers.ofMixed host recognizer covered) complete

noncomputable def normalizeGenerated (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) (checks : Integrated.Queries)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option ((proof : NativeCutProof scope) × Integrated.Result proof) :=
  normalizeWith host recognizer checks written (readGenerated host recognizer resolve bases written)

theorem normalizeGenerated_reads (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) (checks : Integrated.Queries)
    {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal} {output : Output scope goal}
    {term : SurfaceReading scope} (checked : Written.Checks host recognizer written output)
    (selects : termReading goal output = some term) :
    ∃ answer, normalizeGenerated host recognizer resolve bases checks written = some answer ∧
      answer.2.last.inferredMember = term.inferredMember :=
  normalizeWith_reads host recognizer checks checked selects _

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeTerms
