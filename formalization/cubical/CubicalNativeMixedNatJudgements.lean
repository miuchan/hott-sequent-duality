import CubicalNativeWrittenNatJudgements
import CubicalNativePrincipalPremisePeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.MixedNat

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open BoundSides (Dimension)
open DependentPaths (Ambient Endpoints BoundaryMatches endpointSite pathType formPath)
open Lexical (TypeReading IntroductionSite choosePi chooseSigma choosePath chooseGlue)
open ExpectedType (lambdaResult pairResult introducePath introduceGlue)
open WrittenNat (Recognizer checkNat zeroReading succReading recReading)
open Scoped (Read)

set_option maxHeartbeats 3000000
noncomputable section

inductive Mode where
  | synth
  | check

/-- Both modes use the original lexical terms, formations and dimensions.
    Mixed subterms may occur in any of the recursive premises below. -/
inductive Source : Mode → Nat → Nat → Type where
  | ordinary {mode : Mode} (term : LexicalTerm n d) : Source mode n d
  | ascribe (type : Expr .formation n d) (body : Source .check n d) : Source .synth n d
  | convert (body : Source .synth n d) : Source .check n d
  | lambda (body : Source .check (n + 1) d) : Source .check n d
  | apply (fn : Source .synth n d) (arg : Source .check n d) : Source .synth n d
  | pair (left right : Source .check n d) : Source .check n d
  | first (pair : Source .synth n d) : Source .synth n d
  | second (pair : Source .synth n d) : Source .synth n d
  | path (body : Source .check n (d + 1)) : Source .check n d
  | pathApply (proof : Source .synth n d) (position : Dimension d) : Source .synth n d
  | glue (base part : Source .check n d) : Source .check n d
  | unglue (proof : Source .synth n d) : Source .synth n d
  | compose (family : Expr .formation n (d + 1)) (cap : Source .synth n d)
      (guards : Fin width → Dimension d) (walls : Fin width → Source .synth n (d + 1)) : Source .synth n d
  | system (type : Expr .formation n d) (guards : Fin width → Dimension d)
      (rows : Fin width → Source .check n d) : Source .synth n d
  | zero : Source .synth n d
  | succ (arg : Source .synth n d) : Source .synth n d
  | recursor (motive : Expr .formation (n + 1) d) (base : Source .check n d)
      (step : Source .check (n + 2) d) (input : Source .synth n d) : Source .synth n d

def Source.nodes : Source mode n d → Nat
  | .ordinary _ | .zero => 1
  | .ascribe _ body | .convert body | .lambda body | .first body | .second body |
    .path body | .pathApply body _ | .unglue body | .succ body => body.nodes + 1
  | .apply fn arg | .pair fn arg | .glue fn arg => fn.nodes + arg.nodes + 1
  | .compose _ cap _ walls => cap.nodes + (List.ofFn fun i => (walls i).nodes).sum + 1
  | .system _ _ rows => (List.ofFn fun i => (rows i).nodes).sum + 1
  | .recursor _ base step input => base.nodes + step.nodes + input.nodes + 1

private theorem le_sum_of_node {value : Nat} {nodes : List Nat} (found : value ∈ nodes) : value ≤ nodes.sum := by
  induction nodes with
  | nil => cases found
  | cons head tail smaller =>
    rw [List.mem_cons] at found
    rw [List.sum_cons]
    rcases found with rfl | found
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (smaller found) (Nat.le_add_left _ _)

private theorem Source.compose_wall_nodes (family : Expr .formation n (d + 1)) (cap : Source .synth n d)
    (guards : Fin width → Dimension d) (walls : Fin width → Source .synth n (d + 1)) (i : Fin width) :
    (walls i).nodes < (Source.compose family cap guards walls).nodes := by
  have included : (walls i).nodes ∈ List.ofFn (fun j => (walls j).nodes) := List.mem_ofFn.mpr ⟨i, rfl⟩
  have limit := le_sum_of_node included
  simp only [Source.nodes]
  omega

private theorem Source.system_row_nodes (type : Expr .formation n d)
    (guards : Fin width → Dimension d) (rows : Fin width → Source .check n d) (i : Fin width) :
    (rows i).nodes < (Source.system type guards rows).nodes := by
  have included : (rows i).nodes ∈ List.ofFn (fun j => (rows j).nodes) := List.mem_ofFn.mpr ⟨i, rfl⟩
  exact Nat.lt_succ_of_le (le_sum_of_node included)

private theorem Source.lambda_nodes (body : Source .check (n + 1) d) :
    body.nodes < (Source.lambda body).nodes := Nat.lt_succ_self _

private theorem Source.path_nodes (body : Source .check n (d + 1)) :
    body.nodes < (Source.path body).nodes := Nat.lt_succ_self _

private theorem Source.part_nodes (base part : Source .check n d) :
    part.nodes < (Source.glue base part).nodes := by
  simp only [Source.nodes]
  omega

private theorem Source.step_nodes (motive : Expr .formation (n + 1) d)
    (base : Source .check n d) (step : Source .check (n + 2) d) (input : Source .synth n d) :
    step.nodes < (Source.recursor motive base step input).nodes := by
  simp only [Source.nodes]
  omega

inductive Goal (c : Presheaf.{0}) : Mode → Type 1 where
  | synth : Goal c .synth
  | check (type : TypeReading c) : Goal c .check

abbrev Output (scope : Telescope c n) : {mode : Mode} → Goal c mode → Type 1
  | _, .synth => SurfaceReading scope
  | _, .check goal => SurfaceAt scope goal.expected.form

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}

abbrev rowScope (scope : Telescope c n) (guard : Dimension scope.dimensionCount) :=
  scope.face (WrittenFace.ofScoped scope guard).interpret.face

abbrev rowForm (form : Derivation c type) (scope : Telescope c n) (guard : Dimension scope.dimensionCount) :=
  Derivation.pull form (forgetFace (WrittenFace.ofScoped scope guard).interpret.face)

/-- A typed system retains conversions of the independently checked branch cuts on every literal intersection. -/
structure SystemEvidence {width : Nat} {type : Small c} (form : Derivation c type)
    (guards : Fin width → Dimension scope.dimensionCount)
    (rows : ∀ i, SurfaceAt (rowScope scope (guards i)) (rowForm form scope (guards i))) : Prop where
  covers : ∀ {d} (p : c.At d), ∃ i, (WrittenFace.ofScoped scope (guards i)).interpret.face.holds p
  agrees : ∀ i j, NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
    (s := .face scope (CheckedTermSystems.intersection (WrittenFace.ofScoped scope (guards i)).interpret.face
      (WrittenFace.ofScoped scope (guards j)).interpret.face))
    (NativeSystemProofTables.cutOn (rows i).term.read.allowCuts fun active => active.1)
    (NativeSystemProofTables.cutOn (rows j).term.read.allowCuts fun active => active.2)

def systemTable {width : Nat} {type : Small c} (form : Derivation c type)
    (guards : Fin width → Dimension scope.dimensionCount)
    (rows : ∀ i, SurfaceAt (rowScope scope (guards i)) (rowForm form scope (guards i)))
    (checked : SystemEvidence form guards rows) :
    NativeSystemProofTables.Table scope form (fun i => WrittenFace.ofScoped scope (guards i)) where
  members i := (rows i).member
  proofs i := (rows i).term.read.allowCuts
  reads i := by
    rw [← (rows i).term.read.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]
    exact (rows i).formation
  covers := checked.covers
  overlap := checked.agrees

def systemReading {width : Nat} {type : Small c} (form : Derivation c type)
    (guards : Fin width → Dimension scope.dimensionCount)
    (rows : ∀ i, SurfaceAt (rowScope scope (guards i)) (rowForm form scope (guards i)))
    (checked : SystemEvidence form guards rows) : SurfaceReading scope :=
  (NativeSystemProofTables.compiled (systemTable form guards rows checked)).normalReading

/-- Test complete coverage and the exact chosen native conversions on all the literal overlaps. -/
def checkSystem {width : Nat} {type : Small c} (form : Derivation c type)
    (guards : Fin width → Dimension scope.dimensionCount)
    (rows : ∀ i, SurfaceAt (rowScope scope (guards i)) (rowForm form scope (guards i))) : Option (SurfaceReading scope) := by
  classical
  exact if checked : SystemEvidence form guards rows then some (systemReading form guards rows checked) else none

theorem checkSystem_exact {width : Nat} {type : Small c} (form : Derivation c type)
    (guards : Fin width → Dimension scope.dimensionCount)
    (rows : ∀ i, SurfaceAt (rowScope scope (guards i)) (rowForm form scope (guards i))) (result : SurfaceReading scope) :
    checkSystem form guards rows = some result ↔ ∃ checked, systemReading form guards rows checked = result := by
  unfold checkSystem
  split <;> simp_all

private def ordinary (host : Host) (scope : Telescope c n) (decls : VariableDeclarations scope)
    (term : LexicalTerm n scope.dimensionCount) : (goal : Goal c mode) → Option (Output scope goal)
  | .synth => Lexical.synthesizeWithDeclarations host.lexical scope decls term
  | .check goal => Lexical.checkWithDeclarations host.lexical scope decls term goal

private def OrdinaryChecks (host : Host) (scope : Telescope c n) (decls : VariableDeclarations scope)
    (term : LexicalTerm n scope.dimensionCount) : (goal : Goal c mode) → Output scope goal → Prop
  | .synth, result => Lexical.Synthesizes host.lexical scope decls term result
  | .check goal, result => Lexical.Checks host.lexical scope decls term goal result

private theorem ordinary_iff (host : Host) (scope : Telescope c n) (decls : VariableDeclarations scope)
    (term : LexicalTerm n scope.dimensionCount) (goal : Goal c mode) (result : Output scope goal) :
    ordinary host scope decls term goal = some result ↔ OrdinaryChecks host scope decls term goal result := by
  cases goal with
  | synth => exact Lexical.synthesize_iff host.lexical scope decls term result
  | check goal => exact Lexical.check_iff host.lexical scope decls term goal result

def runFuel (host : Host) (recognizer : Recognizer) :
    Nat → {c : Presheaf.{0}} → {n : Nat} → (scope : Telescope c n) → VariableDeclarations scope →
      {mode : Mode} → Source mode n scope.dimensionCount → (goal : Goal c mode) → Option (Output scope goal)
  | 0, _, _, _, _, _, _, _ => none
  | _ + 1, _, _, scope, decls, _, .ordinary term, goal => ordinary host scope decls term goal
  | fuel + 1, _, _, scope, decls, _, .ascribe type body, .synth => do
    let goal ← LexicalRussell.Direct.infer host scope decls type
    let result ← runFuel host recognizer fuel scope decls body (.check goal)
    return .ofDecorated result.term
  | fuel + 1, _, _, scope, decls, _, .convert body, .check goal => do
    let result ← runFuel host recognizer fuel scope decls body .synth
    result.coerce host.lexical.conversions goal.expected.form
  | fuel + 1, _, _, scope, decls, _, .lambda body, .check goal =>
    (choosePi goal.expected).bind fun chosen =>
      (ExpectedType.checkLambdaAt chosen.head fun head tail =>
        runFuel host recognizer fuel (scope.term _) (decls.termExtension head) body (.check ⟨⟨_, tail⟩, none⟩))
        |>.map chosen.site.finish
  | fuel + 1, _, _, scope, decls, _, .apply fn arg, .synth => do
    let function ← runFuel host recognizer fuel scope decls fn .synth
    let head ← function.productHead
    let operand ← runFuel host recognizer fuel scope decls arg (.check ⟨⟨_, head.head⟩, none⟩)
    return head.applyExact operand.term
  | fuel + 1, _, _, scope, decls, _, .pair lhs rhs, .check goal =>
    (chooseSigma goal.expected).bind fun chosen =>
      (ExpectedType.checkPairAt chosen.head
        (fun head => runFuel host recognizer fuel scope decls lhs (.check ⟨⟨_, head⟩, none⟩))
        (fun tail => runFuel host recognizer fuel scope decls rhs (.check ⟨⟨_, tail⟩, none⟩))).map chosen.site.finish
  | fuel + 1, _, _, scope, decls, _, .first body, .synth => do
    let result ← runFuel host recognizer fuel scope decls body .synth
    result.first
  | fuel + 1, _, _, scope, decls, _, .second body, .synth => do
    let result ← runFuel host recognizer fuel scope decls body .synth
    result.second
  | fuel + 1, _, _, scope, decls, _, .path body, .check goal =>
    (choosePath host.lexical goal).bind fun chosen =>
      (chosen.head.checkOptional (fun expected =>
        runFuel host recognizer fuel scope.dimension decls.dimensionExtension body (.check ⟨expected, none⟩))
        host.lexical.pathBoundary).map chosen.site.finish
  | fuel + 1, _, _, scope, decls, _, .pathApply body position, .synth => do
    let result ← runFuel host recognizer fuel scope decls body .synth
    result.pathApplyScoped position
  | fuel + 1, _, _, scope, decls, _, .glue base part, .check goal =>
    (chooseGlue goal.expected).bind fun chosen =>
      (chosen.head.checkOptional
        (fun expected => runFuel host recognizer fuel scope decls base (.check ⟨expected, none⟩))
        (fun face expected => runFuel host recognizer fuel (scope.face face) (decls.faceExtension face)
          part (.check ⟨expected, none⟩))
        host.lexical.glueBoundary).map chosen.site.finish
  | fuel + 1, _, _, scope, decls, _, .unglue body, .synth => do
    let result ← runFuel host recognizer fuel scope decls body .synth
    result.unglue
  | fuel + 1, _, _, scope, decls, _, .compose family cap guards walls, .synth => do
    let ambient ← LexicalRussell.Direct.infer host scope.dimension decls.dimensionExtension family
    let lower ← runFuel host recognizer fuel scope decls cap .synth
    let names := fun i => WrittenFace.ofScoped scope (guards i)
    let faces := fun i => (names i).interpret.face
    let sides ← allTable (fun i =>
      runFuel host recognizer fuel (.dimension (.face scope (faces i)))
        (decls.faceExtension (faces i)).dimensionExtension (walls i) .synth)
    CutBoundary.compose host.lexical ambient lower ⟨_, names, sides⟩
  | fuel + 1, _, _, scope, decls, _, .system type guards rows, .synth => do
    let formed ← LexicalRussell.Direct.infer host scope decls type
    let checked ← allTable (fun i =>
      runFuel host recognizer fuel (rowScope scope (guards i))
        (decls.faceExtension (WrittenFace.ofScoped scope (guards i)).interpret.face)
        (rows i) (.check ⟨⟨_, rowForm formed.expected.form scope (guards i)⟩, none⟩))
    checkSystem formed.expected.form guards checked
  | _ + 1, _, _, scope, _, _, .zero, .synth => some (zeroReading scope)
  | fuel + 1, _, _, scope, decls, _, .succ body, .synth => do
    let reading ← runFuel host recognizer fuel scope decls body .synth
    let value ← checkNat recognizer reading
    return succReading value
  | fuel + 1, _, _, scope, decls, _, .recursor motive base step input, .synth => do
    let family ← LexicalRussell.Direct.infer host (scope.term (natural _))
      (decls.termExtension (naturalForm _)) motive
    let form := family.expected.form
    let first ← runFuel host recognizer fuel scope decls base (.check ⟨⟨_, .pull form zero.member⟩, none⟩)
    let next ← runFuel host recognizer fuel (stepScope scope family.expected.type) (stepDecls decls form)
      step (.check ⟨⟨_, .pull form (stepIndex family.expected.type)⟩, none⟩)
    let reading ← runFuel host recognizer fuel scope decls input .synth
    let value ← checkNat recognizer reading
    return recReading form first next value

def run (host : Host) (recognizer : Recognizer) (scope : Telescope c n) (decls : VariableDeclarations scope)
    (term : Source mode n scope.dimensionCount) (goal : Goal c mode) : Option (Output scope goal) :=
  runFuel host recognizer term.nodes scope decls term goal

/-- The recursively generated source judgments use the original
    introductions, projections and actual selected premises. -/
inductive Derives (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {_decls : VariableDeclarations scope} →
      {mode : Mode} → Source mode n scope.dimensionCount → (goal : Goal c mode) → Output scope goal → Prop
  | ordinary {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : LexicalTerm n scope.dimensionCount} {goal : Goal c mode} {result : Output scope goal}
      (accepted : OrdinaryChecks host scope decls term goal result) :
      Derives host recognizer (_decls := decls) (.ordinary term) goal result
  | ascribe {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Expr .formation n scope.dimensionCount} {term : Source .check n scope.dimensionCount}
      {goal : TypeReading c} {result : SurfaceAt scope goal.expected.form}
      (formed : Forms host scope decls type goal)
      (checked : Derives host recognizer (_decls := decls) term (.check goal) result) :
      Derives host recognizer (_decls := decls) (.ascribe type term) .synth (.ofDecorated result.term)
  | convert {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : Source .synth n scope.dimensionCount} {goal : TypeReading c}
      {reading : SurfaceReading scope} {result : SurfaceAt scope goal.expected.form}
      (inferred : Derives host recognizer (_decls := decls) term .synth reading)
      (converted : reading.coerce host.lexical.conversions goal.expected.form = some result) :
      Derives host recognizer (_decls := decls) (.convert term) (.check goal) result
  | lambda {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .check (n + 1) scope.dimensionCount} {goal : TypeReading c}
      {domain : Small c} {range : Small domain.family.total}
      {head : Derivation c domain} {tail : Derivation _ range}
      {site : IntroductionSite goal.expected ⟨domain.pi range, .pi head tail⟩}
      {inside : SurfaceAt (scope.term domain) tail}
      (chosen : choosePi goal.expected = some ⟨_, site, .formed head tail⟩)
      (bodyAt : Derives host recognizer (_decls := decls.termExtension head) body (.check ⟨⟨_, tail⟩, none⟩) inside) :
      Derives host recognizer (_decls := decls) (.lambda body) (.check goal) (site.finish (lambdaResult head inside))
  | apply {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {fn : Source .synth n scope.dimensionCount} {arg : Source .check n scope.dimensionCount}
      {function : SurfaceReading scope} {head : SurfaceReading.ProductHead scope} {operand : SurfaceAt scope head.head}
      (fnAt : Derives host recognizer (_decls := decls) fn .synth function)
      (selected : function.productHead = some head)
      (argAt : Derives host recognizer (_decls := decls) arg (.check ⟨⟨_, head.head⟩, none⟩) operand) :
      Derives host recognizer (_decls := decls) (.apply fn arg) .synth (head.applyExact operand.term)
  | pair {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {lhs rhs : Source .check n scope.dimensionCount} {goal : TypeReading c}
      {domain : Small c} {range : Small domain.family.total}
      {head : Derivation c domain} {tail : Derivation _ range}
      {site : IntroductionSite goal.expected ⟨domain.sigma range, .sigma head tail⟩}
      {first : SurfaceAt scope head} {next : SurfaceAt scope (.pull tail first.member.member)}
      (chosen : chooseSigma goal.expected = some ⟨_, site, .formed head tail⟩)
      (left : Derives host recognizer (_decls := decls) lhs (.check ⟨⟨_, head⟩, none⟩) first)
      (right : Derives host recognizer (_decls := decls) rhs (.check ⟨⟨_, .pull tail first.member.member⟩, none⟩) next) :
      Derives host recognizer (_decls := decls) (.pair lhs rhs) (.check goal) (site.finish (pairResult tail first next))
  | first {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .synth n scope.dimensionCount} {entry result : SurfaceReading scope}
      (bodyAt : Derives host recognizer (_decls := decls) body .synth entry) (selected : entry.first = some result) :
      Derives host recognizer (_decls := decls) (.first body) .synth result
  | second {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .synth n scope.dimensionCount} {entry result : SurfaceReading scope}
      (bodyAt : Derives host recognizer (_decls := decls) body .synth entry) (selected : entry.second = some result) :
      Derives host recognizer (_decls := decls) (.second body) .synth result
  | path {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .check n (scope.dimensionCount + 1)} {goal : TypeReading c}
      {ambient : Ambient c} {form : Derivation _ ambient} {ends : Endpoints ambient}
      {site : IntroductionSite goal.expected ⟨pathType ends, formPath form ends⟩}
      {inside : SurfaceAt scope.dimension form} {boundary : DependentPaths.BoundaryCheck ambient}
      (chosen : choosePath host.lexical goal = some ⟨_, site, .formed form ends⟩)
      (bodyAt : Derives host recognizer (_decls := decls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) inside)
      (offered : host.lexical.pathBoundary ambient = some boundary) (fits : BoundaryMatches inside.member ends) :
      Derives host recognizer (_decls := decls) (.path body) (.check goal) (site.finish (introducePath form ends inside fits))
  | pathApply {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .synth n scope.dimensionCount} {position : Dimension scope.dimensionCount}
      {entry result : SurfaceReading scope} (bodyAt : Derives host recognizer (_decls := decls) body .synth entry)
      (selected : entry.pathApplyScoped position = some result) :
      Derives host recognizer (_decls := decls) (.pathApply body position) .synth result
  | glue {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {base part : Source .check n scope.dimensionCount} {goal : TypeReading c}
      {formed : DependentGlue.Formation c} {site : IntroductionSite goal.expected ⟨formed.type, formed.tree⟩}
      {whole : SurfaceAt scope formed.base} {localPart : SurfaceAt (scope.face formed.input.face) formed.part}
      {boundary : DependentGlue.BoundaryCheck formed.input}
      (chosen : chooseGlue goal.expected = some ⟨_, site, .formed formed⟩)
      (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, formed.base⟩, none⟩) whole)
      (partAt : Derives host recognizer (_decls := decls.faceExtension formed.input.face)
        part (.check ⟨⟨_, formed.part⟩, none⟩) localPart)
      (offered : host.lexical.glueBoundary formed.input = some boundary)
      (fits : DependentGlue.Compatible formed.input whole.member localPart.member) :
      Derives host recognizer (_decls := decls) (.glue base part) (.check goal) (site.finish (introduceGlue formed whole localPart fits))
  | unglue {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .synth n scope.dimensionCount} {entry result : SurfaceReading scope}
      (bodyAt : Derives host recognizer (_decls := decls) body .synth entry) (selected : entry.unglue = some result) :
      Derives host recognizer (_decls := decls) (.unglue body) .synth result
  | compose {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {family : Expr .formation n (scope.dimensionCount + 1)} {cap : Source .synth n scope.dimensionCount}
      {guards : Fin width → Dimension scope.dimensionCount} {walls : Fin width → Source .synth n (scope.dimensionCount + 1)}
      {ambient : TypeReading (Russell.UATransport.intervalProduct c)} {lower : SurfaceReading scope}
      {sides : (i : Fin width) → SurfaceReading (.dimension (.face scope (WrittenFace.ofScoped scope (guards i)).interpret.face))}
      (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
      (capAt : Derives host recognizer (_decls := decls) cap .synth lower)
      (wallsAt : ∀ i, Derives host recognizer (_decls := (decls.faceExtension
        (WrittenFace.ofScoped scope (guards i)).interpret.face).dimensionExtension) (walls i) .synth (sides i))
      (boundary : CutBoundary.KanPremises host.lexical ambient lower ⟨width, fun i => WrittenFace.ofScoped scope (guards i), sides⟩) :
      Derives host recognizer (_decls := decls) (.compose family cap guards walls) .synth boundary.result
  | system {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Expr .formation n scope.dimensionCount} {guards : Fin width → Dimension scope.dimensionCount}
      {rows : Fin width → Source .check n scope.dimensionCount} {formed : TypeReading c}
      {checked : ∀ i, SurfaceAt (rowScope scope (guards i)) (rowForm formed.expected.form scope (guards i))}
      (typeAt : Forms host scope decls type formed)
      (rowsAt : ∀ i, Derives host recognizer (_decls := decls.faceExtension (WrittenFace.ofScoped scope (guards i)).interpret.face)
        (rows i) (.check ⟨⟨_, rowForm formed.expected.form scope (guards i)⟩, none⟩) (checked i))
      (evidence : SystemEvidence formed.expected.form guards checked) :
      Derives host recognizer (_decls := decls) (.system type guards rows) .synth (systemReading formed.expected.form guards checked evidence)
  | zero {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} :
      Derives host recognizer (_decls := decls) .zero .synth (zeroReading scope)
  | succ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .synth n scope.dimensionCount} {entry : SurfaceReading scope} {value : Read scope}
      (bodyAt : Derives host recognizer (_decls := decls) body .synth entry) (isNat : checkNat recognizer entry = some value) :
      Derives host recognizer (_decls := decls) (.succ body) .synth (succReading value)
  | recursor {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {motive : Expr .formation (n + 1) scope.dimensionCount} {base : Source .check n scope.dimensionCount}
      {step : Source .check (n + 2) scope.dimensionCount} {input : Source .synth n scope.dimensionCount}
      {family : TypeReading (natural c).family.total}
      {first : SurfaceAt scope (.pull family.expected.form zero.member)}
      {next : SurfaceAt (stepScope scope family.expected.type) (.pull family.expected.form (stepIndex family.expected.type))}
      {entry : SurfaceReading scope} {value : Read scope}
      (formed : Forms host (.term scope (natural c)) (decls.termExtension (naturalForm c)) motive family)
      (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, .pull family.expected.form zero.member⟩, none⟩) first)
      (stepAt : Derives host recognizer (_decls := stepDecls decls family.expected.form)
        step (.check ⟨⟨_, .pull family.expected.form (stepIndex family.expected.type)⟩, none⟩) next)
      (argAt : Derives host recognizer (_decls := decls) input .synth entry)
      (isNat : checkNat recognizer entry = some value) :
      Derives host recognizer (_decls := decls) (.recursor motive base step input) .synth
        (recReading family.expected.form first next value)


theorem soundFuel (host : Host) (recognizer : Recognizer) (fuel : Nat) :
    ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {mode : Mode} (term : Source mode n scope.dimensionCount) (goal : Goal c mode) {result : Output scope goal},
      runFuel host recognizer fuel scope decls term goal = some result →
        Derives host recognizer (_decls := decls) term goal result := by
  induction fuel with
  | zero =>
    intro c n scope decls mode term goal result accepted
    cases accepted
  | succ fuel ih =>
    intro c n scope decls mode term goal result accepted
    cases term with
    | ordinary term => exact .ordinary ((ordinary_iff host scope decls term goal result).mp accepted)
    | ascribe type body =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨goal, formed, localRead, reads, rfl⟩ := accepted
      exact .ascribe ((LexicalRussell.Direct.infer_iff host scope decls type goal).mp formed)
        (ih body (.check goal) reads)
    | convert body =>
      cases goal with
      | check goal =>
        simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
        obtain ⟨entry, inferred, converted⟩ := accepted
        exact .convert (ih body .synth inferred) converted
    | lambda body =>
      cases goal with
      | check goal =>
        simp only [runFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
        obtain ⟨⟨⟨_, _⟩, site, view⟩, chosen, localRead, reads, rfl⟩ := accepted
        cases view with
        | formed head tail =>
          obtain ⟨bodyRead, readBody, rfl⟩ := (ExpectedType.checkLambdaAt_exact head tail _ localRead).mp reads
          exact .lambda chosen (ih (scope := scope.term _) (decls := decls.termExtension head) body (.check ⟨⟨_, tail⟩, none⟩) readBody)
    | apply fn arg =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨function, fnRead, head, selected, operand, argRead, rfl⟩ := accepted
      exact .apply (ih fn .synth fnRead) selected (ih arg (.check ⟨⟨_, head.head⟩, none⟩) argRead)
    | pair lhs rhs =>
      cases goal with
      | check goal =>
        simp only [runFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
        obtain ⟨⟨⟨_, _⟩, site, view⟩, chosen, localRead, reads, rfl⟩ := accepted
        cases view with
        | formed head tail =>
          obtain ⟨first, readFirst, next, readNext, rfl⟩ := (ExpectedType.checkPairAt_exact head tail _ _ localRead).mp reads
          exact .pair chosen (ih lhs (.check ⟨⟨_, head⟩, none⟩) readFirst)
            (ih rhs (.check ⟨⟨_, .pull tail first.member.member⟩, none⟩) readNext)
    | first body =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨entry, reads, selected⟩ := accepted
      exact .first (ih body .synth reads) selected
    | second body =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨entry, reads, selected⟩ := accepted
      exact .second (ih body .synth reads) selected
    | path body =>
      cases goal with
      | check goal =>
        simp only [runFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
        obtain ⟨⟨_, site, view⟩, chosen, localRead, reads, rfl⟩ := accepted
        cases view with
        | formed form ends =>
          obtain ⟨inside, boundary, readBody, offered, fits, rfl⟩ :=
            (ExpectedType.StandardPathHead.checkOptional_formed_exact form ends _ _ localRead).mp reads
          exact .path chosen (ih (scope := scope.dimension) (decls := decls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) readBody) offered fits
    | pathApply body position =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨entry, reads, selected⟩ := accepted
      exact .pathApply (ih body .synth reads) selected
    | glue base part =>
      cases goal with
      | check goal =>
        simp only [runFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
        obtain ⟨⟨_, site, view⟩, chosen, localRead, reads, rfl⟩ := accepted
        cases view with
        | formed formed =>
          obtain ⟨whole, localPart, boundary, readBase, readPart, offered, fits, rfl⟩ :=
            (ExpectedType.GlueHead.checkOptional_formed_exact formed _ _ _ localRead).mp reads
          exact .glue chosen (ih base (.check ⟨⟨_, formed.base⟩, none⟩) readBase)
            (ih (scope := scope.face formed.input.face) (decls := decls.faceExtension formed.input.face)
              part (.check ⟨⟨_, formed.part⟩, none⟩) readPart) offered fits
    | unglue body =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨entry, reads, selected⟩ := accepted
      exact .unglue (ih body .synth reads) selected
    | compose family cap guards walls =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨ambient, familyAt, lower, lowerAt, sides, sidesAt, checked⟩ := accepted
      obtain ⟨boundary, rfl⟩ := (CutBoundary.compose_exact _ _ _ _ _).mp checked
      exact .compose ((LexicalRussell.Direct.infer_iff _ _ _ _ _).mp familyAt) (ih cap .synth lowerAt)
        (fun i => ih (scope := .dimension (.face scope (WrittenFace.ofScoped scope (guards i)).interpret.face))
          (decls := (decls.faceExtension (WrittenFace.ofScoped scope (guards i)).interpret.face).dimensionExtension)
          (walls i) .synth (allTable_get sidesAt i)) boundary
    | system type guards rows =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨formed, typeAt, checked, rowsAt, result⟩ := accepted
      obtain ⟨evidence, rfl⟩ := (checkSystem_exact _ _ _ _).mp result
      exact .system ((LexicalRussell.Direct.infer_iff _ _ _ _ _).mp typeAt)
        (fun i => ih (scope := rowScope scope (guards i))
          (decls := decls.faceExtension (WrittenFace.ofScoped scope (guards i)).interpret.face)
          (rows i) (.check ⟨⟨_, rowForm formed.expected.form scope (guards i)⟩, none⟩) (allTable_get rowsAt i)) evidence
    | zero =>
      cases goal
      have same : zeroReading scope = result := Option.some.inj accepted
      exact same ▸ .zero
    | succ body =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨entry, reads, value, isNat, rfl⟩ := accepted
      exact .succ (ih body .synth reads) isNat
    | recursor motive base step input =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨family, formed, first, readsBase, next, readsStep, entry, readsArg, value, isNat, rfl⟩ := accepted
      exact .recursor ((LexicalRussell.Direct.infer_iff host (scope.term (natural c))
        (decls.termExtension (naturalForm c)) motive family).mp formed)
        (ih base (.check ⟨⟨_, .pull family.expected.form zero.member⟩, none⟩) readsBase)
        (ih (scope := stepScope scope family.expected.type) (decls := stepDecls decls family.expected.form) step
          (.check ⟨⟨_, .pull family.expected.form (stepIndex family.expected.type)⟩, none⟩) readsStep)
        (ih input .synth readsArg) isNat


theorem completeFuel (host : Host) (recognizer : Recognizer) {fuel : Nat}
    {term : Source mode n scope.dimensionCount} {goal : Goal c mode} {result : Output scope goal}
    (accepted : Derives host recognizer (_decls := decls) term goal result) (enough : term.nodes ≤ fuel) :
    runFuel host recognizer fuel scope decls term goal = some result := by
  induction accepted generalizing fuel <;> cases fuel
  all_goals try solve | simp [Source.nodes] at enough
  case ordinary.succ accepted fuel => exact (ordinary_iff host _ _ _ _ _).mpr accepted
  case ascribe.succ formed checked ih fuel =>
    simp only [runFuel, formed.accepts, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case convert.succ inferred converted ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, converted]
  case lambda.succ chosen bodyAt ih fuel =>
    simp only [runFuel, chosen, Option.bind_some]
    rw [(ExpectedType.checkLambdaAt_exact _ _ _ _).mpr
      ⟨_, ih (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.lambda_nodes _) enough)), rfl⟩]
    rfl
  case apply.succ fnAt selected argAt ihFn ihArg fuel =>
    simp only [runFuel, ihFn (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      selected, ihArg (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case pair.succ chosen left right ihLeft ihRight fuel =>
    simp only [runFuel, chosen, Option.bind_some]
    rw [(ExpectedType.checkPairAt_exact _ _ _ _ _).mpr
      ⟨_, ihLeft (fuel := fuel) (by simp only [Source.nodes] at enough; omega), _,
        ihRight (fuel := fuel) (by simp only [Source.nodes] at enough; omega), rfl⟩]
    rfl
  case first.succ bodyAt selected ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, selected]
  case second.succ bodyAt selected ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, selected]
  case path.succ chosen bodyAt offered fits ih fuel =>
    simp only [runFuel, chosen, Option.bind_some]
    rw [(ExpectedType.StandardPathHead.checkOptional_formed_exact _ _ _ _ _).mpr
      ⟨_, _, ih (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.path_nodes _) enough)), offered, fits, rfl⟩]
    rfl
  case pathApply.succ bodyAt selected ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, selected]
  case glue.succ chosen baseAt partAt offered fits ihBase ihPart fuel =>
    simp only [runFuel, chosen, Option.bind_some]
    rw [(ExpectedType.GlueHead.checkOptional_formed_exact _ _ _ _ _).mpr
      ⟨_, _, _, ihBase (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
        ihPart (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.part_nodes _ _) enough)), offered, fits, rfl⟩]
    rfl
  case unglue.succ bodyAt selected ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, selected]
  case compose.succ familyAt capAt wallsAt boundary ihCap ihWalls fuel =>
    have capRead := ihCap (fuel := fuel) (by simp only [Source.nodes] at enough; omega)
    have wallsRead := allTable_complete _ _ (fun i =>
      ihWalls i (fuel := fuel) (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.compose_wall_nodes _ _ _ _ i) enough)))
    simp only [runFuel, familyAt.accepts, capRead, wallsRead, Option.bind_eq_bind, Option.bind_some]
    exact (CutBoundary.compose_exact _ _ _ _ _).mpr ⟨boundary, rfl⟩
  case system.succ typeAt rowsAt evidence ihRows fuel =>
    have rowsRead := allTable_complete _ _ (fun i =>
      ihRows i (fuel := fuel) (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.system_row_nodes _ _ _ i) enough)))
    simp only [runFuel, typeAt.accepts, rowsRead, Option.bind_eq_bind, Option.bind_some]
    exact (checkSystem_exact _ _ _ _).mpr ⟨evidence, rfl⟩
  case zero.succ => rfl
  case succ.succ bodyAt isNat ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      isNat, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case recursor.succ formed baseAt stepAt argAt isNat ihBase ihStep ihArg fuel =>
    have stepBound := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.step_nodes _ _ _ _) enough)
    simp only [runFuel, formed.accepts, ihBase (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      ihStep stepBound, ihArg (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      isNat, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- Soundness and completeness hold for both source modes at the exact
    inferred reading or specified check result. -/
theorem run_iff (host : Host) (recognizer : Recognizer)
    (term : Source mode n scope.dimensionCount) (goal : Goal c mode) (result : Output scope goal) :
    run host recognizer scope decls term goal = some result ↔ Derives host recognizer (_decls := decls) term goal result :=
  ⟨soundFuel host recognizer term.nodes term goal, fun accepted => completeFuel host recognizer accepted (Nat.le_refl _)⟩


/-- Embed the preceding raw Nat fragment. Its recursively checked branches
    are now the checking-mode premises of the mixed source. -/
def Source.ofNat : {n d : Nat} → WrittenNat.Source n d → Source .synth n d
  | _, _, .surface term => .ordinary term
  | _, _, .ascribe type term => .ascribe type (.ordinary term)
  | _, _, .zero => .zero
  | _, _, .succ arg => .succ (ofNat arg)
  | _, _, .recursor motive base step input =>
    .recursor motive (.convert (ofNat base)) (.convert (ofNat step)) (ofNat input)
termination_by structural _ _ term => term

theorem derives_ofNat (host : Host) (recognizer : Recognizer) {term : WrittenNat.Source n scope.dimensionCount}
    {result : SurfaceReading scope} (accepted : WrittenNat.Derives host recognizer (_decls := decls) term result) :
    Derives host recognizer (_decls := decls) (Source.ofNat term) .synth result := by
  induction accepted with
  | surface ordinaryAt => exact .ordinary ordinaryAt
  | ascribe accepted =>
    cases accepted with
    | ascribe formed checked => exact .ascribe formed (.ordinary checked)
  | zero => exact .zero
  | succ _ isNat ih => exact .succ ih isNat
  | recursor formed _ baseSelected _ stepSelected _ isNat ihBase ihStep ihArg =>
    exact .recursor formed (.convert ihBase baseSelected) (.convert ihStep stepSelected) ihArg isNat

theorem run_ofNat (host : Host) (recognizer : Recognizer) (term : WrittenNat.Source n scope.dimensionCount)
    {result : SurfaceReading scope} (accepted : WrittenNat.check host recognizer scope decls term = some result) :
    run host recognizer scope decls (Source.ofNat term) .synth = some result :=
  (run_iff host recognizer _ _ _).mpr (derives_ofNat host recognizer ((WrittenNat.check_iff host recognizer term result).mp accepted))

/-- Keep the entire original typed cut language alongside mixed raw
    synthesis. The same written mixed cuts apply to either source. -/
inductive Written : {c : Presheaf.{0}} → {n : Nat} → (scope : Telescope c n) → VariableDeclarations scope → Type 1
  | original {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (term : CutSource scope decls) : Written scope decls
  | mixed {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (term : Source .synth n scope.dimensionCount) : Written scope decls
  | cut (ctx : Lexical.SubstitutionContext) (body : Written ctx.source ctx.sourceDecls) :
      Written ctx.target ctx.targetDecls

namespace Written

def synthesize (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
      Written scope decls → Option (SurfaceReading scope)
  | _, _, _, _, .original term => CutSource.eliminate host term
  | _, _, scope, decls, .mixed term => run host recognizer scope decls term .synth
  | _, _, _, _, .cut ctx body => (synthesize host recognizer body).map (·.pull ctx.target ctx.geometry.map)
termination_by structural _ _ _ _ written => written

inductive Checks (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {_decls : VariableDeclarations scope} →
      Written scope _decls → SurfaceReading scope → Prop
  | original {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : CutSource scope decls} {reading : SurfaceReading scope}
      (accepted : CutSource.Derives host term reading) : Checks host recognizer (.original term) reading
  | mixed {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : Source .synth n scope.dimensionCount} {reading : SurfaceReading scope}
      (accepted : Derives host recognizer (_decls := decls) term .synth reading) :
      Checks host recognizer (.mixed term : Written scope decls) reading
  | cut {ctx : Lexical.SubstitutionContext} {body : Written ctx.source ctx.sourceDecls}
      {reading : SurfaceReading ctx.source} (accepted : Checks host recognizer body reading) :
      Checks host recognizer (.cut ctx body) (reading.pull ctx.target ctx.geometry.map)

theorem sound (host : Host) (recognizer : Recognizer) (term : Written scope decls)
    {reading : SurfaceReading scope} :
    synthesize host recognizer term = some reading → Checks host recognizer term reading := by
  induction term with
  | original term => exact fun seen => .original ((CutSource.eliminate_iff host term reading).mp seen)
  | mixed term => exact fun seen => .mixed ((run_iff host recognizer term .synth reading).mp seen)
  | cut ctx body ih =>
    intro selected
    obtain ⟨entry, reads, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact .cut (ih reads)

theorem complete (host : Host) (recognizer : Recognizer)
    {term : Written scope decls} {reading : SurfaceReading scope}
    (accepted : Checks host recognizer term reading) :
    synthesize host recognizer term = some reading := by
  induction accepted with
  | original accepted => exact accepted.accepts
  | mixed accepted => exact (run_iff host recognizer _ .synth _).mpr accepted
  | @cut ctx body reading accepted ih =>
    exact congrArg (Option.map (·.pull ctx.target ctx.geometry.map)) ih

theorem synthesize_iff (host : Host) (recognizer : Recognizer) (term : Written scope decls)
    (reading : SurfaceReading scope) :
    synthesize host recognizer term = some reading ↔ Checks host recognizer term reading :=
  ⟨sound host recognizer term, complete host recognizer⟩

/-- The literal mixed cut reads the complete native substituted type
    and member of any accepted mixed program. -/
theorem cut_native (host : Host) (recognizer : Recognizer) (ctx : Lexical.SubstitutionContext)
    {body : Written ctx.source ctx.sourceDecls} {reading : SurfaceReading ctx.source}
    (accepted : Checks host recognizer body reading) :
    (synthesize host recognizer (.cut ctx body)).map SurfaceReading.inferredMember =
      some ((NativeCutProof.ofReading reading).underSubstitution ctx.target ctx.geometry.code).inferredMember :=
  (congrArg (Option.map SurfaceReading.inferredMember) (complete host recognizer (.cut (ctx := ctx) accepted))).trans
    (congrArg some (WrittenNat.Written.native_cut_reads ctx reading))

end Written

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.MixedNat
