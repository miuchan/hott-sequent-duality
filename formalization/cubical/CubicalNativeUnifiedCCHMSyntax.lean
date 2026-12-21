import CubicalNativeMixedRussellFormations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open BoundSides (Dimension)
open DependentPaths (Ambient Endpoints BoundaryMatches endpointSite pathType formPath)
open Lexical (TypeReading IntroductionSite choosePi chooseSigma choosePath chooseGlue)
open ExpectedType (lambdaResult pairResult introducePath introduceGlue)
open WrittenNat (Recognizer checkNat zeroReading succReading recReading)
open Scoped (Read)
open MixedNat (rowScope rowForm SystemEvidence systemReading checkSystem checkSystem_exact)

set_option maxHeartbeats 3200000
noncomputable section

inductive Judgement where
  | synth
  | check
  | russell (kind : Kind)

/-- One source tree shares term, formation and code nodes. The sorts
    enforce the original input and output mode of each native rule. -/
inductive Source : Judgement → Nat → Nat → Type where
  | oldSynth (term : LexicalTerm n d) : Source .synth n d
  | oldCheck (term : LexicalTerm n d) : Source .check n d
  | ascribe (type : Source (.russell .formation) n d) (body : Source .check n d) : Source .synth n d
  | ascribeCode (code : Source (.russell .code) n d) (body : Source .check n d) : Source .synth n d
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
  | compose (family : Source (.russell .formation) n (d + 1)) (cap : Source .synth n d)
      (guards : Fin width → Dimension d) (walls : Fin width → Source .synth n (d + 1)) : Source .synth n d
  | system (type : Source (.russell .formation) n d) (guards : Fin width → Dimension d)
      (rows : Fin width → Source .check n d) : Source .synth n d
  | zero : Source .synth n d
  | succ (arg : Source .synth n d) : Source .synth n d
  | recursor (motive : Source (.russell .formation) (n + 1) d) (base : Source .check n d)
      (step : Source .check (n + 2) d) (input : Source .synth n d) : Source .synth n d

  | oldFormation (written : Expr kind n d) : Source (.russell kind) n d
  | pi (domain : Source (.russell kind) n d) (codomain : Source (.russell kind) (n + 1) d) :
      Source (.russell kind) n d
  | sigma (domain : Source (.russell kind) n d) (codomain : Source (.russell kind) (n + 1) d) :
      Source (.russell kind) n d
  | pathType (family : Source (.russell kind) n (d + 1)) (lower upper : Source .check n d) :
      Source (.russell kind) n d
  | observe (carrier : Source .synth n d) (meaning : Nat) : Source (.russell .code) n d
  | quote (type : Source (.russell .formation) n d) : Source (.russell .code) n d
  | decode (code : Source (.russell .code) n d) : Source (.russell .formation) n d
  | glueType (guard : Dimension d) (base part : Source (.russell .formation) n d)
      (forward : Source .check n d) (extension : Nat) : Source (.russell .formation) n d

def Source.nodes : Source mode n d → Nat
  | .oldSynth _ | .oldCheck _ | .oldFormation _ | .zero => 1
  | .convert body | .lambda body | .first body | .second body | .path body |
    .pathApply body _ | .unglue body | .succ body | .observe body _ | .quote body | .decode body => body.nodes + 1
  | .apply fn arg | .pair fn arg | .glue fn arg | .ascribe fn arg |
    .ascribeCode fn arg | .pi fn arg | .sigma fn arg => fn.nodes + arg.nodes + 1
  | .compose family cap _ walls => family.nodes + cap.nodes + (List.ofFn fun i => (walls i).nodes).sum + 1
  | .system type _ rows => type.nodes + (List.ofFn fun i => (rows i).nodes).sum + 1
  | .recursor motive base step input => motive.nodes + base.nodes + step.nodes + input.nodes + 1
  | .pathType family lower upper => family.nodes + lower.nodes + upper.nodes + 1
  | .glueType _ base part forward _ => base.nodes + part.nodes + forward.nodes + 1

inductive Goal (c : Presheaf.{0}) : Judgement → Type 1 where
  | synth : Goal c .synth
  | check (type : TypeReading c) : Goal c .check
  | russell (kind : Kind) : Goal c (.russell kind)

abbrev Output (scope : Telescope c n) : {mode : Judgement} → Goal c mode → Type 1
  | _, .synth => SurfaceReading scope
  | _, .check goal => SurfaceAt scope goal.expected.form
  | _, .russell kind => kind.Result c

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}

/-- All premises, including type information read from term syntax and
    terms read from type syntax, descend through the same raw tree. -/
def runFuel (host : Host) (recognizer : Recognizer) :
    Nat → {c : Presheaf.{0}} → {n : Nat} → (scope : Telescope c n) → VariableDeclarations scope →
      {mode : Judgement} → Source mode n scope.dimensionCount → (goal : Goal c mode) → Option (Output scope goal)
  | 0, _, _, _, _, _, _, _ => none
  | _ + 1, _, _, scope, decls, _, .oldSynth term, .synth =>
    Lexical.synthesizeWithDeclarations host.lexical scope decls term
  | _ + 1, _, _, scope, decls, _, .oldCheck term, .check goal =>
    Lexical.checkWithDeclarations host.lexical scope decls term goal
  | fuel + 1, _, _, scope, decls, _, .ascribe type body, .synth => do
    let goal ← runFuel host recognizer fuel scope decls type (.russell .formation)
    let result ← runFuel host recognizer fuel scope decls body (.check goal)
    return .ofDecorated result.term
  | fuel + 1, _, _, scope, decls, _, .ascribeCode code body, .synth => do
    let reading ← runFuel host recognizer fuel scope decls code (.russell .code)
    let result ← runFuel host recognizer fuel scope decls body (.check reading.formed)
    return .ofDecorated (reading.atDecodedFormation result).term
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
    let ambient ← runFuel host recognizer fuel scope.dimension decls.dimensionExtension family (.russell .formation)
    let lower ← runFuel host recognizer fuel scope decls cap .synth
    let names := fun i => WrittenFace.ofScoped scope (guards i)
    let faces := fun i => (names i).interpret.face
    let sides ← allTable (fun i =>
      runFuel host recognizer fuel (.dimension (.face scope (faces i)))
        (decls.faceExtension (faces i)).dimensionExtension (walls i) .synth)
    CutBoundary.compose host.lexical ambient lower ⟨_, names, sides⟩
  | fuel + 1, _, _, scope, decls, _, .system type guards rows, .synth => do
    let formed ← runFuel host recognizer fuel scope decls type (.russell .formation)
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
    let family ← runFuel host recognizer fuel (scope.term (natural _))
      (decls.termExtension (naturalForm _)) motive (.russell .formation)
    let form := family.expected.form
    let first ← runFuel host recognizer fuel scope decls base (.check ⟨⟨_, .pull form zero.member⟩, none⟩)
    let next ← runFuel host recognizer fuel (stepScope scope family.expected.type) (stepDecls decls form)
      step (.check ⟨⟨_, .pull form (stepIndex family.expected.type)⟩, none⟩)
    let reading ← runFuel host recognizer fuel scope decls input .synth
    let value ← checkNat recognizer reading
    return recReading form first next value
  | _ + 1, _, _, scope, decls, .russell kind, .oldFormation written, .russell .(kind) => LexicalRussell.Direct.infer host scope decls written
  | fuel + 1, _, _, scope, decls, .russell kind, .pi head tail, .russell .(kind) => do
    let first ← runFuel host recognizer fuel scope decls head (.russell kind)
    let domain := (kind.formed first).expected
    let next ← runFuel host recognizer fuel (scope.term domain.type) (decls.termExtension domain.form) tail (.russell kind)
    return kind.pi first next
  | fuel + 1, _, _, scope, decls, .russell kind, .sigma head tail, .russell .(kind) => do
    let first ← runFuel host recognizer fuel scope decls head (.russell kind)
    let domain := (kind.formed first).expected
    let next ← runFuel host recognizer fuel (scope.term domain.type) (decls.termExtension domain.form) tail (.russell kind)
    return kind.sigma first next
  | fuel + 1, c, _, scope, decls, .russell kind, .pathType family lower upper, .russell .(kind) => do
    let opened ← runFuel host recognizer fuel scope.dimension decls.dimensionExtension family (.russell kind)
    let form := (kind.formed opened).expected.form
    let low ← runFuel host recognizer fuel scope decls lower (.check ⟨⟨_, .pull form (endpointSite c false)⟩, none⟩)
    let high ← runFuel host recognizer fuel scope decls upper (.check ⟨⟨_, .pull form (endpointSite c true)⟩, none⟩)
    return kind.path opened low high
  | fuel + 1, _, _, scope, decls, _, .observe term meaning, .russell .code => do
    let reading ← runFuel host recognizer fuel scope decls term .synth
    let interpretation ← host.meaning scope reading.type meaning
    return Reading.fromCarrier reading.member interpretation
  | fuel + 1, _, _, scope, decls, _, .quote type, .russell .code =>
    (runFuel host recognizer fuel scope decls type (.russell .formation)).map Reading.fromFormation
  | fuel + 1, _, _, scope, decls, _, .decode code, .russell .formation =>
    (runFuel host recognizer fuel scope decls code (.russell .code)).map decoded
  | fuel + 1, _, _, scope, decls, _, .glueType guard base part forward label, .russell .formation => do
    let formedBase ← runFuel host recognizer fuel scope decls base (.russell .formation)
    let exterior := LexicalGlueSource.exterior scope guard
    let localScope := scope.face exterior.face
    let localDecls := decls.faceExtension exterior.face
    let formedPart ← runFuel host recognizer fuel localScope localDecls part (.russell .formation)
    let goal := LexicalGlueSource.forwardGoal exterior formedBase.expected formedPart.expected
    let checked ← runFuel host recognizer fuel localScope localDecls forward (.check goal)
    (host.extension localScope (LexicalGlueSource.forwardMap checked.member) label).map fun extension =>
      (⟨formedBase, formedPart, checked, extension⟩ : LexicalGlueSource.Reading scope guard).asType

def run (host : Host) (recognizer : Recognizer) (scope : Telescope c n) (decls : VariableDeclarations scope)
    (term : Source mode n scope.dimensionCount) (goal : Goal c mode) : Option (Output scope goal) :=
  runFuel host recognizer term.nodes scope decls term goal

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified
