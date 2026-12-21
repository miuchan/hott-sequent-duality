import CubicalSignatureNativeRawTapeCompiler
import CubicalSignatureNativeGuardedReedyRoofComparison

namespace NatCubical.Glue.Sections.SignatureNativeGuardedHeadResolution

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model TerminalFibres)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixPathSquareAction (Square)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeRoofResolutionGeometry (Geometry)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head Represented ResolvedEndpoint Tape Resolver Result compile)
open SignatureNativeCheckedTapeBoundaryReplay (Replay)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

section Geometry

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}

/-- Hypotheses of the marked-resolution comparison at a checked guarded
    head. The result contraction is tested at every possible target. -/
structure Comparison (rule : Rule entry motion) where
  geometry : Geometry P
  input : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V}
    (square : Square P f g), Compatible f g square.target (geometry.square.map square) rule.input
  resultSquare : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V}
    (square : Square P f g), Compatible f g square.target (geometry.square.map square) (total entry motion)
  output : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
    UniformFillers (over := matchingMap (interpretedArrow entry f)) Cofibrations.original
  result : ∀ target : Model rule, ContractedFibres (entry.family target.old).family.projection

/-- The comparison is independent of how initiality of the previous
    model was established. This records the same chosen field and the
    supports supplied by the checked installation. -/
structure Checked (rule : Rule entry motion) (start : P.models.Obj) where
  field : Model rule
  retains : field.old = start
  names : Naming entry motion
  terminal : TerminalFibres rule P.terminal.obj
  base : P.Supported D
  support : EndpointSupport P entry
  comparison : Comparison rule

namespace Checked

open SignatureNativeGuardedReedyRoofComparison

variable {rule : Rule entry motion} {start : P.models.Obj} (head : Checked rule start) (target : Model rule)

abbrev strictToExterior := strictComparison head.field target head.names head.base head.support
  head.comparison.geometry head.comparison.input head.comparison.resultSquare

abbrev oldComma := earlierComma head.field target head.comparison.geometry

abbrev newComma := guardedComma head.field target head.names head.terminal head.base head.support
  head.comparison.geometry head.comparison.input head.comparison.resultSquare

abbrev completionFibres := completedProjection head.field target head.names head.base head.support
  head.comparison.output (head.comparison.result target)

end Checked
end Geometry

section Compiler

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {code : RawTerm}

/-- The represented guard uses the compiler's actual result, support,
    and chosen field at the reached earlier model. -/
def represented (found : Represented host site code) {start : P.models.Obj}
    (field : Model found.boundary.rule) (retains : field.old = start)
    (comparison : Comparison found.boundary.rule) : Checked found.boundary.rule start :=
  ⟨field, retains, found.declaration.naming, found.declaration.fibres,
    P.generated_supported site.generated, found.declaration.support, comparison⟩

theorem represented_retains (found : Represented host site code) {start : P.models.Obj}
    (field : Model found.boundary.rule) (retains : field.old = start)
    (comparison : Comparison found.boundary.rule) :
    (Head.represented found).installation.restriction.functor.obj
      (represented found field retains comparison).field = start :=
  retains

/-- Resolving an endpoint before binding it still restricts to the exact
    reached model along the original compiler installation. -/
def resolved (found : ResolvedEndpoint host site code) {start : P.models.Obj}
    (field : Model found.rule) (retains : field.old = start)
    (comparison : Comparison found.rule) : Checked found.rule start :=
  ⟨field, retains, found.names, found.fibres, found.supported, found.matching, comparison⟩

theorem resolved_retains (found : ResolvedEndpoint host site code) {start : P.models.Obj}
    (field : Model found.rule) (retains : field.old = start) (comparison : Comparison found.rule) :
    (Head.resolvedEndpoint found).installation.restriction.functor.obj
      (resolved found field retains comparison).field = start :=
  retains

end Compiler

/-- Choose models along the original checked tape, retaining each earlier
    model via its actual lexical restriction. Realized initiality can be
    propagated along the same choices. -/
inductive Choices (host : Host.{u}) :
    {P Q : Prefix B} → {first last : Scope.{u}} →
      {site : Site P.paths first} → {finish : Site Q.paths last} →
      {written : RawSignature} → Tape host site written finish → P.models.Obj → Type (u+3) where
  | nil {P : Prefix B} {first : Scope.{u}} (site : Site P.paths first) (start : P.models.Obj) :
      Choices host (.nil site) start
  | cons {P Q : Prefix B} {first last : Scope.{u}} {site : Site P.paths first} {finish : Site Q.paths last}
      {source : RawType} {later : RawSignature} {head : Head host site source}
      {tail : Tape host head.bound later finish} {start : P.models.Obj}
      (field : head.next.models.Obj) (retains : head.installation.restriction.functor.obj field = start)
      (rest : Choices host tail field) : Choices host (.cons head tail) start

namespace Choices

variable {host : Host.{u}} {Q R : Prefix B} {first last before : Scope.{u}}
  {site : Site P.paths first} {finish : Site Q.paths last} {origin : Site R.paths before}
  {written : RawSignature} {tape : Tape host site written finish} {start : P.models.Obj}

def consRepresented {code : RawTerm} (head : Represented host site code)
    (field : Model head.boundary.rule) (retains : field.old = start) (comparison : Comparison head.boundary.rule)
    {tail : Tape host (Head.represented head).bound written finish}
    (rest : Choices host tail (represented head field retains comparison).field) :
    Choices host (.cons (.represented head) tail) start :=
  .cons _ (represented_retains head field retains comparison) rest

def consResolved {code : RawTerm} (head : ResolvedEndpoint host site code)
    (field : Model head.rule) (retains : field.old = start) (comparison : Comparison head.rule)
    {tail : Tape host (Head.resolvedEndpoint head).bound written finish}
    (rest : Choices host tail (resolved head field retains comparison).field) :
    Choices host (.cons (.resolvedEndpoint head) tail) start :=
  .cons _ (resolved_retains head field retains comparison) rest

def finalModel (choices : Choices host tape start) : Q.models.Obj := by
  induction choices with
  | nil _ here => exact here
  | cons _ _ _ final => exact final

theorem replay_retains (choices : Choices host tape start) (earlier : Replay origin site) :
    (tape.replayFrom earlier).restriction.functor.obj choices.finalModel = earlier.restriction.functor.obj start := by
  induction choices with
  | nil _ _ => rfl
  | @cons _ _ _ _ _ _ _ _ head _ start field retains _ after =>
    exact (after (earlier.extend head.installation)).trans (congrArg earlier.restriction.functor.obj retains)

theorem retains (choices : Choices host tape start) :
    tape.replay.restriction.functor.obj choices.finalModel = start :=
  choices.replay_retains (Replay.identity site)

theorem compile_retains (resolver : Resolver B host) (state : resolver.State site)
    (selected : tape.Fits resolver state) (choices : Choices host tape start) :
    ∃ result : Result resolver site written,
      compile resolver site state written = some result ∧ result.finalScope = last ∧
      checkSignature host first written = some result.finalScope ∧
      ∃ model : result.finalPrefix.models.Obj, result.tape.replay.restriction.functor.obj model = start :=
  ⟨⟨Q, last, finish, tape, tape.finalState resolver state⟩, tape.compile_replays resolver state selected, rfl,
    tape.checks, choices.finalModel, choices.retains⟩

end Choices
end
end NatCubical.Glue.Sections.SignatureNativeGuardedHeadResolution
