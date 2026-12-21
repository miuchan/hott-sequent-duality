import CubicalSignatureNativeRawLocalizedCodeJPositive
import CubicalSignatureNativePrefixSharedResolutions
import CubicalSignatureNativePrefixShapePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeBatchedCodeJResolution

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixSharedResolutions (Resolution combine projection_argument)
open SignatureNativePrefixFillerArities (sharedFirst sharedNext)
open SignatureNativePrefixArityLimits (pathShape right)
open SignatureNativePrefixShapePullbacks (compatibility_pullback)
open SignatureNativeArityMotionPullbacks (literalPullback)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixBasedCodeMotiveSite (actual_chart)
open SignatureNativePrefixResolvedCodeJ (motiveTotal full resolvedArgument readMotive selected_whole)
open SignatureNativePrefixRawCodeElimination (jMember)
open SignatureNativeRawLocalizedCodeJPositive (Backend occurrenceSupported resultTotal resultProjection resultBase decodedRead ownCode)
open SignatureNativeResolutionLocalization (Roof includeMaps localized Uniform)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized evaluate_section)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u

noncomputable section
set_option maxHeartbeats 1600000

variable {B : Context.{u}} {P : Prefix B}

section Combine

variable {S : Shape P.paths} (X : P.models.Obj)

/-- The selected section of a finite common resolution is assembled
at one actual model using all its original chosen fillers. -/
structure Section (inputs : List (Resolution S))
    (individual : ∀ i : Fin inputs.length, Map (S.space X) ((inputs.get i).arity.space X)) where
  value : Map (S.space X) ((combine inputs).arity.space X)
  over : value.thenMap ((combine inputs).toArgument.map X) = Map.identityMap _
  reads : ∀ i, value.thenMap ((SignatureNativePrefixSharedResolutions.projection inputs i).map X) = individual i

def assemble : ∀ (inputs : List (Resolution S))
    (individual : ∀ i : Fin inputs.length, Map (S.space X) ((inputs.get i).arity.space X)),
    (∀ i, (individual i).thenMap (((inputs.get i).toArgument).map X) = Map.identityMap (S.space X)) →
    Section X inputs individual
  | [], _, _ => ⟨Map.identityMap _, rfl, fun position => position.elim0⟩
  | first :: rest, individual, over => by
    let previous := assemble rest (fun i => individual i.succ) (fun i => over i.succ)
    let index : Fin (first :: rest).length := ⟨0, Nat.zero_lt_succ _⟩
    let head := individual index
    let lhs := first.toArgument.map X
    let rhs := (combine rest).toArgument.map X
    have fits : head.thenMap lhs = previous.value.thenMap rhs := (over index).trans previous.over.symm
    let read := (literalPullback lhs rhs).lift head previous.value fits
    have readHead : read.thenMap ((sharedFirst first.toArgument (combine rest).toArgument).map X) = head :=
      (literalPullback lhs rhs).lift_left _ _ _
    have readTail : read.thenMap ((sharedNext first.toArgument (combine rest).toArgument).map X) = previous.value :=
      (literalPullback lhs rhs).lift_right _ _ _
    refine ⟨read, (congrArg (fun map => map.thenMap lhs) readHead).trans (over index), ?_⟩
    intro position
    exact Fin.cases (motive := fun i =>
      read.thenMap ((SignatureNativePrefixSharedResolutions.projection (first :: rest) i).map X) = individual i)
      readHead (fun i => (congrArg (fun map => map.thenMap ((SignatureNativePrefixSharedResolutions.projection rest i).map X))
        readTail).trans (previous.reads i)) position

def combineSupported (base : P.Supported S) : ∀ (inputs : List (Resolution S)),
    (∀ i : Fin inputs.length, P.Supported (inputs.get i).arity) → P.Supported (combine inputs).arity
  | [], _ => base
  | first :: rest, supported =>
    let tail : P.Supported (combine rest).arity := combineSupported base rest (fun i => supported i.succ)
    fun a b fib => compatibility_pullback (P.pullback a b fib).1.cone first.toArgument (combine rest).toArgument
      (supported ⟨0, Nat.zero_lt_succ _⟩ a b fib) (tail a b fib) (base a b fib)

end Combine

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- One occurrence in the original argument list, retaining its own
checked source and exact semantic preparation. -/
structure Call (host : Host.{u}) (site : Site P.paths scope) where
  start : RawTerm
  motive : RawTerm
  method : RawTerm
  reached : RawTerm
  proof : RawTerm
  found : Elimination host scope start motive method reached proof
  backend : Backend (site := site) found
  matching : EndpointSupport P backend.motiveRead.endpoint

namespace Call

variable (call : Call host site)

abbrev source := RawTerm.codeJ call.start call.motive call.method call.reached call.proof
abbrev roof := SignatureNativeRawLocalizedCodeJPositive.roof call.found call.backend
abbrev resolution := call.roof.resolution
abbrev select (X : P.models.Obj) := SignatureNativeRawLocalizedCodeJPositive.selection call.found call.backend X
abbrev total := resultTotal call.found call.backend

def supported : P.Supported call.resolution.arity := occurrenceSupported call.found call.backend call.matching

/-- The resolved occurrence carries the complete filler, including the
original motive and selected code proof. -/
def completeLine : Morphism call.resolution.arity
    (pathShape (motiveTotal call.found call.backend.center call.backend.motiveRead call.backend.motion)) :=
  (right (resultBase call.found call.backend)
    (resolvedArgument call.found call.backend.center call.backend.motiveRead call.backend.motion call.backend.methodRead)).thenMap
      (full call.found call.backend.center call.backend.motiveRead call.backend.motion call.backend.methodRead)

theorem selected_line (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (readMotive call.found call.backend.center call.backend.motiveRead X).value.apply
      ((call.completeLine.map X).apply ((call.select X).apply point)) =
    call.found.fixed.premises.data.decoded.motive.filler
      (call.found.fixed.result.arguments.identity.apply ((site.chart X).apply point)) := by
  let evaluated := ((resultBase call.found call.backend).map X).apply point
  have selected := selected_whole call.found call.backend.center call.backend.motiveRead call.backend.motion X call.backend.methodRead evaluated
  have argument := (congrArg (fun map => map.apply point) (actual_chart call.found call.backend.center call.backend.path X)).trans
    (congrArg (fun args => args.identity.apply ((site.chart X).apply point)) call.found.selected_arguments.symm)
  exact selected.trans (congrArg call.found.fixed.premises.data.decoded.motive.filler argument)

end Call

variable (calls : List (Call host site))

abbrev inputs := calls.map Call.resolution

abbrev joint : Resolution site.input := combine (inputs calls)

theorem denominator_uniform : Uniform (joint calls).toArgument :=
  fun X => ⟨(joint calls).uniform X⟩

private def position (i : Fin calls.length) : Fin (inputs calls).length := i.cast (List.length_map ..).symm

private theorem at_position (i : Fin calls.length) : (inputs calls).get (position calls i) = (calls.get i).resolution := by
  simp only [inputs, position, List.get_eq_getElem, List.getElem_map, Fin.val_cast]

private def retype {V : Shape P.paths} {first next : Resolution site.input} (same : first = next)
    (move : Morphism V first.arity) : Morphism V next.arity := same ▸ move

private theorem retype_over {V : Shape P.paths} {first next : Resolution site.input} (same : first = next)
    (move : Morphism V first.arity) : (retype same move).thenMap next.toArgument = move.thenMap first.toArgument := by
  cases same
  rfl

/-- At each original position, the joint arity projects to the exact
resolution of that occurrence. The projection is a strict native map. -/
def projection (i : Fin calls.length) : Morphism (joint calls).arity (calls.get i).resolution.arity :=
  retype (at_position calls i) (SignatureNativePrefixSharedResolutions.projection (inputs calls) (position calls i))

theorem projection_over (i : Fin calls.length) :
    (projection calls i).thenMap (calls.get i).resolution.toArgument = (joint calls).toArgument :=
  (retype_over (at_position calls i) _).trans (projection_argument (inputs calls) (position calls i))

private def callPosition (i : Fin (inputs calls).length) : Fin calls.length := i.cast (List.length_map ..)

private theorem at_input (i : Fin (inputs calls).length) : (inputs calls).get i = (calls.get (callPosition calls i)).resolution := by
  simp only [inputs, callPosition, List.get_eq_getElem, List.getElem_map, Fin.val_cast]

def supported : P.Supported (joint calls).arity :=
  combineSupported (P.generated_supported site.generated) (inputs calls) fun i =>
    (congrArg Resolution.arity (at_input calls i)).symm ▸ (calls.get (callPosition calls i)).supported

private def transportedSection {first next : Resolution site.input} (same : first = next) (X : P.models.Obj)
    (source : Map (site.input.space X) (next.arity.space X)) : Map (site.input.space X) (first.arity.space X) :=
  same.symm ▸ source

private theorem transportedSection_over {first next : Resolution site.input} (same : first = next) (X : P.models.Obj)
    (source : Map (site.input.space X) (next.arity.space X)) :
    (transportedSection same X source).thenMap (first.toArgument.map X) = source.thenMap (next.toArgument.map X) := by
  cases same
  rfl

private def chosen (X : P.models.Obj) (i : Fin (inputs calls).length) :=
  transportedSection (at_input calls i) X ((calls.get (callPosition calls i)).select X)

private theorem chosen_over (X : P.models.Obj) (i : Fin (inputs calls).length) :
    (chosen calls X i).thenMap (((inputs calls).get i).toArgument.map X) = Map.identityMap _ :=
  (transportedSection_over (at_input calls i) X _).trans
    (SignatureNativeRawLocalizedCodeJPositive.selection_base _ _ X)

private def selected (X : P.models.Obj) := assemble X (inputs calls) (chosen calls X) (chosen_over calls X)

abbrev select (X : P.models.Obj) := (selected calls X).value

theorem select_over (X : P.models.Obj) : (select calls X).thenMap ((joint calls).toArgument.map X) = Map.identityMap _ :=
  (selected calls X).over

private theorem retype_select {V : Shape P.paths} {first next : Resolution site.input} (same : first = next)
    (move : Morphism V first.arity) (X : P.models.Obj) (atModel : Map (site.input.space X) (V.space X))
    (source : Map (site.input.space X) (next.arity.space X))
    (reads : atModel.thenMap (move.map X) = transportedSection same X source) :
    atModel.thenMap ((retype same move).map X) = source := by
  cases same
  exact reads

theorem select_projection (i : Fin calls.length) (X : P.models.Obj) :
    (select calls X).thenMap ((projection calls i).map X) = (calls.get i).select X :=
  retype_select (at_position calls i) _ X _ _ ((selected calls X).reads (position calls i))

def read (i : Fin calls.length) : Morphism (joint calls).arity (calls.get i).total :=
  (projection calls i).thenMap (calls.get i).roof.read

theorem read_argument (i : Fin calls.length) :
    (read calls i).thenMap (resultProjection (calls.get i).found (calls.get i).backend) = (joint calls).toArgument :=
  (congrArg (projection calls i).thenMap (SignatureNativePrefixResolvedCodeJOperand.operand_over _ _ _ _ _ _)).trans
    (projection_over calls i)

def componentRoof (i : Fin calls.length) : Roof site.input (calls.get i).total :=
  ⟨joint calls, read calls i⟩

theorem localized_component (i : Fin calls.length) : (componentRoof calls i).localizedMap = (calls.get i).roof.localizedMap :=
  Roof.refine_reads (includeMaps P.paths) (Localization.inverts (D := SignatureNativeResolutionLocalization.shapes P.paths) Uniform)
    (componentRoof calls i) (calls.get i).roof (projection calls i) (projection_over calls i) rfl

theorem selected_evaluates (i : Fin calls.length) (X : P.models.Obj) :
    (evaluateLocalized X).map (componentRoof calls i).localizedMap = Carrier.graph ((select calls X).thenMap ((read calls i).map X)) :=
  evaluate_section (componentRoof calls i) X (select calls X) (select_over calls X)

/-- The lexical coordinates of the complete member are available on
the common resolved arity before taking any selected representatives. -/
def readDecoded (i : Fin calls.length) (X : P.models.Obj) :=
  ((projection calls i).map X).thenMap (decodedRead (calls.get i).found (calls.get i).backend X)

theorem readDecoded_over (i : Fin calls.length) (X : P.models.Obj) :
    (readDecoded calls i X).thenMap (Russell.decodeFibrant (ownCode (calls.get i).found).name).family.projection =
      ((joint calls).toArgument.map X).thenMap (site.chart X) :=
  (congrArg ((projection calls i).map X).thenMap (SignatureNativePrefixResolvedCodeJOperand.read_base _ _ _ _ _ _ X)).trans
    (congrArg (fun map => (map.map X).thenMap (site.chart X)) (projection_over calls i))

theorem selected_reads (i : Fin calls.length) (X : P.models.Obj) :
    (select calls X).thenMap (readDecoded calls i X) =
      (site.chart X).thenMap (jMember (calls.get i).found).term.name :=
  (congrArg (fun map => map.thenMap (decodedRead (calls.get i).found (calls.get i).backend X)) (select_projection calls i X)).trans
    (SignatureNativeRawLocalizedCodeJPositive.selected_reads _ _ X)

def completeLine (i : Fin calls.length) := (projection calls i).thenMap (calls.get i).completeLine

theorem selected_line (i : Fin calls.length) (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (readMotive (calls.get i).found (calls.get i).backend.center (calls.get i).backend.motiveRead X).value.apply
      (((completeLine calls i).map X).apply ((select calls X).apply point)) =
    (calls.get i).found.fixed.premises.data.decoded.motive.filler
      ((calls.get i).found.fixed.result.arguments.identity.apply ((site.chart X).apply point)) :=
  (congrArg (fun map : Map (site.input.space X) ((calls.get i).resolution.arity.space X) =>
    (readMotive (calls.get i).found (calls.get i).backend.center (calls.get i).backend.motiveRead X).value.apply
      (((calls.get i).completeLine.map X).apply (map.apply point))) (select_projection calls i X)).trans
      ((calls.get i).selected_line X point)

end
end NatCubical.Glue.Sections.SignatureNativeBatchedCodeJResolution
