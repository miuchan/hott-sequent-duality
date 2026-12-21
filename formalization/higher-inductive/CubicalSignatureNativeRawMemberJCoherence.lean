import CubicalSignatureNativePrefixFillerComparisons
import CubicalSignatureNativePrefixNativeResolvedCall

namespace NatCubical.Glue.Sections.SignatureNativeRawMemberJCoherence

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixExpressions (Morphism indices totals projection)
open SignatureNativePrefixBasedMotiveSite (arity opened refl)
open SignatureNativePrefixResolvedMemberJCall (center accepted RepresentedProof name)
open SignatureNativePrefixNativeResolvedCall (chosen display meaning motion laws resolved value nativeValue nativeValue_index chosen_at)
open SignatureNativePrefixResolvedMemberJ (over selectedAt)
open SignatureNativePrefixFillerArities (argument argumentUniform upper_over)
open SignatureNativePrefixFillerComparisons (Choices)
open SignatureNativeRelativeSectionCubes (evaluate evaluate_end)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureNativePrefixTermExpressions (Member)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source term motive method endpoint proof : RawTerm} (read : CodeRead host site source) (start : Endpoint read term)
  (call : JRead host scope (center read start).start motive method endpoint proof)
  (index : Morphism (arity read start) (indices P.paths))
  (names : ∀ X, ((opened read start).chart X).thenMap (chosen read start call).code.name =
    (index.map X).thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X)))
  (sourceMethod : Member host site method) (typed : sourceMethod.index = (refl read start).thenMap index)

abbrev carrierArgument : Morphism (resolved read start call index names sourceMethod typed) (arity read start) := argument _ _ _ _

/-- The actual forced method gives the original relative result request.
    The sections are exactly the old selected native `J` computations. -/
def sections : Choices (carrierArgument read start call index names sourceMethod typed) where
  value X := selectedAt read start (chosen read start call) (meaning read start call index names) (motion read start call index names) X
    (laws read start call index names sourceMethod typed)
  reads X := SignatureNativePrefixFillerMotiveBaseChange.selected_argument _ _ _ _ X _
  uniform X := argumentUniform _ _ _ _ X ((meaning read start call index names).endpoint.family X).kan

theorem result_over : (nativeValue read start call index names sourceMethod typed).thenMap (projection P.paths) =
    (carrierArgument read start call index names sourceMethod typed).thenMap index := by
  have old := nativeValue_index read start call index names sourceMethod typed
  have atSite : (value read start call index names sourceMethod typed).thenMap (over read start (meaning read start call index names)
      (motion read start call index names)) = carrierArgument read start call index names sourceMethod typed := by
    refine (upper_over _ _ _ _).trans ?_
    apply Morphism.ext
    funext X
    apply Map.equal_of_apply_eq
    intro d request
    let atArgument := ((carrierArgument read start call index names sourceMethod typed).map X).apply request
    exact congrArg (fun move : Morphism (arity read start) (arity read start) => (move.map X).apply atArgument)
      (SignatureNativePrefixBasedContext.contraction_true (projection P.paths) read.index start.value
        (SignatureNativePrefixBasedMotiveSite.start_index read start))
  exact old.trans (congrArg (fun move => move.thenMap index) atSite)

variable (represented : RepresentedProof read start call)

abbrev result (X : P.models.Obj) := (chosen_at read start call index names sourceMethod typed represented X).thenMap
  ((nativeValue read start call index names sourceMethod typed).map X)

variable {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev basedArgument := name read start call represented

/-- The selected native values of the actual kernel call have an
    arrow comparison over the actual selected result index. The proof
    is pulled along the represented original proof argument. -/
def arrow : RelativeMapHomotopy (((basedArgument read start call represented).map X).thenMap
    (((arity read start).change f).thenMap (index.map Y))) ((projection P.paths).map Y) :=
  (evaluate ((arity read start).change f) ((sections read start call index names sourceMethod typed).arrow f)
    ((nativeValue read start call index names sourceMethod typed).map Y) (index.map Y)
    (congrArg (fun move => move.map Y) (result_over read start call index names sourceMethod typed))).precompose
      ((basedArgument read start call represented).map X)

theorem arrow_end (side : Bool) : ((arrow read start call index names sourceMethod typed represented f).atEnd side).value =
    if side then (site.input.change f).thenMap (result read start call index names sourceMethod typed represented Y)
    else (result read start call index names sourceMethod typed represented X).thenMap ((totals P.paths).change f) := by
  let compare := (sections read start call index names sourceMethod typed).arrow f
  let run := nativeValue read start call index names sourceMethod typed
  let called := basedArgument read start call represented
  have endpoints := evaluate_end ((arity read start).change f) compare (run.map Y) (index.map Y)
    (congrArg (fun move => move.map Y) (result_over read start call index names sourceMethod typed)) side
  refine (congrArg (called.map X).thenMap endpoints).trans ?_
  cases side with
  | false =>
    exact (congrArg (fun map : Map ((arity read start).space X) ((resolved read start call index names sourceMethod typed).space Y) =>
      (called.map X).thenMap (map.thenMap (run.map Y)))
      ((sections read start call index names sourceMethod typed).arrow_end f false)).trans
        (congrArg (chosen_at read start call index names sourceMethod typed represented X).thenMap (run.natural f).symm)
  | true =>
    exact (congrArg (fun map => (called.map X).thenMap (map.thenMap (run.map Y)))
      ((sections read start call index names sourceMethod typed).arrow_end f true)).trans
        (congrArg (fun map => map.thenMap
          (((sections read start call index names sourceMethod typed).value Y).thenMap (run.map Y))) (called.natural f))

/-- The representation of the selected argument is strict on the
    whole native model path. Consequently the comparison also applies
    to the two original entire result trajectories. -/
def motionAlong : RelativeMapHomotopy (((basedArgument read start call represented).map (P.paths f).apex).thenMap
    (((arity read start).motion f).thenMap (applyPaths (index.map Y)))) (applyPaths ((projection P.paths).map Y)) :=
  (evaluate (overV := applyPaths ((projection P.paths).map Y)) ((arity read start).motion f)
    ((sections read start call index names sourceMethod typed).motion f)
    (applyPaths ((nativeValue read start call index names sourceMethod typed).map Y)) (applyPaths (index.map Y))
    (congrArg (fun move : Morphism (resolved read start call index names sourceMethod typed) (indices P.paths) =>
      applyPaths (move.map Y)) (result_over read start call index names sourceMethod typed))).precompose
      ((basedArgument read start call represented).map (P.paths f).apex)

set_option maxHeartbeats 800000 in
theorem motion_end (side : Bool) : ((motionAlong read start call index names sourceMethod typed represented f).atEnd side).value =
    if side then (site.input.motion f).thenMap (applyPaths (result read start call index names sourceMethod typed represented Y))
    else (result read start call index names sourceMethod typed represented (P.paths f).apex).thenMap ((totals P.paths).motion f) := by
  let compare := (sections read start call index names sourceMethod typed).motion f
  let run := nativeValue read start call index names sourceMethod typed
  let called := basedArgument read start call represented
  have endpoints := evaluate_end (overV := applyPaths ((projection P.paths).map Y))
    ((arity read start).motion f) compare (applyPaths (run.map Y)) (applyPaths (index.map Y))
    (congrArg (fun move : Morphism (resolved read start call index names sourceMethod typed) (indices P.paths) =>
      applyPaths (move.map Y)) (result_over read start call index names sourceMethod typed)) side
  refine (congrArg (called.map (P.paths f).apex).thenMap endpoints).trans ?_
  cases side with
  | false =>
    exact (congrArg (fun map : Map ((arity read start).space (P.paths f).apex)
      ((SignatureNativePrefixArityLimits.pathShape (resolved read start call index names sourceMethod typed)).space Y) =>
        (called.map (P.paths f).apex).thenMap (map.thenMap (applyPaths (run.map Y))))
      ((sections read start call index names sourceMethod typed).motion_end f false)).trans
        (congrArg (chosen_at read start call index names sourceMethod typed represented (P.paths f).apex).thenMap (run.preserves f).symm)
  | true =>
    exact (congrArg (fun map => (called.map (P.paths f).apex).thenMap (map.thenMap (applyPaths (run.map Y))))
      ((sections read start call index names sourceMethod typed).motion_end f true)).trans
        (congrArg (fun map => map.thenMap
          (applyPaths (((sections read start call index names sourceMethod typed).value Y).thenMap (run.map Y)))) (called.preserves f))

end
end NatCubical.Glue.Sections.SignatureNativeRawMemberJCoherence
