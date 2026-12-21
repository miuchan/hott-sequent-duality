import CubicalSignatureNativeGuardResolutionExtension
import CubicalSignatureNativePrefixGuardPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeGuardResolutionAdjunction

open BoundSides (CubeSub)
open DependentProduct (Section evaluate evaluate_eq)
open SignatureNativePrefixTables (tabulate)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativePrefixArityLimits (lift lift_left lift_right hom_ext)
open SignatureNativeGuardTableAnchor (anchor slot probe)
open SignatureNativeGuardResolutionExtension
  (full argument coordinate projectTable dataTable fullParameter guarded restrictArgument evaluateGuard evaluate_over guardSlot guardTable)
open SignatureNativeGuardedCellFilling (inclusion faceContext)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S T : Shape P} (parameter : Morphism S (external P K)) (nextParameter : Morphism T (external P K))
  (face : CofibrantParameterFace Cofibrations.original K)
  (change : Morphism T S) (over : change.thenMap parameter = nextParameter)

/-- Restrict a map over the same written external parameter to the actual
    original guard, including its motion. -/
def guardAlong : Morphism (guardShape T nextParameter face) (guardShape S parameter face) where
  map X := SignatureNativePrefixGuardPullbacks.restrict face (change.map X)
    (congrArg (fun arrow => arrow.map X) over)
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun arrow => arrow.apply point.val) (change.natural f))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun arrow => arrow.apply point.val) (change.preserves f))

theorem guardAlong_inclusion :
    (guardAlong parameter nextParameter face change over).thenMap (guardInclusion S parameter face) =
      (guardInclusion T nextParameter face).thenMap change :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem guardAlong_slot :
    (guardAlong parameter nextParameter face change over).thenMap (slot parameter face) = slot nextParameter face :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun arrow => (arrow.map X).apply point.val) over))

variable (localResolution : Resolution (guardShape S parameter face))

variable {nextParameter over}

abbrev lower := guardAlong parameter (change.thenMap parameter) face change rfl

/-- A local choice over the restriction of the given original argument map. -/
abbrev LocalLift :=
  {chosen : Morphism (guardShape T (change.thenMap parameter) face) localResolution.arity //
    chosen.thenMap localResolution.toArgument = lower parameter face change}

/-- A full choice over the given original argument map. -/
abbrev GlobalLift :=
  {chosen : Morphism T (full parameter face localResolution) //
    chosen.thenMap (argument parameter face localResolution) = change}

section Name

variable (chosen : LocalLift parameter face change localResolution)

private theorem named_over :
    chosen.val.thenMap (coordinate parameter face localResolution) = slot (change.thenMap parameter) face :=
  (congrArg (fun arrow => arrow.thenMap (slot parameter face)) chosen.property).trans
    (guardAlong_slot parameter (change.thenMap parameter) face change rfl)

private def named := (anchor (change.thenMap parameter) face).thenMap
  (SignatureNativePrefixTableMaps.map (inclusion face) (slot (change.thenMap parameter) face)
    (coordinate parameter face localResolution) chosen.val (named_over parameter face change localResolution chosen))

private theorem agrees (X : C.Obj) :
    (change.map X).thenMap ((anchor parameter face).map X) =
      ((named parameter face change localResolution chosen).map X).thenMap
        ((projectTable parameter face localResolution).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
  intro e sub position fit
  let guardedPoint := probe (change.thenMap parameter) face X point sub position fit
  have base := congrArg (fun arrow => (arrow.map X).apply guardedPoint) chosen.property
  apply Subtype.ext
  exact ((change.map X).natural point sub).trans (congrArg Subtype.val base).symm

/-- Transpose a local lift by tabulating all actual guarded probes of the
    original input, before taking the actual extension pullback. -/
def transpose : GlobalLift parameter face change localResolution :=
  ⟨lift (anchor parameter face) (projectTable parameter face localResolution)
      change (named parameter face change localResolution chosen) (agrees parameter face change localResolution chosen),
    Morphism.ext (funext fun X => lift_left _ _ _ _ _ X)⟩

theorem transpose_table :
    (transpose parameter face change localResolution chosen).val.thenMap (dataTable parameter face localResolution) =
      named parameter face change localResolution chosen :=
  Morphism.ext (funext fun X => lift_right _ _ _ _ _ X)

end Name

section Restrict

variable (chosen : GlobalLift parameter face change localResolution)

private theorem lifted_parameter :
    chosen.val.thenMap (fullParameter parameter face localResolution) = change.thenMap parameter :=
  congrArg (fun arrow => arrow.thenMap parameter) chosen.property

private abbrev guardedLift := guardAlong (fullParameter parameter face localResolution) (change.thenMap parameter)
  face chosen.val (lifted_parameter parameter face change localResolution chosen)

private theorem guarded_argument :
    (guardedLift parameter face change localResolution chosen).thenMap (restrictArgument parameter face localResolution) =
      lower parameter face change :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun arrow => (arrow.map X).apply point.val) chosen.property))

/-- Evaluate a full lift at the actual guard slot of the same argument. -/
def untranspose : LocalLift parameter face change localResolution :=
  ⟨(guardedLift parameter face change localResolution chosen).thenMap (evaluateGuard parameter face localResolution),
    (congrArg (guardedLift parameter face change localResolution chosen).thenMap
      (evaluate_over parameter face localResolution)).trans (guarded_argument parameter face change localResolution chosen)⟩

end Restrict

theorem untranspose_transpose (chosen : LocalLift parameter face change localResolution) :
    untranspose parameter face change localResolution (transpose parameter face change localResolution chosen) = chosen := by
  apply Subtype.ext
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (chosen.val.map X).apply (Subtype.ext ((T.space X).identity point.val))

section RoundTrip

variable (chosen : GlobalLift parameter face change localResolution)

private def asTable (X : C.Obj) (d : Nat) (point : (T.space X).At d) :
    ((tabulate (inclusion face) (coordinate parameter face localResolution)).space X).At d :=
  ((dataTable parameter face localResolution).map X).apply ((chosen.val.map X).apply point)

private theorem table_base (X : C.Obj) {d : Nat} (point : (T.space X).At d) :
    ((change.thenMap parameter).map X).apply point = (asTable parameter face change localResolution chosen X d point).1 := by
  let selected := (chosen.val.map X).apply point
  have over := congrArg (fun arrow => (arrow.map X).apply point) chosen.property
  exact (congrArg (parameter.map X).apply over).symm.trans
    (congrArg Sigma.fst selected.property).symm

private theorem position_exact (X : C.Obj) {d e : Nat} (point : (T.space X).At d) (sub : CubeSub d e)
    (position : (faceContext face).At e)
    (named : position.val = K.restrict (((change.thenMap parameter).map X).apply point) sub) :
    ((guardSlot parameter face localResolution).map X).apply (((guardedLift parameter face change localResolution chosen).map X).apply
      (probe (change.thenMap parameter) face X point sub position named)) = position := by
  let atProbe := probe (change.thenMap parameter) face X point sub position named
  have guardedRead := congrArg (fun arrow => (arrow.map X).apply atProbe)
    (guarded_argument parameter face change localResolution chosen)
  have extSlot := congrArg (fun arrow => (arrow.map X).apply atProbe)
    (guardAlong_slot parameter (change.thenMap parameter) face change rfl)
  exact (congrArg ((slot parameter face).map X).apply guardedRead).trans
    (extSlot.trans (SignatureNativeGuardTableAnchor.probe_slot (change.thenMap parameter) face X point sub position named))

/-- The guard restriction of a full choice determines every value in
    its table, including slots reached only by a mixed substitution. -/
private theorem original_probe (X : C.Obj) {d e : Nat} (point : (T.space X).At d) (sub : CubeSub d e)
    (position : (faceContext face).At e)
    (named : position.val = K.restrict (((change.thenMap parameter).map X).apply point) sub)
    (stored : position.val = K.restrict (asTable parameter face change localResolution chosen X d point).1 sub) :
    ((untranspose parameter face change localResolution chosen).val.map X).apply
        (probe (change.thenMap parameter) face X point sub position named) =
      (asTable parameter face change localResolution chosen X d point).2.apply sub position stored := by
  let atProbe := probe (change.thenMap parameter) face X point sub position named
  let lifted := ((guardedLift parameter face change localResolution chosen).map X).apply atProbe
  let table := asTable parameter face change localResolution chosen X d point
  let tables := tabulate (inclusion face) (coordinate parameter face localResolution)
  let reached := ((guardTable parameter face localResolution).map X).apply lifted
  let reachedSlot := ((guardSlot parameter face localResolution).map X).apply lifted
  have slots : reachedSlot = position :=
    position_exact parameter face change localResolution chosen X point sub position named
  have moved : reached = (tables.space X).restrict table sub :=
    (congrArg ((dataTable parameter face localResolution).map X).apply ((chosen.val.map X).natural point sub).symm).trans
      (((dataTable parameter face localResolution).map X).natural ((chosen.val.map X).apply point) sub).symm
  have fits : (inclusion face).apply reachedSlot = reached.1 := by
    exact (congrArg Sigma.fst lifted.val.property).symm
  have naturalEvaluation := evaluate_eq moved slots fits stored
  have identity : CubeEquivalent (sub.thenDo CubeSub.identity) sub :=
    fun axis value => congrArg (fun (probe : CubeSub d e) => (probe axis).erase.eval value) (cube_right_identity sub)
  change evaluate reached reachedSlot fits = _
  exact naturalEvaluation.trans (table.2.congruent identity position _ stored)

end RoundTrip

theorem transpose_untranspose (chosen : GlobalLift parameter face change localResolution) :
    transpose parameter face change localResolution (untranspose parameter face change localResolution chosen) = chosen := by
  apply Subtype.ext
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (congrArg (fun arrow => (arrow.map X).apply point) chosen.property).symm
  · let original := asTable parameter face change localResolution chosen X d point
    have same := table_base parameter face change localResolution chosen X point
    change ((named parameter face change localResolution (untranspose parameter face change localResolution chosen)).map X).apply point =
      original
    refine Sigma.ext same (Section.dependent_ext same ?_)
    intro e sub position next stored
    exact original_probe parameter face change localResolution chosen X point sub position next stored

/-- Strict universal property in the two actual slices, with both unit
    and counit calculations on the original evaluated morphisms. -/
theorem transposition :
    Function.Injective (transpose parameter face change localResolution) ∧
      Function.Surjective (transpose parameter face change localResolution) :=
  ⟨fun {first next} same =>
    (untranspose_transpose parameter face change localResolution first).symm.trans
      ((congrArg (untranspose parameter face change localResolution) same).trans
        (untranspose_transpose parameter face change localResolution next)),
    fun chosen => ⟨untranspose parameter face change localResolution chosen,
      transpose_untranspose parameter face change localResolution chosen⟩⟩

theorem transpose_unique
    (localChoice : LocalLift parameter face change localResolution)
    (fullChoice : GlobalLift parameter face change localResolution)
    (evaluates : untranspose parameter face change localResolution fullChoice = localChoice) :
    fullChoice = transpose parameter face change localResolution localChoice :=
  (transpose_untranspose parameter face change localResolution fullChoice).symm.trans
    (congrArg (transpose parameter face change localResolution) evaluates)

section Natural

variable {R : Shape P} (before : Morphism R T)

private abbrev preguard :=
  guardAlong (change.thenMap parameter) ((before.thenMap change).thenMap parameter) face before rfl

/-- Substituting an original argument commutes with taking the exact
    original guard. -/
def localPrecompose (chosen : LocalLift parameter face change localResolution) :
    LocalLift parameter face (before.thenMap change) localResolution :=
  ⟨(preguard parameter face change before).thenMap chosen.val,
    (congrArg (preguard parameter face change before).thenMap chosen.property).trans
      (Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => Subtype.ext rfl))⟩

def globalPrecompose (chosen : GlobalLift parameter face change localResolution) :
    GlobalLift parameter face (before.thenMap change) localResolution :=
  ⟨before.thenMap chosen.val, congrArg before.thenMap chosen.property⟩

theorem untranspose_precompose (chosen : GlobalLift parameter face change localResolution) :
    untranspose parameter face (before.thenMap change) localResolution
      (globalPrecompose parameter face change localResolution before chosen) =
    localPrecompose parameter face change localResolution before
      (untranspose parameter face change localResolution chosen) := by
  apply Subtype.ext
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  rfl

/-- Strict transposition is natural in the original input expression,
    preserving the entire evaluated motion on both sides. -/
theorem transpose_precompose (chosen : LocalLift parameter face change localResolution) :
    transpose parameter face (before.thenMap change) localResolution
      (localPrecompose parameter face change localResolution before chosen) =
    globalPrecompose parameter face change localResolution before (transpose parameter face change localResolution chosen) := by
  symm
  apply transpose_unique
  exact (untranspose_precompose parameter face change localResolution before _).trans
    (congrArg (localPrecompose parameter face change localResolution before)
      (untranspose_transpose parameter face change localResolution chosen))

end Natural

end
end NatCubical.Glue.Sections.SignatureNativeGuardResolutionAdjunction
