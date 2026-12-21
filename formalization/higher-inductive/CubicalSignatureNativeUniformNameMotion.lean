import CubicalSignatureNativeJointMappingPathFactorization
import CubicalSignatureNativeGuardedCellFilling
import CubicalSignatureMixedFramePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeUniformNameMotion

open SignatureIdentityCompiler (Context)
open BoundSides (CubeSub)
open SignatureNativeJointMappingPathFactorization (lowerRequest)
open SignatureNativeGuardedCellFilling (pathRequest)
open SignatureMixedFramePullbacks (constantLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint relativeLower relativeLowerUniform)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan)
open BrownDenominators (UniformFillers)

universe u

/-- The inclusion lifts against uniform original-face fillers. This
    only asks for lifting against the marked maps. -/
def LiftsUniform {S A : Context.{u}} (inclusion : Map S A) : Prop :=
  ∀ {E B : Context.{u}} (over : Map E B), UniformFillers (over := over) Cofibrations.original →
    ∀ (name : Map S E) (request : Map A B), name.thenMap over = inclusion.thenMap request →
      ∃ picked : Map A E, inclusion.thenMap picked = name ∧ picked.thenMap over = request

noncomputable section

section Extend

variable {S A E B : Context.{u}} (inclusion : Map S A) {over : Map E B} {parameter : Map A B}
  (start : FamilyMap parameter over (Map.identityMap B))
  (motion : RelativeMapHomotopy (inclusion.thenMap parameter) over)
  (lower : (motion.atEnd false).value = inclusion.thenMap start.value)

private abbrev pathName : Map S (paths E) := ⟨motion.line, motion.natural⟩

include lower in
private theorem lower_request :
    (pathName inclusion motion).thenMap (relativeLower over) = inclusion.thenMap (lowerRequest start) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) lower) (motion.lineAt point))

include lower in
/-- A relative motion of the name extends from an existing whole
    lift using only the uniform lower-end projection. -/
theorem extend (lifting : LiftsUniform inclusion) (kan : Kan Cofibrations.original over) :
    ∃ larger : RelativeMapHomotopy parameter over,
      (larger.atEnd false).value = start.value ∧
      ∀ {d} (point : S.At d), larger.line (inclusion.apply point) = motion.line point := by
  obtain ⟨pick, named, requested⟩ := lifting (relativeLower over) (relativeLowerUniform over kan)
    (pathName inclusion motion) (lowerRequest start) (lower_request inclusion start motion lower)
  let result : RelativeMapHomotopy parameter over :=
    ⟨pick.apply, fun point => congrArg (fun m => (m.apply point).val.2) requested, pick.natural⟩
  exact ⟨result, Map.equal_of_apply_eq fun point => congrArg (fun m => (m.apply point).val.1) requested,
    fun point => congrArg (fun m => m.apply point) named⟩

end Extend

section FixEnds

variable {S A E B : Context.{u}} (inclusion : Map S A) {over : Map E B} {parameter : Map A B}
  (initial : RelativeMapHomotopy parameter over)

abbrev trajectory : Map A (paths E) := ⟨initial.line, initial.natural⟩
private abbrev endpoints := fun side => (initial.atEnd side).value

abbrev endpointRequest := pathRequest over (constantLine parameter) (endpoints initial)
  (fun side => Map.equal_of_apply_eq (initial.atEnd side).over)

private def existing : FamilyMap (endpointRequest initial) (relativeEndsMap over) (Map.identityMap _) where
  value := trajectory initial
  over point := RelativeEnds.ext over (initial.lineAt point) rfl

variable (namedMotion : RelativeMapHomotopy (inclusion.thenMap (endpointRequest initial)) (relativeEndsMap over))
  (low : (namedMotion.atEnd false).value = inclusion.thenMap (trajectory initial))

include low in
/-- A relative motion of the named restriction of a relative path
    extends without altering either endpoint of the original path. -/
theorem change_restriction (lifting : LiftsUniform inclusion) (kan : Kan Cofibrations.original over) :
    ∃ repaired : RelativeMapHomotopy parameter over,
      (∀ side, (repaired.atEnd side).value = (initial.atEnd side).value) ∧
      inclusion.thenMap (trajectory repaired) = (namedMotion.atEnd true).value := by
  obtain ⟨whole, _, agrees⟩ := extend inclusion (existing initial) namedMotion low lifting (relativeEndsKan over kan)
  let read := whole.atEnd true
  let repaired : RelativeMapHomotopy parameter over := {
    line := read.value.apply
    lineAt := fun point => congrArg RelativeEnds.named (read.over point)
    natural := read.value.natural }
  refine ⟨repaired, fun side => Map.equal_of_apply_eq fun point => congrArg (fun ends => ends.point side) (read.over point), ?_⟩
  exact Map.equal_of_apply_eq fun point => congrArg (fun path => (paths E).restrict path (CubeSub.close true)) (agrees point)

end FixEnds

end
end NatCubical.Glue.Sections.SignatureNativeUniformNameMotion
