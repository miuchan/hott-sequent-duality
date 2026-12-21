import CubicalSignatureNativeCompiledVerticalTower
import CubicalSignatureNativeAlgebraExample
import CubicalVertexLabelKernel
import CubicalSignatureNativeCheckedPathInputSyntax

namespace NatCubical.Glue.Sections.SignatureNativeCompiledVerticalExample

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSortDisplays (ofDisplay sigmaIso fibrant pack pack_projection unpack unpack_pack)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeCompiledVerticalTower (evaluated seedUnpack reads_checked_line)
open SignatureNativeCheckedPathInputRule (install install_chart operand)
open SignatureNativePathInputRule (nameInput newestClock)

noncomputable section

abbrev base : Context.{0} := SignatureNativeAlgebraExample.parameter
abbrev index := unitFamily base

private def labels : Fibrant.{1,0} index.family.total :=
  (show Fibrant.{0,0} Russell.terminalContext from VertexLabelKernel.family Bool).reindex
    ⟨fun _ => (), fun _ _ => rfl⟩

def model : SignatureNativeDependentSorts.Model base := ofDisplay index labels

/-- The Boolean family gives a nonconstant path at every index probe.
    The fresh coordinate is the actual Boolean label of each vertex. -/
def moving : RelativeMapHomotopy (Map.identityMap index.family.total) model.projection.value where
  line point := (sigmaIso index labels).forward.apply ⟨index.family.total.restrict point CubeSub.weaken, fun v => v 0⟩
  lineAt _ := rfl
  natural point sub := by
    refine ((sigmaIso index labels).forward.natural _ sub.lift).trans ?_
    exact congrArg (sigmaIso index labels).forward.apply
      (Sigma.ext (restrict_weaken_lift _ point sub) (heq_of_eq rfl))

def checkedLine : RelativeMapHomotopy (Map.identityMap index.family.total) (fibrant model).family.projection where
  line point := (pack model).apply (moving.line point)
  lineAt point :=
    (congrArg (fun map => map.apply (moving.line point)) (pack_projection model)).trans (moving.lineAt point)
  natural point sub := ((pack model).natural (moving.line point) sub.lift).trans
    (congrArg (pack model).apply (moving.natural point sub))

/-- The fixture is genuinely nonconstant already on the two ends of a
    rank-zero probe, in the original unwrapped Boolean payload. -/
theorem different_faces (point : index.family.total.At 0) :
    (moving.atEnd false).value.apply point ≠ (moving.atEnd true).value.apply point := by
  intro same
  have bits := congrArg (fun value => ((sigmaIso index labels).backward.apply value).2 Fin.elim0) same
  change false = true at bits
  cases bits

abbrev host := SignatureNativeAlgebraExample.host

abbrev received {d : Nat} (point : index.family.total.At d) :=
  nameInput (operand model host rfl (install model checkedLine) (install_chart model checkedLine)
    (index.family.total.restrict point CubeSub.weaken)) (newestClock d)

theorem reads_moving {d : Nat} (point : index.family.total.At d) :
    (seedUnpack model).val.apply ((evaluated model).value.apply (received point)) = moving.line point :=
  (reads_checked_line model host rfl checkedLine point).trans (unpack_pack model (moving.line point))

/-- The underlying path argument, result binder and two named endpoints
    come from the accepted original raw signature. -/
theorem written_checks :
    SignatureKaposiKovacsSyntax.checkSignature host
      (SignatureNativeMemberPathTraceMaps.initial index.family.total) SignatureNativeCheckedPathInputSyntax.written =
      some (SignatureNativeCheckedPathInputSyntax.complete index.family.total) :=
  SignatureNativeCheckedPathInputSyntax.checked host index.family.total rfl

theorem guard_checks (side : Bool) :
    (SignatureKaposiKovacsSyntax.RawTerm.elaborate host
      (SignatureNativeMemberPathTraceMaps.beforePath index.family.total)
      (SignatureNativeCheckedPathInputSyntax.writtenGuard side)).bind
        (host.atMember (SignatureNativeMemberPathTraceMaps.pathDomain index.family.total)) =
      some (SignatureNativeCheckedPathInputSyntax.guardMember host index.family.total rfl side) :=
  SignatureNativeCheckedPathInputSyntax.guard_checked host index.family.total rfl side

abbrev stages : PrincipalMatching.OrdinalShape.{0} where
  Index := Nat
  before := Nat.lt
  wellFounded := Nat.lt_wfRel.wf
  trans := Nat.lt_trans
  trichotomy := Nat.lt_trichotomy

private theorem another (stage : stages.Index) : ∃ later, stages.before stage later :=
  ⟨Nat.succ stage, Nat.lt_succ_self stage⟩

private theorem first (stage : stages.Index) : stages.atOrBefore 0 stage := by
  cases stage with
  | zero => exact .inl rfl
  | succ stage => exact .inr (Nat.zero_lt_succ stage)

open SignatureNativeCompiledVerticalTower (firstChart completion mappingIso)
open SignatureNativePrefixVerticalPathTower (pointObject rawAlgebra)
open SignatureNativeGuardRelativeAlgebraMaps (pathInputGuardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

abbrev completed := completion (O := stages) model 0 another
abbrev target := rawAlgebra (pointObject model)
abbrev action := pathInputGuardedAction index.family.total

/-- The actual completed recursive model has the all-rank comparison
    for this nonconstant instance and its native evaluated target. -/
def allRanks : Iso (StrictMaps action.input completed.algebra target)
    ((firstChart model).AttachmentCubes action target) :=
  mappingIso model another first target

end
end NatCubical.Glue.Sections.SignatureNativeCompiledVerticalExample
