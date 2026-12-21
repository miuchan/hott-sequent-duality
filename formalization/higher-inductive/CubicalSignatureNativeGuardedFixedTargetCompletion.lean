import CubicalSignatureNativeGuardedCompletedRoofContraction
import CubicalSignatureMarkedRoofPathCompletion

namespace NatCubical.Glue.Sections.SignatureNativeGuardedFixedTargetCompletion

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model)
open SignatureNativeGuardedCompletedRoofContraction (Completion)
open SignatureMarkedRoofPathCompletion (complete unit)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule)

/-- Use the chosen earlier marked pullbacks of one fixed right target
    interval. The two original triangles follow from reflexivity and
    the actual pullback universal property. -/
def completion {path : old.models.Obj} (lower upper : old.models.Hom path target.old)
    (covered : old.Marked lower) (reflexivity : old.models.Hom target.old path)
    (lower_refl : old.models.thenDo reflexivity lower = old.models.id target.old)
    (upper_refl : old.models.thenDo reflexivity upper = old.models.id target.old) :
    Completion source target :=
  let lift := complete old.Marked old.hypercovers lower upper covered source.old
  let graph := unit old.Marked old.hypercovers lower upper covered source.old reflexivity lower_refl upper_refl
  ⟨lift.obj, lift.map, lift.map_id, lift.map_comp, graph.component, graph.natural⟩

/-- In every actual old prefix the mapping-path object of the target
    identity already supplies the required fixed path and marked leg. -/
def stationary : Completion source target :=
  let path := old.paths (old.models.id target.old)
  completion source target path.left path.right (old.leftMarked (old.models.id target.old)) path.graph
    path.graph_left path.graph_right

end
end NatCubical.Glue.Sections.SignatureNativeGuardedFixedTargetCompletion
