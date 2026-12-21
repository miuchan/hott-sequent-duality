import CubicalSignatureNativePreservingPathFactorization
import CubicalSignatureNativeJointMappingPathFactorization

namespace NatCubical.Glue.Sections.SignatureNativePreservingPathChart

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow)
open SignatureNativePreservingPathFactorization (model earlier matching finish graph graph_forget graph_path)
open SignatureNativeSmallAttachmentPointwisePath (evaluate)
open SignatureNativeCheckedLoopHomotopy (stationary evaluateFamily_trajectory constantFamily_trajectory)
open SignatureNativeLinePathSpans (name trajectory_name ext)
open SignatureNativeJointMappingPathFactorization (Apex lowerRequest)
open SignatureNativePrefixUniversePullbacks (Literal literalIso literal_index)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (endpoint)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} (attached : Attachment arity)
  {X Y : Model attached} (f : Arrow X Y)

private abbrev raw := Apex f.display.value
private abbrev oldFamily := (Y.family : SignatureNativeUniverseRoofs.Model (arity.space Y.old))
private abbrev trace := SignatureNativeLinePathSpans.trajectory stationary (oldFamily attached (Y := Y))
private abbrev lower := evaluate attached Y false

private abbrev literal := Literal f.display (lower attached (Y := Y)).display (earlier attached f)
private abbrev view := literalIso f.display (lower attached (Y := Y)).display (earlier attached f) (matching attached (Y := Y))

private abbrev baseOf (owner : X.total.At d) := (arity.change f.old).apply (X.project.apply owner)

private theorem index_from_original {d : Nat} (p : (literal attached f).At d) :
    X.project.apply p.val.1.val.1 = p.val.1.val.2 :=
  p.val.1.property.symm.trans (congrArg (fun map => map.apply p.val.1.val.2) (arity.change_id X.old))

private theorem raw_line {d : Nat} (p : (raw attached f).At d) :
    p.val.2.1 = (arity.space Y.old).restrict (baseOf attached f p.val.1) CubeSub.weaken :=
  congrArg (fun value => value.val.2) p.property

private abbrev namedPath {d : Nat} (p : (raw attached f).At d) :=
  name stationary (oldFamily attached (Y := Y)) (baseOf attached f p.val.1) p.val.2 (raw_line attached f p)

private theorem namedPath_trace {d : Nat} (p : (raw attached f).At d) :
    (trace attached (Y := Y)).apply (namedPath attached f p) = p.val.2 :=
  trajectory_name stationary (oldFamily attached (Y := Y)) (baseOf attached f p.val.1) p.val.2 (raw_line attached f p)

private theorem pack_lower {d : Nat} (p : (raw attached f).At d) :
    (lower attached (Y := Y)).value.apply (namedPath attached f p) = f.value.apply p.val.1 :=
  (congrArg (fun map => map.apply (namedPath attached f p)) (evaluateFamily_trajectory Y.family false)).trans
    ((congrArg (endpoint Y.total false).apply (namedPath_trace attached f p)).trans (congrArg (fun q => q.val.1) p.property))

private def pack : Map (raw attached f) (literal attached f) where
  apply p := ⟨(⟨(p.val.1, X.project.apply p.val.1),
    congrArg (fun map => map.apply (X.project.apply p.val.1)) (arity.change_id X.old)⟩, namedPath attached f p),
      Subtype.ext (Prod.ext (pack_lower attached f p) rfl)⟩
  natural p sub := by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (Prod.ext rfl (X.project.natural p.val.1 sub))) ?_
    apply ext stationary (oldFamily attached (Y := Y))
    · exact ((X.project.thenMap (arity.change f.old)).natural p.val.1 sub)
    · exact ((trace attached (Y := Y)).natural (namedPath attached f p) sub).symm.trans
        ((congrArg (fun value => Y.total.restrict value sub.lift) (namedPath_trace attached f p)).trans
          (namedPath_trace attached f ((raw attached f).restrict p sub)).symm)

private theorem pull_lower {d : Nat} (p : (literal attached f).At d) :
    (endpoint Y.total false).apply ((trace attached (Y := Y)).apply p.val.2) = f.value.apply p.val.1.val.1 :=
  (congrArg (fun map => map.apply p.val.2) (evaluateFamily_trajectory Y.family false)).symm.trans
    (congrArg (fun q => q.val.1) p.property)

private theorem pull_base {d : Nat} (p : (literal attached f).At d) :
    ((trace attached (Y := Y)).apply p.val.2).1 = (arity.space Y.old).restrict (baseOf attached f p.val.1.val.1) CubeSub.weaken :=
  congrArg (fun q => (arity.space Y.old).restrict q CubeSub.weaken)
    ((congrArg (fun q => q.val.2) p.property).trans (congrArg (arity.change f.old).apply (index_from_original attached f p)).symm)

private def unpack : Map (literal attached f) (raw attached f) where
  apply p := ⟨(p.val.1.val.1, (trace attached (Y := Y)).apply p.val.2), Subtype.ext (Prod.ext (pull_lower attached f p) (pull_base attached f p))⟩
  natural p sub := Subtype.ext (Prod.ext rfl ((trace attached (Y := Y)).natural p.val.2 sub))

private theorem unpack_pack {d : Nat} (p : (raw attached f).At d) :
    (unpack attached f).apply ((pack attached f).apply p) = p :=
  Subtype.ext (Prod.ext rfl (namedPath_trace attached f p))

private theorem pack_unpack {d : Nat} (p : (literal attached f).At d) :
    (pack attached f).apply ((unpack attached f).apply p) = p := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext (Prod.ext rfl (index_from_original attached f p))) ?_
  apply ext stationary (oldFamily attached (Y := Y))
  · exact (congrArg (arity.change f.old).apply (index_from_original attached f p)).trans
      (congrArg (fun q => q.val.2) p.property).symm
  · exact namedPath_trace attached f ((unpack attached f).apply p)

variable (keeps : f.display.value.Preserves X.family.kan Y.family.kan)

/-- The alternate pointwise factorization has the literal physical
    mapping-path carrier of the stock factorization. -/
def physical : Iso (raw attached f) (model attached f keeps).total where
  forward := (pack attached f).thenMap (view attached f).backward
  backward := (view attached f).forward.thenMap (unpack attached f)
  backward_forward p := (congrArg (unpack attached f).apply ((view attached f).forward_backward ((pack attached f).apply p))).trans
    (unpack_pack attached f p)
  forward_backward p := (congrArg (view attached f).backward.apply (pack_unpack attached f ((view attached f).forward.apply p))).trans
    ((view attached f).backward_forward p)

theorem physical_index :
    (physical attached f keeps).forward.thenMap (model attached f keeps).project =
      (SignatureNativeJointMappingPathFactorization.forget f.display.value).thenMap X.project :=
  Map.equal_of_apply_eq fun p =>
    (literal_index f.display (lower attached (Y := Y)).display (earlier attached f) (matching attached (Y := Y)) _).symm.trans
      (congrArg (fun q => q.val.1.val.2) ((view attached f).forward_backward ((pack attached f).apply p)))

theorem physical_forget :
    (physical attached f keeps).forward.thenMap (SignatureNativePreservingPathFactorization.forget attached f keeps).value =
      SignatureNativeJointMappingPathFactorization.forget f.display.value :=
  Map.equal_of_apply_eq fun p => congrArg (fun q => q.val.1.val.1) ((view attached f).forward_backward ((pack attached f).apply p))

theorem physical_finish :
    (physical attached f keeps).forward.thenMap (finish attached f keeps).value =
      SignatureNativeJointMappingPathFactorization.newRight f.display.value := by
  apply Map.equal_of_apply_eq
  intro d p
  have pathRead := congrArg (fun a => a.val.2) ((view attached f).forward_backward ((pack attached f).apply p))
  exact (congrArg (evaluate attached Y true).value.apply pathRead).trans
    ((congrArg (fun map => map.apply (namedPath attached f p)) (evaluateFamily_trajectory Y.family true)).trans
      (congrArg (endpoint Y.total true).apply (namedPath_trace attached f p)))

theorem physical_graph :
    (graph attached f keeps).value.thenMap (physical attached f keeps).backward =
      SignatureNativeJointMappingPathFactorization.graph f.display.value := by
  apply Map.equal_of_apply_eq
  intro d p
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun (map : Arrow X X) => map.value.apply p) (graph_forget attached f keeps)
  · have pathRead := congrArg (fun map => map.value.apply p) (graph_path attached f keeps)
    exact (congrArg (trace attached (Y := Y)).apply pathRead).trans
      (congrArg (fun map => map.apply (f.value.apply p)) (constantFamily_trajectory Y.family))

/-- The name on the alternate selected display is the original
    whole name on the strict stationary graph. -/
theorem physical_name :
    (model attached f keeps).name.value.thenMap (physical attached f keeps).backward =
      X.name.value.thenMap (SignatureNativeJointMappingPathFactorization.graph f.display.value) := by
  let arrow := graph attached f keeps
  have unchanged : (attached.map arrow.old).value = Map.identityMap (attached.total X.old) := attached.map_id _
  have exactName : X.name.value.thenMap arrow.value = (model attached f keeps).name.value :=
    arrow.reads.trans (congrArg (fun map => map.thenMap (model attached f keeps).name.value) unchanged)
  exact (congrArg (fun map => map.thenMap (physical attached f keeps).backward) exactName).symm.trans
    (congrArg X.name.value.thenMap (physical_graph attached f keeps))

end
end NatCubical.Glue.Sections.SignatureNativePreservingPathChart
