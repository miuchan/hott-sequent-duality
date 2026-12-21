import CubicalSignatureNativeMixedTelescope
import CubicalSignatureNativePrefixRoofTransport

namespace NatCubical.Glue.Sections.SignatureNativeMixedRoofTransport

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Guarded)
open SignatureNativeGuardedCellModels (Model Arrow)
open SignatureNativeGuardedCellModelLifts (PreservationLine)
open SignatureNativeGuardedCellRoofRectification (oldRoof)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (decl : Guarded P)
  {source cap target : Model decl.rule}
  (w : Arrow cap source) (marked : P.Marked w.old)
  (f : P.models.Hom cap.old target.old) (prior : PreservationLine cap target f)

private abbrev nativeRoof :=
  SignatureNativePrefixRoofTransport.rectified (P.paths f) (decl.evaluation f) prior w (P.coreMarked marked)

/-- Rectifying the new value retains every matching mark of the prefix,
    including any previous declared small family. -/
def rectified : Cocycle (D := decl.next.models) decl.next.Marked source target :=
  ⟨(nativeRoof decl w marked f prior).apex, (nativeRoof decl w marked f prior).left,
    (nativeRoof decl w marked f prior).right, P.composeMarked (P.leftMarked f) marked⟩

def previous : Cocycle (D := P.models) P.Marked source.old target.old :=
  ⟨cap.old, w.old, f, marked⟩

theorem rectified_legs :
    oldRoof (rectified decl w marked f prior) =
      ⟨(P.paths f).apex, P.models.thenDo (P.paths f).left w.old, (P.paths f).right,
        P.composeMarked (P.leftMarked f) marked⟩ :=
  rfl

/-- The constant graph refines the original roof in the whole mixed prefix. -/
def refinement : Cocycle.Refinement P.Marked (previous decl w marked f) (oldRoof (rectified decl w marked f prior)) where
  value := (P.paths f).graph
  left := (P.models.assoc (P.paths f).graph (P.paths f).left w.old).symm.trans
    ((congrArg (fun arrow => P.models.thenDo arrow w.old) (P.paths f).graph_left).trans (P.models.id_then w.old))
  right := (P.paths f).graph_right

end
end NatCubical.Glue.Sections.SignatureNativeMixedRoofTransport
