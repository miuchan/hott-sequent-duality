import CubicalSignatureNativeCheckedTorusJointReplacement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorEndpointReads

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusJointReplacement (Compatible)
open SignatureNativeTorusHornAttachment (Names namedWedge FilledWedge)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeTorusCheckedHornNames (selected_reads wedgeMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant)

universe u

noncomputable section

variable (S : CheckedBoundary.{u}) (before : Original S) {V R : Context.{u}}
  (joint : Map S.E V) (rightPath : Map S.E (paths R))
  (ends : Bool → Map V R)
  (reads : ∀ side, rightPath.thenMap (endpoint R side) = joint.thenMap (ends side))

abbrev oldSeed := (atQ S seedIn).thenMap before.map.value

variable (stationary : (oldSeed S before).thenMap rightPath =
  (oldSeed S before).thenMap ((rightPath.thenMap (endpoint R false)).thenMap (constant R)))

include stationary in
/-- The wedge read by the recovered lexical object belongs to the
    original stationary name. Its entire right comparison is constant. -/
theorem wedge_fixed :
    (wedgeMap S.reader).thenMap rightPath =
      (wedgeMap S.reader).thenMap ((rightPath.thenMap (endpoint R false)).thenMap (constant R)) := by
  have seed := congrArg Names.onWedge (selected_reads S.reader)
  have readsWedge : (atQ S namedWedge).thenMap (oldSeed S before) = wedgeMap S.reader :=
    before.wedge.trans seed
  exact (congrArg (fun f => f.thenMap rightPath) readsWedge).symm.trans
    ((congrArg (atQ S namedWedge).thenMap stationary).trans
      (congrArg (fun f => f.thenMap ((rightPath.thenMap (endpoint R false)).thenMap (constant R))) readsWedge))

include reads stationary in
/-- Holding the two original apex coordinates keeps the endpoints of
    each actual selected horn equal, before testing any choice of
    right relative path composition. -/
theorem selected_ends (fits : Compatible S before joint) :
    (horns S).thenMap (rightPath.thenMap (endpoint R true)) =
      (horns S).thenMap (rightPath.thenMap (endpoint R false)) := by
  have atOld (side : Bool) :
      (horns S).thenMap (rightPath.thenMap (endpoint R side)) =
      (oldSeed S before).thenMap (rightPath.thenMap (endpoint R side)) :=
    (congrArg (horns S).thenMap (reads side)).trans
      ((congrArg (fun f => f.thenMap (ends side)) fits).trans
        (congrArg (oldSeed S before).thenMap (reads side).symm))
  have oldSame : (oldSeed S before).thenMap (rightPath.thenMap (endpoint R true)) =
      (oldSeed S before).thenMap (rightPath.thenMap (endpoint R false)) := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun f : Map (Product FilledWedge.{u} (Q S)) (paths R) => (endpoint R true).apply (f.apply point)) stationary).trans
      (restrict_weaken_close R ((endpoint R false).apply (rightPath.apply ((oldSeed S before).apply point))) true)
  exact (atOld true).trans (oldSame.trans (atOld false).symm)

end

end NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorEndpointReads
