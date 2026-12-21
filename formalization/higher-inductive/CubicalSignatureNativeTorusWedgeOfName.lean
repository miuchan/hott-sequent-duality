import CubicalSignatureNativeTorusSingleLegReselection
import CubicalSignatureNativeTorusHornReads

namespace NatCubical.Glue.Sections.SignatureNativeTorusWedgeOfName

open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeTorusCheckedHornNames (selected selected_reads wedgeMap)
open SignatureNativeCheckedTorusHornReplacement (Original atQ wedgeIn)
open SignatureNativeCheckedTorusRecordedGuard (Recorded seedIn)
open SignatureNativeTorusHornAttachment (Names namedWedge)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (tensor)

universe u
noncomputable section

variable {S T : CheckedBoundary.{u}} (first : Recorded S) (next : Original T)
  (base : Map S.scope.total T.scope.total) (move : Map S.E T.E)

private theorem first_wedge :
    (atQ S wedgeIn).thenMap first.map.value = wedgeMap S.reader :=
  (congrArg (atQ S namedWedge).thenMap first.selected_seed).trans
    (congrArg Names.onWedge (selected_reads S.reader))

private theorem next_wedge :
    (atQ T wedgeIn).thenMap next.map.value = wedgeMap T.reader :=
  next.wedge.trans (congrArg Names.onWedge (selected_reads T.reader))

/-- Even before testing the two J fillers, preserving the full
    physical globular attachment retains its original checked wedge. -/
theorem preserves_wedge
    (reads : first.map.value.thenMap move = (tensor (Map.identityMap Globular.{u}) base).thenMap next.map.value) :
    (wedgeMap S.reader).thenMap move = (tensor (Map.identityMap Wedge.{u}) base).thenMap (wedgeMap T.reader) :=
  (congrArg (fun name => name.thenMap move) (first_wedge first).symm).trans
    ((congrArg (atQ S wedgeIn).thenMap reads).trans
      (congrArg (tensor (Map.identityMap Wedge.{u}) base).thenMap (next_wedge next)))

end
end NatCubical.Glue.Sections.SignatureNativeTorusWedgeOfName
