import CubicalSignatureNativeCheckedTorusPointSync
import CubicalSignatureNativeDeclaredLoopLexical

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoopSync

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixGuardedEndpointSource (formed finish freshCode fresh fresh_checks fresh_reads bind_old)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader)
open SignatureNativeCheckedTorusPrefix (installed admitted)
open SignatureNativeCheckedTorusPointSync (Read)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (converts : Reflexive host)

private abbrev pointed := SignatureNativeCheckedPointedUniverse.installed site host
private abbrev firstPrefix := SignatureNativeCheckedPointedLoop.installed site host (admitted site host converts)
private abbrev firstDecl := SignatureNativeCheckedPointedLoop.declaration site host (admitted site host converts)
private abbrev firstType := SignatureNativeCheckedPointedLoop.loopCode site host (admitted site host converts)
private abbrev secondDecl := SignatureNativeCheckedTorusPrefix.declaration site host converts
private abbrev secondType := SignatureNativeCheckedTorusPrefix.loopCode site host converts
private abbrev sinceFirst := ScopeWeakening.bind (finish (firstType site host converts)) (formed (secondType site host converts))

private def freshFirst : Read host (finish (firstType site host converts)) 0 :=
  ⟨freshCode (firstType site host converts), fresh (firstType site host converts), fresh_checks (firstType site host converts)⟩

private def freshSecond : Read host (finish (secondType site host converts)) 0 :=
  ⟨freshCode (secondType site host converts), fresh (secondType site host converts), fresh_checks (secondType site host converts)⟩

private abbrev live (side : Bool) :
    Read host (finish (secondType site host converts)) (SignatureNativeTorusCompositeSource.loopIndex side) :=
  ⟨(checkedReader site host converts).loopCode, (checkedReader site host converts).loop side,
    (checkedReader site host converts).loopAt side⟩

variable (X : (installed site host converts).models.Obj)

private abbrev atSecond := actualChart site host converts X
private abbrev atFirst := (SignatureNativeCheckedPointedLoop.finish site host (admitted site host converts)).chart X.old

/-- The exact slot 1 proof after opening the fourth declaration comes
    from the actual third declaration. The whole compact observation
    is the universal name of the original installed value. -/
abbrev first_payload :=
  let initial := freshFirst site host converts
  let stored := initial.shift (sinceFirst site host converts)
  let found := Read.same (live site host converts false) stored
  let reaches := initial.evaluated_shift (sinceFirst site host converts)
    (atFirst site host converts X) (atSecond site host converts X) (bind_old (secondDecl site host converts) X)
  let reads := fresh_reads (firstDecl site host converts) X.old
  let starts := congrArg (atSecond site host converts X).thenMap found
  starts.trans (reaches.trans reads)

/-- The exact slot 0 proof is the actual fourth declaration. Its
    compact observation retains the whole chosen proof. -/
abbrev second_payload :=
  let found := Read.same (live site host converts true) (freshSecond site host converts)
  let starts := congrArg (atSecond site host converts X).thenMap found
  starts.trans (fresh_reads (secondDecl site host converts) X)


end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoopSync
