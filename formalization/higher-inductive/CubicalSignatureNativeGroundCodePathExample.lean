import CubicalSignatureNativeAutomaticPointQueries
import CubicalSignatureNativeExternalKernelExample
import CubicalSignatureNativeRawGroundCodePaths

namespace NatCubical.Glue.Sections.SignatureNativeGroundCodePathExample

open SignatureKaposiKovacsSyntax (Scope RawType)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureNativeExternalKernelExample (host kernel)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativeRawTapeCompiler (Head RepresentedLine Resolver Result Tape compile readHead)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots variableLine)
open SignatureNativeRawGroundCodePaths (advanceShared readShared evaluated_fresh)
open SignatureNativeInstalledCodePathSpines (Packet)

noncomputable section

private abbrev root := Prefix.native base

private def start : Site root.paths (Scope.empty base) where
  input := external root.paths base
  generated := .fixed _
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

private abbrev universeHead : Head host start .typeUniverse := .universe

private abbrev seed := SignatureNativeRawMemberSlotIdentityCompiler.initial (host := host) start

private abbrev canon := SignatureNativeAutomaticPointQueries.choices base host

variable (converts : ConversionReplay host.identity host.identity)
  (applications : ApplicationReads host host (fun {_ _} _ => True))

private abbrev native : Resolver base host :=
  SignatureNativeAutomaticPointQueries.native converts kernel applications (fun _ => True.intro)

private abbrev afterUniverse := (native converts applications).advance seed universeHead

private def certified : SupportedSlots (afterUniverse converts applications).codes :=
  (afterUniverse converts applications).certificates.get (by rfl)

private theorem available :
    (variableLine (afterUniverse converts applications).codes (certified converts applications) 0 0).isSome := rfl

private def line : RepresentedLine host universeHead.bound (.variable 0) (.variable 0) :=
  (variableLine (afterUniverse converts applications).codes (certified converts applications) 0 0).get
    (available converts applications)

private abbrev head := Head.codeLine (line converts applications)

def writtenType : RawType := .codeIdentity (.variable 0) (.variable 0)

private theorem reads_head {resolver : Resolver base host} (state : resolver.State universeHead.bound)
    {found : RepresentedLine host universeHead.bound (.variable 0) (.variable 0)}
    (selected : resolver.codeLine state (.variable 0) (.variable 0) = some found) :
    readHead resolver state writtenType = some (.codeLine found) := by
  simp only [readHead, writtenType, selected]

private theorem head_found : readHead (native converts applications) (afterUniverse converts applications) writtenType =
      some (head converts applications) := by
  apply reads_head
  change ((((afterUniverse converts applications).certificates).bind fun support =>
    variableLine (afterUniverse converts applications).codes support 0 0).orElse fun _ =>
      SignatureNativeCodeSlotResolver.codeLine canon (afterUniverse converts applications).codes (.variable 0) (.variable 0)) = _
  have ready : (afterUniverse converts applications).certificates = some (certified converts applications) := rfl
  rw [ready, Option.bind_some, ← Option.some_get (available converts applications), Option.orElse_some]
  rfl

private def tape : Tape host start [.typeUniverse, writtenType] (head converts applications).bound :=
  .cons universeHead (.cons (head converts applications) (.nil (head converts applications).bound))

def compilation : Result (native converts applications) start [.typeUniverse, writtenType] :=
  ⟨(head converts applications).next, _, (head converts applications).bound, tape converts applications,
    (native converts applications).advance (afterUniverse converts applications) (head converts applications)⟩

theorem compiles : compile (native converts applications) start seed [.typeUniverse, writtenType] =
    some (compilation converts applications) :=
  (tape converts applications).compile_replays (native converts applications) seed
    ⟨rfl, head_found converts applications, True.intro⟩

/-- The ordinary resolver installs a ground code identity and reads its
    original whole proof at the actual fresh lexical variable. -/
theorem compiled_call : ∃ packet : Packet host (compilation converts applications).finalSite (.variable 0),
    SignatureNativeRawMemberSlotIdentityCompiler.readCodePathAtState canon converts kernel applications
      (compilation converts applications).state (.variable 0) = some packet := by
  apply Option.isSome_iff_exists.mp
  exact evaluated_fresh (afterUniverse converts applications).codePathSpines (line converts applications) _

end
end NatCubical.Glue.Sections.SignatureNativeGroundCodePathExample
