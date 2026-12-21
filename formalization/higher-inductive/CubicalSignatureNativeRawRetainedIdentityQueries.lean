import CubicalSignatureNativeRawMemberSectionTransport
import CubicalSignatureNativeRawTapeCompiler

namespace NatCubical.Glue.Sections.SignatureNativeRawRetainedIdentityQueries

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativeRetainedWrittenBoundaries (site endpoint motions value)
open SignatureNativeRawMemberIdentity (SectionRead readFrom)
open SignatureNativeRawMemberSectionTransport (retagRead retagRead_lexical recheckedCode recheckedMotion identity)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawTapeCompiler (Tape)

universe u

noncomputable section
set_option maxHeartbeats 1250000

variable {B : Context.{u}} {P Q : Prefix B} {old next : Scope.{u}}
  {origin : Site P.paths old} {finish : Site Q.paths next} {host : Host.{u}}
  {code left right : RawTerm} (r : Restriction P Q) (coordinates : r.Coordinates)
  (domain : Meaning host origin code) (motion : Motions domain.endpoint)

abbrev oldSite (older : Site P.paths old) := site r coordinates older

private theorem oldNames (X : Q.models.Obj) :
    ((endpoint r domain.endpoint).family X).classify = ((oldSite r coordinates origin).chart X).thenMap domain.code.name :=
  Russell.classify_decodeFibrant _

def retainedCode : Meaning host (oldSite r coordinates origin) code :=
  ⟨domain.code, domain.checked,
    Action.ofEndpoint (oldSite r coordinates origin) (endpoint r domain.endpoint) (oldNames r coordinates domain)⟩

theorem retained_endpoint : (retainedCode r coordinates domain).endpoint = endpoint r domain.endpoint :=
  Action.ofEndpoint_exact (oldSite r coordinates origin) (endpoint r domain.endpoint) (oldNames r coordinates domain)

abbrev retainedMotion : Motions (retainedCode r coordinates domain).endpoint :=
  (retained_endpoint r coordinates domain).symm ▸ motions r motion

variable {raw : RawTerm} (read : SectionRead domain motion raw)

private theorem section_index :
    (value r coordinates read.value).index = Morphism.id (oldSite r coordinates origin).input := by
  calc
    _ = r.morphism read.value.index := r.morphism_comp _ _ |>.symm
    _ = r.morphism (Morphism.id origin.input) := congrArg (r.morphism ·) read.sectionAt
    _ = _ := Morphism.ext (funext fun _ => rfl)

/-- Keep an earlier operand at the restricted model prefix. The member
    and lexical check are unchanged, while the evaluated section reads
    through the original restriction of the whole model path. -/
def retain : SectionRead (retainedCode r coordinates domain) (retainedMotion r coordinates domain motion) raw :=
  let earlier := @retagRead B Q host old (oldSite r coordinates origin) raw
    (endpoint r domain.endpoint) (retainedCode r coordinates domain).endpoint
    (retained_endpoint r coordinates domain).symm (motions r motion)
    (value r coordinates read.value) (section_index r coordinates domain motion read)
  ⟨earlier.val, earlier.property⟩

theorem retain_lexical : (retain r coordinates domain motion read).value.lexical = read.value.lexical :=
  retagRead_lexical _ _ _

variable {written : RawSignature} (tape : Tape host origin written finish)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (external : Kernel host host Admits) (converts : ConversionReplay host.identity host.identity)
  (applications : ApplicationReads host host Admits) (admitted : Admits tape.replay.move.base)
  (first : SectionRead domain motion left) (last : SectionRead domain motion right)

abbrev address (slot : Nat) : Nat := slot + written.length

include external converts applications admitted in
/-- Transport the two original native identity operands along an
    arbitrary installed raw tape. The ordinary raw identity reader
    accepts their shifted occurrences and builds its actual family. -/
theorem after_tape {firstMember lastMember : MemberAt domain.code.name}
    (firstSelected : host.atMember domain.code first.value.lexical = some firstMember)
    (lastSelected : host.atMember domain.code last.value.lexical = some lastMember) :
    ∃ (movedDomain : Meaning host finish (term (address (written := written)) code))
      (movedMotion : Motions movedDomain.endpoint)
      (first' : SectionRead movedDomain movedMotion (term (address (written := written)) left))
      (last' : SectionRead movedDomain movedMotion (term (address (written := written)) right))
      (read : Read host finish (.memberIdentity (term (address (written := written)) code)
        (term (address (written := written)) left) (term (address (written := written)) right))),
      readFrom movedDomain movedMotion first' last' = some read ∧
        movedDomain.code.name = tape.replay.move.rename.change.thenMap domain.code.name := by
  let replay := tape.replay
  let retained := retainedCode replay.restriction replay.coordinates domain
  let paths := retainedMotion replay.restriction replay.coordinates domain motion
  let previousFirst := retain replay.restriction replay.coordinates domain motion first
  let previousLast := retain replay.restriction replay.coordinates domain motion last
  have chosenFirst : host.atMember retained.code previousFirst.value.lexical = some firstMember := by
    change host.atMember domain.code (retain replay.restriction replay.coordinates domain motion first).value.lexical =
      some firstMember
    rw [retain_lexical]
    exact firstSelected
  have chosenLast : host.atMember retained.code previousLast.value.lexical = some lastMember := by
    change host.atMember domain.code (retain replay.restriction replay.coordinates domain motion last).value.lexical =
      some lastMember
    rw [retain_lexical]
    exact lastSelected
  obtain ⟨shifted, checked, names⟩ := (rechecks converts external applications code replay.move admitted).code _ domain.checked
  obtain ⟨first', last', query⟩ := identity retained paths converts replay.comparison checked names
    previousFirst previousLast (rechecks converts external applications left replay.move admitted)
    (rechecks converts external applications right replay.move admitted) chosenFirst chosenLast
  obtain ⟨read, found⟩ := Option.isSome_iff_exists.mp query
  have addresses : replay.move.rename.index = address (written := written) :=
    funext fun k => tape.replay_index k
  rw [← addresses]
  exact ⟨_, _, first', last', read, found, names⟩

end
end NatCubical.Glue.Sections.SignatureNativeRawRetainedIdentityQueries
