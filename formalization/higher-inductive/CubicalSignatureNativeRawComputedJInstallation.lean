import CubicalSignatureNativeRawTapeCompiler

namespace NatCubical.Glue.Sections.SignatureNativeRawComputedJInstallation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixComputedJCodeLine (Computed)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawTapeCompiler (Head Represented Resolver readHead compile compile_after_head)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- A code-valued cut with a checked code-J operand factors through an
    earlier interpreted display. The earlier display supplies the motion
    and fibre certificate for the computed type at the actual argument. -/
structure Input (host : Host.{u}) (site : Site P.paths scope) where
  source : Computed host site
  motion : Motions source.earlier
  supported : P.Supported source.arity
  certificate : FibreCertificate (P := P) source.earlier motion

/-- The certificate follows the exact semantic code read returned by lookup. -/
abbrev Checked (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) :=
  (read : Read host site source) × FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)

namespace Input

variable (input : Input host site)

abbrev written := input.source.written

private abbrev original := Computed.Read.atModel input.source P.terminal.obj

def meaning : Meaning host site input.written :=
  ⟨input.original.code, input.original.checked, input.original.action⟩

theorem endpoint_exact :
    input.meaning.endpoint =
      SignatureNativePrefixCodeLineEndpointSubstitution.reindex input.source.earlier input.source.evaluation :=
  input.original.action_exact.trans
    (SignatureNativePrefixComputedJEndpoints.endpoint_eq site input.source.earlier input.source.evaluation
      input.source.checked)

def checked : Checked host site input.written := by
  let selectedMotion : Motions input.meaning.endpoint := input.endpoint_exact.symm ▸
    reindexMotions input.source.earlier input.source.evaluation input.motion
  refine ⟨Read.known input.meaning selectedMotion, ?_⟩
  change FibreCertificate (P := P) input.meaning.endpoint selectedMotion
  exact (input.certificate.reindex input.source.evaluation
    (P.generated_supported site.generated) input.supported).changeEndpoint input.endpoint_exact.symm

theorem raw_checked : RawTerm.code host scope input.written = some input.checked.1.tree.evaluate.code :=
  input.checked.1.tree.checked

theorem read_endpoint :
    input.checked.1.tree.evaluate.endpoint =
      SignatureNativePrefixCodeLineEndpointSubstitution.reindex input.source.earlier input.source.evaluation :=
  input.endpoint_exact

theorem read_motion :
    HEq (input.checked.1.tree.motions input.checked.1.leaves)
      (reindexMotions input.source.earlier input.source.evaluation input.motion) :=
  eqRec_heq _ _

private def atSource (written : RawTerm) : Option (Checked host site written) := by
  classical
  exact if same : input.written = written then some (same ▸ input.checked) else none

private theorem atSource_exact : input.atSource input.written = some input.checked := by
  simp [atSource]

end Input

/-- Recognize the original written term at the reached site, retaining
    the actual earlier fibre and its checked evaluation map. -/
def find (inputs : List (Input host site)) (written : RawTerm) : Option (Checked host site written) :=
  inputs.findSome? (fun input => input.atSource written)

theorem find_single (input : Input host site) : find [input] input.written = some input.checked := by
  simp [find, List.findSome?, Input.atSource_exact]

theorem find_present (inputs : List (Input host site)) (input : Input host site) (present : input ∈ inputs) :
    (find inputs input.written).isSome := by
  exact List.findSome?_isSome_iff.mpr ⟨input, present, by simp [Input.atSource_exact]⟩

namespace Checked

variable {source first last : RawTerm}

def declaration (checked : Checked host site source) : Represented host site source :=
  let read := checked.1
  let boundary := Boundary.unconstrained read.tree.evaluate (read.tree.motions read.leaves)
  ⟨read.tree, read.leaves, boundary, checked.2.declaration boundary⟩

def line (lower : Checked host site first) (upper : Checked host site last) :
    SignatureNativeRawNamedCodeIdentity.Checked host site first last :=
  ⟨lower.1, upper.1, lower.2, upper.2⟩

end Checked

abbrev Inputs (native : Resolver B host) :=
  ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope},
    native.State site → List (Input host site)

abbrev Reader (native : Resolver B host) :=
  ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope},
    native.State site → (source : RawTerm) → Option (Checked host site source)

variable (native : Resolver B host) (read : Reader native)

/-- Add computed code declarations and signed computed code identities to
    the original resolver. Its actual successor state is used for the
    unmodified remainder of the written signature. -/
def withReader : Resolver B host :=
  { native with
    represented := fun state source =>
      ((read state source).map Checked.declaration).orElse (fun _ => native.represented state source)
    namedLine := fun state first last =>
      ((read state first).bind fun lower =>
        (read state last).map (Checked.line lower)).orElse (fun _ => native.namedLine state first last) }

abbrev resolver (inputs : Inputs native) : Resolver B host :=
  withReader native (fun state => find (inputs state))

variable (state : native.State site)

theorem read_decode {source : RawTerm} {checked : Checked host site source}
    (found : read state source = some checked) :
    readHead (withReader native read) state (.decode source) = some (.represented checked.declaration) := by
  simp only [readHead, withReader, found, Option.map_some, Option.orElse_some]

theorem read_line {first last : RawTerm} {lower : Checked host site first} {upper : Checked host site last}
    (ordinary : native.codeLine state first last = none)
    (firstAt : read state first = some lower) (lastAt : read state last = some upper) :
    readHead (withReader native read) state (.codeIdentity first last) = some (.namedCodeLine (lower.line upper)) := by
  simp only [readHead, withReader, ordinary, firstAt, lastAt, Option.bind_some, Option.map_some, Option.orElse_some]

theorem compile_decode {source : RawTerm} {checked : Checked host site source}
    (found : read state source = some checked) (rest : RawSignature) :
    let head := Head.represented checked.declaration
    compile (withReader native read) site state (.decode source :: rest) =
      (compile (withReader native read) head.bound (native.advance state head) rest).map
        (fun tail => ⟨tail.finalPrefix, tail.finalScope, tail.finalSite, .cons head tail.tape, tail.state⟩) :=
  compile_after_head (withReader native read) state (read_decode native read state found) rest

theorem compile_line {first last : RawTerm} {lower : Checked host site first} {upper : Checked host site last}
    (ordinary : native.codeLine state first last = none)
    (firstAt : read state first = some lower) (lastAt : read state last = some upper) (rest : RawSignature) :
    let head := Head.namedCodeLine (lower.line upper)
    compile (withReader native read) site state (.codeIdentity first last :: rest) =
      (compile (withReader native read) head.bound (native.advance state head) rest).map
        (fun tail => ⟨tail.finalPrefix, tail.finalScope, tail.finalSite, .cons head tail.tape, tail.state⟩) :=
  compile_after_head (withReader native read) state (read_line native read state ordinary firstAt lastAt) rest

variable (inputs : Inputs native)

theorem compile_single_decode (input : Input host site) (present : input ∈ inputs state) :
    (compile (resolver native inputs) site state [.decode input.written]).isSome := by
  obtain ⟨checked, found⟩ := Option.isSome_iff_exists.mp (find_present (inputs state) input present)
  rw [compile_decode native (fun state => find (inputs state)) state found []]
  rfl

theorem compile_single_line (lower upper : Input host site) (firstAt : lower ∈ inputs state)
    (lastAt : upper ∈ inputs state) (ordinary : native.codeLine state lower.written upper.written = none) :
    (compile (resolver native inputs) site state [.codeIdentity lower.written upper.written]).isSome := by
  obtain ⟨before, beforeAt⟩ := Option.isSome_iff_exists.mp (find_present (inputs state) lower firstAt)
  obtain ⟨after, afterAt⟩ := Option.isSome_iff_exists.mp (find_present (inputs state) upper lastAt)
  rw [compile_line native (fun state => find (inputs state)) state ordinary beforeAt afterAt []]
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeRawComputedJInstallation
