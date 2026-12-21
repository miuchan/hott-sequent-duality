import CubicalSignatureNativeCodeVertexEmptiness

namespace NatCubical.Glue.Sections.SignatureNativeExternalCodeRoofReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeRawTapeCompiler (Head Result readHead compile compile_after_head accepted)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativeReachedRoofCompilation (ReachedPlan compiledModel)
open SignatureNativeCodeVertexEmptiness (Certificate)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeRawMemberSlotIdentityCompiler
  (State ReadTables codeIn nativeReader openTables native_external_product_replays guardCertificate guardCertificate_product
    readNamedLine_replays named_code_identity_head legacy_product_line_unavailable)
open SignatureNativeAutomaticPointQueries (native choices)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Allowed : ∀ {target previous : Context.{u}}, Map target previous → Prop}
  (conversion : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
  (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

/-- A successful original code read together with its signed classifier
    data and vertex evidence at the actual reached model. -/
structure EmptyRead (table : ReadTables host site) (X : P.models.Obj) (source : RawTerm) where
  read : Read host site source
  selected : codeIn (nativeReader (choices B host) conversion external applications) table source = some read
  fibre : FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)
  signed : guardCertificate (choices B host) read = some fibre
  empty : Certificate read.tree X

/-- Opening a checked external product binder reuses the exact raw body
    read, assembles the original signed classifier data, and records the
    local argument vertices. This construction iterates over any finite
    external product spine, independently of the constituent domains. -/
def EmptyRead.product {table : ReadTables host site} {X : P.models.Obj} {token : Nat} {source : RawTerm}
    {domain : Fibrant.{u+1,u} scope.base} (lookup : host.external.type scope.base token = some domain)
    (allowed : Allowed domain.family.projection)
    (pointed : ∀ parameter : (site.input.space X).At 0,
      Nonempty (domain.family.fibre ((site.parameter.map X).apply parameter)))
    (body : EmptyRead conversion external applications (openTables conversion external applications table allowed) X source) :
    EmptyRead conversion external applications table X (.infinitaryProduct token source) where
  read := Read.product lookup body.read
  selected := native_external_product_replays (choices B host) conversion external applications table lookup allowed body.selected
  fibre := FibreCertificate.productOf lookup body.read.tree.evaluate body.fibre
    (SignatureNativePrefixExternalPiCertificates.productSupport lookup P body.read.tree.evaluate body.fibre.support)
  signed := guardCertificate_product (choices B host) lookup body.read body.signed
  empty := ⟨pointed, body.empty⟩

variable {state : State host site} {prior : Model P} {token : Nat} {source last : RawTerm}
  (lower : EmptyRead conversion external applications state.readTables prior.object (.infinitaryProduct token source))
  (upper : EmptyRead conversion external applications state.readTables prior.object last)

private theorem product_legacy_unavailable
    (low : Read host site (.infinitaryProduct token source)) (high : Read host site last) :
    (choices B host).line low high = none := by
  rcases low with ⟨tree, leaves⟩
  cases tree <;> rfl

/-- The two original code reads give precisely the declaration selected by
    the named branch, with the endpoint order preserved. -/
def checked : Checked host site (.infinitaryProduct token source) last :=
  ⟨lower.read, upper.read, lower.fibre, upper.fibre⟩

local notation "Driver" => native (B := B) conversion external applications identity

theorem selects : readHead Driver state (.codeIdentity (.infinitaryProduct token source) last) =
    some (.namedCodeLine (checked conversion external applications lower upper)) := by
  have missing := legacy_product_line_unavailable (choices B host) conversion external applications identity state
    (token := token) (body := source) (last := last) product_legacy_unavailable
  have named := readNamedLine_replays (choices B host) conversion external applications state
    lower.selected upper.selected lower.signed upper.signed
  exact SignatureNativeAutomaticPointQueries.keeps_code_identity conversion external applications identity state
    (named_code_identity_head (choices B host) conversion external applications identity state
      (fun _ _ equal => RawTerm.noConfusion equal.1) missing named)

def model : Model (checked conversion external applications lower upper).next :=
  SignatureNativeCodeVertexEmptiness.named (checked conversion external applications lower upper) prior lower.empty upper.empty

/-- The actual named step is usable at any position of a reached plan,
    with the compiler's exact advanced state and resulting roof model. -/
def plan {rest : RawSignature}
    (later : ReachedPlan Driver ((Driver).advance state (.namedCodeLine (checked conversion external applications lower upper)))
      (model conversion external applications lower upper) rest) :
    ReachedPlan Driver state prior (.codeIdentity (.infinitaryProduct token source) last :: rest) :=
  ReachedPlan.selected Driver (.namedCodeLine (checked conversion external applications lower upper))
    (selects conversion external applications identity lower upper) (model conversion external applications lower upper) later

include lower upper in
/-- Run the original compiler on the code identity. The check reaches
    exactly its own final lexical scope and all outgoing marked roof
    nerves of the returned model contract. -/
theorem compile_initial :
    ∃ result, compile Driver site state [.codeIdentity (.infinitaryProduct token source) last] = some result ∧
      checkSignature host scope [.codeIdentity (.infinitaryProduct token source) last] = some result.finalScope ∧
      Nonempty (Model result.finalPrefix) := by
  have found := selects conversion external applications identity lower upper
  have ready : (compile Driver site state [.codeIdentity (.infinitaryProduct token source) last]).isSome := by
    rw [compile_after_head Driver state found []]
    rfl
  obtain ⟨result, success⟩ := Option.isSome_iff_exists.mp ready
  exact ⟨result, success, accepted Driver result,
    ⟨compiledModel Driver success (plan conversion external applications identity lower upper (.finish _ _))⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeExternalCodeRoofReplay
