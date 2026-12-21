import CubicalSignatureNativeAutomaticPointQueries
import CubicalSignatureNativeHeadRoofAdmission
import CubicalSignatureNativeRawGroundCodePaths
import CubicalSignatureNativeResolvedCodePathTransport

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature checkSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head Tape Result compile compile_after_head readHead)
open SignatureNativeRawMemberSlotIdentityCompiler (State resolver)
open SignatureNativeAutomaticPointQueries
  (choices native computedNamedLine localizedOperand localizedLine resolved_code_identity_head readResolvedCodeJAtState)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeHeadRoofAdmission (Admission Admitted compile_admitted)
open SignatureNativeRawRoofInitiality (Model)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))
  (state : State host site) {first last : RawTerm}

local notation "Driver" => native (B := B) converts external applications identity
local notation "Ordinary" => resolver (choices B host) converts external applications identity

/-- The default compiler selects exactly the two original localized
    reads, in their written order, after its strict branches miss. -/
theorem selects
    (ordinary : (Ordinary).codeLine state first last = none)
    (named : (Ordinary).namedLine state first last = none)
    (computed : computedNamedLine converts external applications identity state first last = none)
    {lower : Checked host site first} {upper : Checked host site last}
    (firstAt : localizedOperand converts external applications identity state first = some lower)
    (lastAt : localizedOperand converts external applications identity state last = some upper) :
    readHead Driver state (.codeIdentity first last) = some (.resolvedCodeLine lower upper) := by
  apply resolved_code_identity_head converts external applications identity state ordinary named computed
  simp only [localizedLine, firstAt, lastAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- Continuation takes place at the actual jointly resolved line head
    and uses the compiler's ordinary advanced state. -/
theorem replays_tail
    (ordinary : (Ordinary).codeLine state first last = none)
    (named : (Ordinary).namedLine state first last = none)
    (computed : computedNamedLine converts external applications identity state first last = none)
    {lower : Checked host site first} {upper : Checked host site last}
    (firstAt : localizedOperand converts external applications identity state first = some lower)
    (lastAt : localizedOperand converts external applications identity state last = some upper)
    (tail : RawSignature) :
    let head : Head host site (.codeIdentity first last) := .resolvedCodeLine lower upper
    compile Driver site state (.codeIdentity first last :: tail) =
      (compile Driver head.bound ((Driver).advance state head) tail).map fun result =>
        ⟨result.finalPrefix, result.finalScope, result.finalSite, .cons head result.tape, result.state⟩ :=
  compile_after_head Driver state (selects converts external applications identity state ordinary named computed firstAt lastAt) tail

/-- The state actually produced by the default compiler supplies the freshly bound proof to a later checked J. -/
theorem subsequent_j_reads {start motive method endpoint : RawTerm}
    (lower : Checked host site first) (upper : Checked host site last)
    {checked : SignatureNativePrefixCodeJSource.Elimination host
      (scope.bind (SignatureNativeResolvedCodeIdentityInstallation.header lower upper).type)
      start motive method endpoint (.variable 0)}
    (accepted : SignatureNativePrefixCodeJSource.readCodeJ host _ start motive method endpoint (.variable 0) = some checked) :
    let head : Head host site (.codeIdentity first last) := .resolvedCodeLine lower upper
    (readResolvedCodeJAtState ((Driver).advance state head) start motive method endpoint (.variable 0)).isSome := by
  change (SignatureNativeResolvedCodePathReader.readCall
    (SignatureNativeRawGroundCodePaths.advanceShared state.codePathSpines (.resolvedCodeLine lower upper))
    start motive method endpoint (.variable 0)).isSome
  rw [SignatureNativeResolvedCodePathReader.readCall_fresh state.codePathSpines lower upper accepted]
  rfl

/-- The final native state reads an older localized proof at its shifted address after any checked suffix. -/
theorem shifted_proof_reads {Q : Prefix B} {last : Scope.{u}} {finish : Site Q.paths last} {written : RawSignature}
    (tape : Tape host site written finish) {address : Nat}
    (packet : SignatureNativeResolvedCodePathReader.Read host site (.variable address))
    (stored : state.codePathSpines.resolvedAt address = some packet.entry) :
    let final := tape.finalState Driver state
    ∃ proof : SignatureNativeResolvedCodePathReader.Read host finish (.variable (address + written.length)),
      SignatureNativeResolvedCodePathReader.read final.codePathSpines (.variable (address + written.length)) = some proof := by
  induction tape generalizing address with
  | nil _ =>
    exact ⟨packet, SignatureNativeResolvedCodePathReader.read_replays _ stored packet.lexical packet.observes⟩
  | @cons _ _ _ _ _ _ _ suffix head _ ih =>
    obtain ⟨later, entry, _⟩ := SignatureNativeResolvedCodePathTransport.read_advance state.codePathSpines head stored
    have nextStored : ((Driver).advance state head).codePathSpines.resolvedAt (address + 1) = some later.entry := by
      change (SignatureNativeRawGroundCodePaths.advanceShared state.codePathSpines head).resolvedAt (address + 1) = _
      rw [SignatureNativeRawGroundCodePaths.advanceShared_resolved_older, stored, entry]
      rfl
    have shifted : address + (suffix.length + 1) = (address + 1) + suffix.length :=
      (Nat.add_assoc address suffix.length 1).symm.trans (Nat.add_right_comm address suffix.length 1)
    rw [List.length_cons, shifted]
    exact ih ((Driver).advance state head) later nextStored

/-- After an arbitrary checked suffix, the native J reader accepts the retained proof
    whenever the original lexical checker accepts the call at the shifted address. -/
theorem subsequent_j_reads_after_tape {first last : RawTerm} (lower : Checked host site first)
    (upper : Checked host site last) {Q : Prefix B} {reached : Scope.{u}} {finish : Site Q.paths reached}
    {written : RawSignature} (tape : Tape host (Head.resolvedCodeLine lower upper).bound written finish)
    {start motive method endpoint : RawTerm}
    {checked : SignatureNativePrefixCodeJSource.Elimination host reached start motive method endpoint
      (.variable written.length)}
    (accepted : SignatureNativePrefixCodeJSource.readCodeJ host reached start motive method endpoint
      (.variable written.length) = some checked) :
    let final := tape.finalState Driver ((Driver).advance state (.resolvedCodeLine lower upper))
    (readResolvedCodeJAtState final start motive method endpoint (.variable written.length)).isSome := by
  let packet : SignatureNativeResolvedCodePathReader.Read host (Head.resolvedCodeLine lower upper).bound (.variable 0) :=
    ⟨SignatureNativeInstalledCodePathSpines.ResolvedEntry.install lower upper,
      SignatureNativeRawGroundCodePaths.resolvedFresh lower upper,
      SignatureNativeResolvedCodePathReader.fresh_observes lower upper⟩
  obtain ⟨path, reads⟩ := shifted_proof_reads converts external applications identity
    ((Driver).advance state (.resolvedCodeLine lower upper)) tape packet
    (SignatureNativeRawGroundCodePaths.advanceShared_resolved state.codePathSpines lower upper)
  have available : (SignatureNativeResolvedCodePathReader.read
      (tape.finalState Driver ((Driver).advance state (.resolvedCodeLine lower upper))).codePathSpines
      (.variable written.length)).isSome := by
    have original : (SignatureNativeResolvedCodePathReader.read
        (tape.finalState Driver ((Driver).advance state (.resolvedCodeLine lower upper))).codePathSpines
        (.variable (0 + written.length))).isSome = true := congrArg Option.isSome reads
    rw [Nat.zero_add] at original
    exact original
  obtain ⟨selected, readsAt⟩ := Option.isSome_iff_exists.mp available
  dsimp only
  unfold readResolvedCodeJAtState SignatureNativeResolvedCodePathReader.readCall
  simp only [accepted, readsAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]

/-- The original identity and universe declarations have their exact
    final lexical scope and an actual roof-initial model whenever the
    installed resolved head meets its original admission conditions. -/
theorem compiles_initial
    (ordinary : (Ordinary).codeLine state first last = none)
    (named : (Ordinary).namedLine state first last = none)
    (computed : computedNamedLine converts external applications identity state first last = none)
    {lower : Checked host site first} {upper : Checked host site last}
    (firstAt : localizedOperand converts external applications identity state first = some lower)
    (lastAt : localizedOperand converts external applications identity state last = some upper)
    (prior : Model P) (ready : Admission prior.object (Head.resolvedCodeLine lower upper)) :
    ∃ result, compile Driver site state [.codeIdentity first last, .typeUniverse] = some result ∧
      checkSignature host scope [.codeIdentity first last, .typeUniverse] = some result.finalScope ∧
      ∃ final : Model result.finalPrefix,
        result.tape.replay.restriction.functor.obj final.object = prior.object := by
  let head : Head host site (.codeIdentity first last) := .resolvedCodeLine lower upper
  let sort : Head host head.bound .typeUniverse := .universe
  let tape := Tape.cons head (.cons sort (.nil sort.bound))
  have accepted : tape.Fits Driver state :=
    ⟨selects converts external applications identity state ordinary named computed firstAt lastAt, rfl, trivial⟩
  have models : Admitted host tape prior := .cons ready (.cons PUnit.unit (.nil _))
  obtain ⟨result, replay, _, checked, model⟩ := compile_admitted (resolver := Driver) tape state accepted models
  exact ⟨result, replay, checked, model⟩

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityReplay
