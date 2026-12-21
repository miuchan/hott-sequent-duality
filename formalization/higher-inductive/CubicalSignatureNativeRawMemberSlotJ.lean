import CubicalSignatureNativeRawMemberProof
import CubicalSignatureNativeRawScopedTermReader
import CubicalSignatureNativeRawMemberCarrierBridge

namespace NatCubical.Glue.Sections.SignatureNativeRawMemberSlotJ

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixResolvedMemberJCall (center)
open SignatureNativePrefixNativePullbackDisplays (meaning meaningPullback)
open SignatureNativePrefixMemberIdentitySemantics (evaluatedIdentity)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativeRawMemberSectionTransport (retagRead)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawMemberSlotIdentityCompiler (readMember)
open SignatureNativeRawMemberCarrierBridge (project project_index)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawMemberProof
  (CompactReader proofMotion selectedEndpoint reached nativeLine representedProof representedProof_replays)

universe u

noncomputable section
set_option maxHeartbeats 1600000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {raw domain : RawTerm}

abbrev MemberReader (host : Host.{u}) (site : Site P.paths scope) :=
  (source : RawTerm) → Option (MemberRead host site source)

section Alignment

variable {entry target : SignatureNativePrefixCodeLineModels.Endpoint site.input}
  {motion : Motions entry} (read : ValueRead motion host site raw)
  (atSite : read.index = Morphism.id site.input)
  (same : entry = target) {paths : Motions target} (samePaths : HEq motion paths)

/-- Transport an already stored section to exactly the same displayed
    endpoint and motion at the requested compact identity. -/
def alignSection : {value : ValueRead paths host site raw // value.index = Morphism.id site.input} :=
  let carried := retagRead same read atSite
  have exactPaths : (same ▸ motion) = paths := eq_of_heq ((eqRec_heq same motion).trans samePaths)
  exactPaths ▸ carried

theorem alignSection_lexical : (alignSection read atSite same samePaths).val.lexical = read.lexical := by
  cases same
  cases samePaths
  rfl

theorem alignSection_native : HEq (alignSection read atSite same samePaths).val.native read.native := by
  cases same
  cases samePaths
  rfl

end Alignment

section Read

variable {entry : SignatureNativePrefixCodeLineModels.Endpoint site.input} (paths : Motions entry)
  (stored : MemberRead host site raw)

/-- Reuse the original checked section only when its entire native
    geometry is that of the requested family. -/
def atGeometry : Option {value : ValueRead paths host site raw // value.index = Morphism.id site.input} := by
  classical
  exact if same : stored.type.endpoint = entry then
    if samePaths : HEq stored.paths paths then
      some (alignSection stored.sectionRead.value stored.sectionRead.sectionAt same samePaths)
    else none
  else none

theorem atGeometry_replays (same : stored.type.endpoint = entry) (samePaths : HEq stored.paths paths) :
    atGeometry paths stored = some (alignSection stored.sectionRead.value stored.sectionRead.sectionAt same samePaths) := by
  classical
  simp only [atGeometry, dite_eq_left same, dite_eq_left samePaths]

end Read

section Carrier

variable (type : CodeRead host site domain)

private abbrev family := meaning site type.code type.checked type.index type.agrees
private abbrev displayed := meaningPullback site type.code type.checked type.index type.agrees

variable (value : {value : ValueRead (displayed type).motion host site raw // value.index = Morphism.id site.input})

/-- Read the native carrier element of a stored value through the
    Cartesian projection of the interpreted domain. -/
def carrier : Member host site raw :=
  project (displayed type) ⟨value.val, value.property⟩

theorem carrier_index : (carrier type value).index = type.index :=
  project_index (displayed type) ⟨value.val, value.property⟩

variable (choices : Choices B host) (codes : CodeSlots host site) (members : Slots host site)

/-- Project the reached evaluator's complete section at the checked index. -/
def readCarrierWith (reads : MemberReader host site) (raw : RawTerm) :
    Option {value : Member host site raw // value.index = type.index} :=
  match reads raw with
  | none => none
  | some stored => (atGeometry (displayed type).motion stored).map fun value =>
    ⟨carrier type value, carrier_index type value⟩

abbrev readCarrier := readCarrierWith type (readMember choices codes members)

variable {stored : MemberRead host site raw} (found : readMember choices codes members raw = some stored)
  (same : stored.type.endpoint = (family type).endpoint) (samePaths : HEq stored.paths (displayed type).motion)

include found in
theorem readCarrier_replays :
    readCarrier type choices codes members raw =
      some ⟨carrier type (alignSection stored.sectionRead.value stored.sectionRead.sectionAt same samePaths),
        carrier_index type (alignSection stored.sectionRead.value stored.sectionRead.sectionAt same samePaths)⟩ := by
  simp only [readCarrier, readCarrierWith, found, atGeometry_replays _ _ same samePaths, Option.map_some]

end Carrier

section Compact

variable (choices : Choices B host) (codes : CodeSlots host site) (members : Slots host site)
  {first motive method last proof : RawTerm} (type : CodeRead host site domain)
  (source : Member host site last) (typed : source.index = type.index)

variable (start : Endpoint type first) (call : JRead host scope (center type start).start motive method last proof)

abbrev compactEndpoint := evaluatedIdentity (family type) (displayed type).motion
  (selectedEndpoint type start) (selectedEndpoint type (reached type start call source typed))

/-- Use a reached proof only at the exact compact identity and whole motion. -/
def proofReaderWith (reads : MemberReader host site) :
    CompactReader (first := first) (motive := motive) (method := method) (proof := proof) type source typed :=
  fun start call => match reads proof with
  | none => none
  | some stored => (atGeometry (proofMotion type start call source typed) stored).map Subtype.val

abbrev proofReader := proofReaderWith (first := first) (motive := motive) (method := method) (proof := proof) type source typed
  (readMember choices codes members)

variable {stored : MemberRead host site proof} (found : readMember choices codes members proof = some stored)
  (same : stored.type.endpoint = compactEndpoint type source typed start call)
  (samePaths : HEq stored.paths (proofMotion type start call source typed))

abbrev compactSection : {value : ValueRead (proofMotion type start call source typed) host site proof //
    value.index = Morphism.id site.input} :=
  alignSection stored.sectionRead.value stored.sectionRead.sectionAt same samePaths

include found in
/-- A successful lookup supplies the very same lexical read and full
    native section to the unchecked proof port. -/
theorem proofReader_replays :
    proofReader choices codes members type source typed start call =
      some (compactSection type source typed start call same samePaths).val ∧
    (compactSection type source typed start call same samePaths).val.lexical = stored.sectionRead.value.lexical ∧
    HEq (compactSection type source typed start call same samePaths).val.native stored.sectionRead.value.native := by
  constructor
  · simp only [proofReader, proofReaderWith, found, atGeometry_replays _ _ same samePaths, Option.map_some, compactSection]
  exact ⟨alignSection_lexical _ _ _ _, alignSection_native _ _ _ _⟩

/-- The ordinary native proof test accepts the whole relative line
    decoded from the looked-up compact section. -/
theorem compactSection_replays :
    SignatureNativeRawMemberElimination.readProof type start call
      (nativeLine type start call source typed (compactSection type source typed start call same samePaths).val) =
    some (representedProof type start call source typed (compactSection type source typed start call same samePaths).val
      (compactSection type source typed start call same samePaths).property) :=
  representedProof_replays type start call source typed _ _

end Compact

end
end NatCubical.Glue.Sections.SignatureNativeRawMemberSlotJ
