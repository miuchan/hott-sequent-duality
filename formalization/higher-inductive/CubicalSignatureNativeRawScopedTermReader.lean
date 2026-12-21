import CubicalSignatureNativeRawMemberSlotEnvironment
import CubicalSignatureNativeCodeSlotResolver
import CubicalSignatureNativeRawReflexivity
import CubicalSignatureNativeRawCapturedApplications
import CubicalSignatureNativeRawAutomaticDomains
import CubicalSignatureNativeFreshExternalUniverseTape
import CubicalSignatureNativeFreshPositiveUniverseTape
import CubicalSignatureNativeInstalledUniverseSpines
import CubicalSignatureNativeInstalledDecodedSpines
import CubicalSignatureNativeInstalledDecodedSpineCarrier
import CubicalSignatureNativeCodeJSpineReplay
import CubicalSignatureNativeRawGroundCodePaths
import CubicalSignatureNativeScopedBetaReader
import CubicalSignatureNativeMovingMemberBetaRead
import CubicalSignatureNativeRetainedCodeLineCertificates

namespace NatCubical.Glue.Sections.SignatureNativeRawMemberSlotIdentityCompiler

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativeRawMemberSectionTransport (retagRead)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember)
open SignatureNativeRawCapturedApplications (positive)
open SignatureNativeFreshExternalUniverseTape (ExternalFunctions CertifiedRead)
open SignatureNativeFreshPositiveUniverseTape (Functions)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

section Member

variable {written domain : RawTerm} (old : MemberRead host site written) (code : Read host site domain)

private def align
    (same : old.type.endpoint = code.tree.evaluate.endpoint)
    (paths : HEq old.paths (code.tree.motions code.leaves)) :
    SectionRead code.tree.evaluate (code.tree.motions code.leaves) written := by
  let carried := retagRead same old.sectionRead.value old.sectionRead.sectionAt
  have exactPaths : (same ▸ old.paths) = code.tree.motions code.leaves :=
    eq_of_heq ((eqRec_heq same old.paths).trans paths)
  let result : {value : ValueRead (code.tree.motions code.leaves) host site written //
      value.index = Morphism.id site.input} := exactPaths ▸ carried
  exact ⟨result.val, result.property⟩

private def atCode (code : Read host site domain)
    (old : MemberRead host site written) : Option (SectionRead code.tree.evaluate (code.tree.motions code.leaves) written) := by
  classical
  exact if same : old.type.endpoint = code.tree.evaluate.endpoint then
    if paths : HEq old.paths (code.tree.motions code.leaves) then some (align old code same paths) else none
  else none

abbrev atNativeCode := @atCode

/-- A retained member is read at the requested actual native family
    when its full section geometry agrees. The slot is the original
    de Bruijn position used by the raw term. -/
def lookup (slots : Slots host site) (code : Read host site domain) :
    (source : RawTerm) → Option (SectionRead code.tree.evaluate (code.tree.motions code.leaves) source)
  | .variable slot => (slots.memberAt slot).bind (atCode code)
  | _ => none

theorem lookup_replays (slots : Slots host site) (code : Read host site domain) {slot : Nat}
    {found : MemberRead host site (.variable slot)} (stored : slots.memberAt slot = some found)
    (same : found.type.endpoint = code.tree.evaluate.endpoint)
    (paths : HEq found.paths (code.tree.motions code.leaves)) :
    lookup slots code (.variable slot) = some (align found code same paths) := by
  classical
  simp only [lookup, stored, Option.bind_some, atCode, dite_eq_left same, dite_eq_left paths]

end Member

variable (choices : Choices B host) (codeSlots : CodeSlots host site) (memberSlots : Slots host site)

/-- Open the stored members at the actual site of an external binder. -/
abbrev ExternalOpening (host : Host.{u}) (P : Prefix B) :=
  ∀ {scope : Scope.{u}} {site : Site P.paths scope} (domain : Fibrant.{u+1,u} scope.base),
    Slots host site → ExternalFunctions host site → Functions host site →
    Option (Slots host (site.externalBinder domain) × ExternalFunctions host (site.externalBinder domain) ×
      Functions host (site.externalBinder domain))

/-- Positive applications read their argument in the exact pair of current
    code and member tables, including under an opened external product. -/
abbrev ScopedOperands (B : Context.{u}) (host : Host.{u}) :=
  ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope},
    CodeSlots host site → Slots host site → (source : RawTerm) → Option (Member host site source)

/-- Resolve a member using the code and member tables of the current scope. -/
abbrev ScopedMembers (B : Context.{u}) (host : Host.{u}) :=
  ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope},
    CodeSlots host site → Slots host site → (source : RawTerm) → Option (MemberRead host site source)

abbrev ScopedMemberCalls (B : Context.{u}) (host : Host.{u}) :=
  ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope},
    CodeSlots host site → Slots host site → ((child : RawTerm) → Option (MemberRead host site child)) →
    (source : RawTerm) → Option (MemberRead host site source)

abbrev noOperands : ScopedOperands B host := fun _ _ _ => none

def reflectedRead {domain point : RawTerm} (code : Read host site domain)
    (center : SelectedMember code.tree.evaluate (code.tree.motions code.leaves) point) :
    MemberRead host site (.memberRefl domain point) :=
  let actual := SignatureNativeRawReflexivity.output code.tree.evaluate (code.tree.motions code.leaves) center
  ⟨.memberIdentity domain point point, actual.tree.evaluate, actual.tree.motions actual.leaves,
    SignatureNativeRawReflexivity.interpreted code.tree.evaluate (code.tree.motions code.leaves) center⟩

abbrev UniverseSpines := @SignatureNativeInstalledUniverseSpines.Functions
abbrev DecodedSpines := @SignatureNativeInstalledDecodedSpines.Functions
abbrev CodePathSpines := @SignatureNativeInstalledCodePathSpines.Functions

/-- Typed reads that travel together through the actual native scope. -/
structure ReadTables (host : Host.{u}) (site : Site P.paths scope) where
  codes : CodeSlots host site
  members : Slots host site
  functions : ExternalFunctions host site
  positives : Functions host site
  spines : UniverseSpines host site
  supported : Option (SupportedSlots codes)
  decodedSpines : DecodedSpines host site
  codePathSpines : CodePathSpines host site

abbrev ReadTables.legacy (codes : CodeSlots host site) (members : Slots host site)
    (functions : ExternalFunctions host site) (positives : Functions host site) : ReadTables host site :=
  ⟨codes, members, functions, positives, SignatureNativeInstalledUniverseSpines.Functions.empty host site, none,
    SignatureNativeInstalledDecodedSpines.Functions.empty host site, SignatureNativeInstalledCodePathSpines.Functions.empty host site⟩

structure ScopedReader (host : Host.{u}) (P : Prefix B) where
  choices : Choices B host
  external : ∀ {scope : Scope.{u}} {site : Site P.paths scope} (domain : Fibrant.{u+1,u} scope.base),
    ReadTables host site → Option (ReadTables host (site.externalBinder domain))
  operands : ScopedOperands B host
  members : ScopedMemberCalls B host
  codeMember : ∀ {scope : Scope.{u}} {site : Site P.paths scope} {start motive method endpoint proof : RawTerm},
    ReadTables host site → SignatureNativePrefixCodeJSource.Elimination host scope start motive method endpoint proof →
    Option (MemberRead host site (.codeJ start motive method endpoint proof))
  computed : ∀ {scope : Scope.{u}} {site : Site P.paths scope},
    ReadTables host site → (source : RawTerm) → Option (Read host site source)

abbrev ScopedReader.legacy (choices : Choices B host) (openExternal : ExternalOpening host P)
    (operands : ScopedOperands B host) : ScopedReader host P where
  choices := choices
  external := fun domain table =>
    (openExternal domain table.members table.functions table.positives).map fun reached =>
      ReadTables.legacy (table.codes.external domain) reached.1 reached.2.1 reached.2.2
  operands := operands
  members := fun _ _ _ _ => none
  codeMember := fun _ _ => none
  computed := fun _ _ => none

private abbrev SpineOperands := @SignatureNativeInstalledUniverseSpines.Operands

def readCodeJWithSpine (table : ReadTables host site) (operands : SpineOperands host site)
    (start motive method endpoint proof : RawTerm) :
    Option (SignatureNativePrefixCodeJSource.Elimination host scope start motive method endpoint proof) :=
  (SignatureNativeRawGroundCodePaths.readShared table.codePathSpines operands proof).bind fun path =>
    SignatureNativeCodeJSpineReplay.read path start motive method endpoint

private def resultNames (table : ReadTables host site) : SignatureNativeInstalledDecodedSpines.ResultNames host scope :=
  SignatureNativeInstalledDecodedSpines.namesFrom host scope <|
    (List.range scope.locals.length).flatMap fun address =>
      .variable address :: ((table.members.memberAt address).map MemberRead.typeSource).toList

def readScopedBeta (table : ReadTables host site) (source : RawTerm) : Option (MemberRead host site source) :=
  SignatureNativeScopedBetaReader.read
    (SignatureNativeScopedBetaReader.namesWithBeta host scope source (resultNames table)) source

def readScopedMovingCodeBeta (choices : Choices B host) (table : ReadTables host site)
    {start motive method : RawTerm} (methodRead : MemberRead host site method) :
    Option (MemberRead host site (.codeBeta start motive method)) :=
  let names := SignatureNativeScopedBetaReader.namesWithBeta host scope (.codeBeta start motive method) (resultNames table)
  SignatureNativeScopedBetaReader.readMovingFromSlots choices table.codes names methodRead

def readScopedMovingMemberBeta (choices : Choices B host) (table : ReadTables host site)
    {domain point motive method : RawTerm} (type : Read host site domain) (first : MemberRead host site point)
    (methodRead : MemberRead host site method) : Option (MemberRead host site (.memberBeta domain point motive method)) :=
  let names := SignatureNativeScopedBetaReader.namesWithBeta host scope
    (.memberBeta domain point motive method) (resultNames table)
  SignatureNativeMovingMemberBetaRead.readFromSlots choices table.codes type first methodRead names

private def readDecoded (table : ReadTables host site) (arguments : SpineOperands host site)
    (source : RawTerm) : Option (MemberRead host site source) :=
  (table.decodedSpines.readStrictWith arguments (resultNames table) source).orElse fun _ =>
    table.decodedSpines.readWith arguments (resultNames table) source

/-- An expected written type can name the decoded application directly,
    even when the caller has no lexical slot for that type. -/
def sectionFrom (table : ReadTables host site) {annotation source : RawTerm} (expected : Read host site annotation)
    (candidate : Option (MemberRead host site source)) (arguments : SpineOperands host site) :
    Option (SectionRead expected.tree.evaluate (expected.tree.motions expected.leaves) source) :=
  (candidate.bind (atCode expected)).orElse fun _ =>
    let named := SignatureNativeInstalledDecodedSpines.nameAt host scope annotation
    ((table.decodedSpines.readStrictWith arguments named source).bind (atCode expected)).orElse fun _ =>
      ((table.decodedSpines.readWith arguments named source).bind (atCode expected)).orElse fun _ =>
        (SignatureNativeScopedBetaReader.read named source).bind (atCode expected)

/-- Record the actual section read at one original argument position. -/
private def insertOperand {source : RawTerm} (value : Option (MemberRead host site source))
    (prior : SpineOperands host site) : SpineOperands host site := by
  classical
  exact fun raw => if same : source = raw then (same ▸ value).orElse (fun _ => prior raw) else prior raw

private def callOperands {first method last proof : RawTerm}
    (atFirst : Option (MemberRead host site first)) (atMethod : Option (MemberRead host site method))
    (atLast : Option (MemberRead host site last)) (atProof : Option (MemberRead host site proof)) : SpineOperands host site :=
  insertOperand atFirst (insertOperand atMethod (insertOperand atLast (insertOperand atProof (fun _ => none))))

variable (reader : ScopedReader host P)

mutual

/-- Read nested identity codes using the ordinary source conversions and
    the actual retained members at each opened lexical site. -/
def codeIn : {scope : Scope.{u}} → {site : Site P.paths scope} →
    ReadTables host site → (source : RawTerm) → Option (Read host site source)
  | _, _, table, .memberIdentity domain first last =>
    match codeIn table domain with
    | none => none
    | some code =>
      match sectionFrom table code (memberIn table first).down (spineOperands table first).down,
          sectionFrom table code (memberIn table last).down (spineOperands table last).down with
      | some a, some b => SignatureNativeRawMemberIdentity.readFrom code.tree.evaluate (code.tree.motions code.leaves) a b
      | _, _ => none
  | current, _, table, .infinitaryProduct token body =>
    let opened := (host.external.type current.base token).attach.bind fun domain =>
      (reader.external domain.val table).bind fun reached =>
        (codeIn reached body).map (Read.product domain.property)
    opened.orElse (fun _ => reader.choices.read table.codes (.infinitaryProduct token body))
  | _, _, table, .positiveApply function argument =>
    let value := (memberIn table argument).down
    let packet := value.bind (fun operand => table.positives.readSection operand function)
    (packet.map CertifiedRead.read).orElse fun _ =>
      ((table.spines.readWith (insertOperand value (spineOperands table function).down)
        (.positiveApply function argument)).map CertifiedRead.read).orElse fun _ =>
        (reader.computed table (.positiveApply function argument)).orElse fun _ =>
          ((reader.operands table.codes table.members argument).bind fun operand => positive operand table.codes function).orElse
            (fun _ => reader.choices.read table.codes (.positiveApply function argument))
  | _, _, table, .externalApply function token =>
    (table.functions.read (.externalApply function token)).orElse fun _ =>
      ((table.spines.readWith (spineOperands table function).down (.externalApply function token)).map CertifiedRead.read).orElse
        (fun _ => reader.choices.read table.codes (.externalApply function token))
  | _, _, table, other => reader.choices.read table.codes other
termination_by structural _ _ _ source => source

/-- Read variables from the actual member table. The selected reflexive
    term is built by the original full native relative path computation. -/
def memberIn : {scope : Scope.{u}} → {site : Site P.paths scope} →
    ReadTables host site → (source : RawTerm) → ULift.{u+3} (Option (MemberRead host site source))
  | _, _, table, .variable slot => ⟨table.members.memberAt slot⟩
  | _, _, table, .memberRefl domain point => ⟨
    match codeIn table domain with
    | none => none
    | some code =>
      match sectionFrom table code (memberIn table point).down (spineOperands table point).down with
      | none => none
      | some checked =>
        match checked.select with
        | none => none
        | some center => some (reflectedRead code center)⟩
  | _, _, table, .positiveApply function argument =>
    let source := RawTerm.positiveApply function argument
    let operands := insertOperand (memberIn table argument).down (spineOperands table function).down
    ⟨(readDecoded table operands source).orElse fun _ =>
      reader.members table.codes table.members operands source⟩
  | _, _, table, .externalApply function token =>
    let source := RawTerm.externalApply function token
    let operands := (spineOperands table function).down
    ⟨(readDecoded table operands source).orElse fun _ =>
      reader.members table.codes table.members operands source⟩
  | _, _, table, .memberJ domain first motive method last proof =>
    ⟨reader.members table.codes table.members
      (callOperands (memberIn table first).down (memberIn table method).down (memberIn table last).down (memberIn table proof).down)
      (.memberJ domain first motive method last proof)⟩
  | _, _, table, .codeJ first motive method last proof =>
    let selected := readCodeJWithSpine table (spineOperands table proof).down first motive method last proof
    ⟨(selected.bind (reader.codeMember table)).orElse fun _ =>
      reader.members table.codes table.members
        (callOperands (memberIn table first).down (memberIn table method).down (memberIn table last).down (memberIn table proof).down)
        (.codeJ first motive method last proof)⟩
  | _, _, table, .memberBeta domain point motive method =>
    let source := RawTerm.memberBeta domain point motive method
    ⟨(reader.members table.codes table.members (fun _ => none) source).orElse fun _ =>
      (readScopedBeta table source).orElse fun _ =>
        (codeIn table domain).bind fun type =>
          (memberIn table point).down.bind fun first =>
            (memberIn table method).down.bind (readScopedMovingMemberBeta reader.choices table type first)⟩
  | _, _, table, .codeBeta start motive method =>
    let source := RawTerm.codeBeta start motive method
    ⟨(reader.members table.codes table.members (fun _ => none) source).orElse fun _ =>
      (readScopedBeta table source).orElse fun _ =>
        (memberIn table method).down.bind (readScopedMovingCodeBeta reader.choices table)⟩
  | _, _, table, other => ⟨reader.members table.codes table.members (fun _ => none) other⟩
termination_by structural _ _ _ source => source

/-- Read only the arguments on the original function spine. Each
    recursive call is on an immediate source subterm. -/
def spineOperands : {scope : Scope.{u}} → {site : Site P.paths scope} →
    ReadTables host site → RawTerm → ULift.{u+3} (SpineOperands host site)
  | _, _, table, .positiveApply function argument =>
    ⟨insertOperand (memberIn table argument).down (spineOperands table function).down⟩
  | _, _, table, .externalApply function _ => spineOperands table function
  | _, _, _, _ => ⟨fun _ => none⟩
termination_by structural _ _ _ source => source

end

/-- Recover the certificate from exactly the same written argument reads. -/
def spinePacket (table : ReadTables host site) (source : RawTerm) : Option (CertifiedRead host site source) :=
  table.spines.readWith (spineOperands reader table source).down source

def decodedSpineRead (table : ReadTables host site) (source : RawTerm) : Option (MemberRead host site source) :=
  readDecoded table (spineOperands reader table source).down source

def sectionIn (table : ReadTables host site) {annotation : RawTerm} (expected : Read host site annotation)
    (source : RawTerm) : Option (SectionRead expected.tree.evaluate (expected.tree.motions expected.leaves) source) :=
  sectionFrom table expected (memberIn reader table source).down (spineOperands reader table source).down

section Scoped

variable (openExternal : ExternalOpening host P) (operands : ScopedOperands B host) (functions : ExternalFunctions host site)
  (positives : Functions host site)

abbrev scopedCode (codes : CodeSlots host site) (members : Slots host site) (functions : ExternalFunctions host site)
    (positives : Functions host site) (source : RawTerm) :=
  codeIn (ScopedReader.legacy choices openExternal operands) (ReadTables.legacy codes members functions positives) source

abbrev scopedMember (codes : CodeSlots host site) (members : Slots host site) (functions : ExternalFunctions host site)
    (positives : Functions host site) (source : RawTerm) :=
  memberIn (ScopedReader.legacy choices openExternal operands) (ReadTables.legacy codes members functions positives) source

theorem scoped_identity_replays {domain first last : RawTerm} {code : Read host site domain}
    (domainRead : scopedCode choices openExternal operands codeSlots memberSlots functions positives domain = some code)
    {a : SectionRead code.tree.evaluate (code.tree.motions code.leaves) first}
    {b : SectionRead code.tree.evaluate (code.tree.motions code.leaves) last}
    (firstRead : (scopedMember choices openExternal operands codeSlots memberSlots functions positives first).down.bind (atCode code) = some a)
    (lastRead : (scopedMember choices openExternal operands codeSlots memberSlots functions positives last).down.bind (atCode code) = some b) :
    scopedCode choices openExternal operands codeSlots memberSlots functions positives (.memberIdentity domain first last) =
      SignatureNativeRawMemberIdentity.readFrom code.tree.evaluate (code.tree.motions code.leaves) a b := by
  simp only [scopedCode, codeIn, domainRead, sectionFrom, firstRead, lastRead, Option.orElse_some]

theorem scoped_positive_replays {function argument : RawTerm}
    {operand : Member host site argument} {output : Read host site (.positiveApply function argument)}
    (noInstalled : ((scopedMember choices openExternal operands codeSlots memberSlots functions positives argument).down.bind
      (fun operand => positives.readSection operand function)) = none)
    (operandRead : operands codeSlots memberSlots argument = some operand)
    (application : positive operand codeSlots function = some output) :
    scopedCode choices openExternal operands codeSlots memberSlots functions positives (.positiveApply function argument) = some output := by
  simp only [scopedCode, codeIn, noInstalled, SignatureNativeInstalledUniverseSpines.Functions.readWith_empty,
    Option.map_none, Option.orElse_none, operandRead, Option.bind_some, application, Option.orElse_some]

/-- The reflexive term and its independent type read agree after any
    sequence of supported external or positive applications in the domain. -/
theorem scoped_reflexive_pair {domain point : RawTerm} {code : Read host site domain}
    (domainRead : scopedCode choices openExternal operands codeSlots memberSlots functions positives domain = some code)
    {member : SectionRead code.tree.evaluate (code.tree.motions code.leaves) point}
    (pointRead : (scopedMember choices openExternal operands codeSlots memberSlots functions positives point).down.bind (atCode code) = some member)
    {center : SelectedMember code.tree.evaluate (code.tree.motions code.leaves) point}
    (converted : member.select = some center) :
    ∃ (value : MemberRead host site (.memberRefl domain point))
      (shape : Read host site (.memberIdentity domain point point)),
      (scopedMember choices openExternal operands codeSlots memberSlots functions positives (.memberRefl domain point)).down = some value ∧
      scopedCode choices openExternal operands codeSlots memberSlots functions positives (.memberIdentity domain point point) = some shape ∧
      HEq value.type shape.tree.evaluate ∧ HEq value.paths (shape.tree.motions shape.leaves) := by
  simp only [scopedMember, memberIn, scopedCode, codeIn, domainRead, sectionFrom, pointRead, converted,
    Option.orElse_some, SignatureNativeRawMemberIdentity.readFrom]
  exact ⟨_, _, rfl, rfl, HEq.rfl, HEq.rfl⟩

end Scoped

abbrev noOpening : ExternalOpening host P := fun _ _ _ _ => none

abbrev readCode (source : RawTerm) : Option (Read host site source) :=
  scopedCode choices noOpening noOperands codeSlots memberSlots (ExternalFunctions.empty host site) (Functions.empty host site) source

abbrev readMemberCore (source : RawTerm) :=
  scopedMember choices noOpening noOperands codeSlots memberSlots (ExternalFunctions.empty host site) (Functions.empty host site) source

abbrev readMember (source : RawTerm) : Option (MemberRead host site source) :=
  (readMemberCore choices codeSlots memberSlots source).down

/-- Recover a native operand from the current member and index syntax. -/
abbrev nativeOperands : ScopedOperands B host :=
  fun _ members => SignatureNativeRawAutomaticDomains.automaticVariable members

end
end NatCubical.Glue.Sections.SignatureNativeRawMemberSlotIdentityCompiler
