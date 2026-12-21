import CubicalSignatureNativeRawScopedTermReader
import CubicalSignatureNativeRawMemberSlotEnvironment
import CubicalSignatureNativeRetainedSlotCertificates
import CubicalSignatureNativeCodeSlotResolver
import CubicalSignatureNativeRawReflexivity
import CubicalSignatureNativeSupportedCodeLineResolver
import CubicalSignatureNativeRawCapturedApplications
import CubicalSignatureNativeRawAutomaticDomains
import CubicalSignatureNativeFreshExternalCertificateAncestry
import CubicalSignatureNativeGuardFibreCertificates
import CubicalSignatureNativePrefixExternalPiCertificates
import CubicalSignatureNativeScopedGuardCertificates
import CubicalSignatureNativeRawComputedJRetained
import CubicalSignatureNativeRawDependentMemberJOperands

namespace NatCubical.Glue.Sections.SignatureNativeRawMemberSlotIdentityCompiler

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativeRawTapeCompiler (Resolver Head Tape Result Represented RepresentedLine readHead compile compile_exact compile_after_head)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativeRawMemberSectionTransport (retagRead)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativePrefixDecodedDeclarationCertificates (Requirements synthesize)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember meaning)
open SignatureNativePrefixMemberIdentityPathNames (meaningPaths)
open SignatureNativeRetainedSlotCertificates (identityAt)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)
open SignatureNativeRawCapturedApplications (Operands positive)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativeFreshExternalUniverseTape (ExternalFunctions CertifiedExternalFunctions CertifiedRead)
open SignatureNativeFreshPositiveUniverseTape (Functions)
open SignatureNativeInstalledUniverseSpines (Operand)
open SignatureNativeGuardFibreCertificates (FibreCertificate derive)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

variable (choices : Choices B host) (codeSlots : CodeSlots host site) (memberSlots : Slots host site)

/-- Discharge product certificates by recursing into the checked body.
    Existing certificates remain available at primitive scope reads. -/
def guardCertificate {source : RawTerm} (read : Read host site source) :
    Option (FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)) :=
  derive (fun {atPrefix _ _ _ _ _} selected body => SignatureNativePrefixExternalPiCertificates.productSupport selected atPrefix body)
    (fun read => (choices.requirements read).map (synthesize read.tree read.leaves)) read.tree read.leaves

theorem guardCertificate_product {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {body : RawTerm}
    (selected : host.external.type scope.base token = some domain)
    (read : Read host (site.externalBinder domain) body)
    {cert : FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)}
    (checked : guardCertificate choices read = some cert) :
    guardCertificate choices (Read.product selected read) = some (FibreCertificate.productOf selected read.tree.evaluate cert
      (SignatureNativePrefixExternalPiCertificates.productSupport selected P read.tree.evaluate cert.support)) := by
  exact congrArg (Option.map fun prior => FibreCertificate.productOf selected read.tree.evaluate prior
    (SignatureNativePrefixExternalPiCertificates.productSupport selected P read.tree.evaluate prior.support)) checked

theorem read_refl {domain point : RawTerm} {code : Read host site domain}
    (domainRead : readCode choices codeSlots memberSlots domain = some code)
    {member : SectionRead code.tree.evaluate (code.tree.motions code.leaves) point}
    (pointRead : (readMember choices codeSlots memberSlots point).bind (atNativeCode code) = some member)
    {center : SelectedMember code.tree.evaluate (code.tree.motions code.leaves) point}
    (converted : member.select = some center) :
    ∃ value, readMember choices codeSlots memberSlots (.memberRefl domain point) = some value ∧
      value.typeSource = .memberIdentity domain point point := by
  change (readMemberCore choices codeSlots memberSlots point).down.bind (atNativeCode code) = some member at pointRead
  simp only [readMember, readMemberCore, scopedMember, memberIn, domainRead, sectionFrom, pointRead, Option.orElse_some, converted]
  exact ⟨_, rfl, rfl⟩

/-- The reflexive member and its independently written identity type
    have the same complete native read, including the path operations. -/
theorem reflexive_pair {domain point : RawTerm} {code : Read host site domain}
    (domainRead : readCode choices codeSlots memberSlots domain = some code)
    {member : SectionRead code.tree.evaluate (code.tree.motions code.leaves) point}
    (pointRead : (readMember choices codeSlots memberSlots point).bind (atNativeCode code) = some member)
    {center : SelectedMember code.tree.evaluate (code.tree.motions code.leaves) point}
    (converted : member.select = some center) :
    ∃ (value : MemberRead host site (.memberRefl domain point))
      (shape : Read host site (.memberIdentity domain point point)),
      readMember choices codeSlots memberSlots (.memberRefl domain point) = some value ∧
      readCode choices codeSlots memberSlots (.memberIdentity domain point point) = some shape ∧
      HEq value.type shape.tree.evaluate ∧ HEq value.paths (shape.tree.motions shape.leaves) := by
  exact scoped_reflexive_pair choices codeSlots memberSlots noOpening noOperands (ExternalFunctions.empty host site) (Functions.empty host site) domainRead pointRead converted

section Identity

variable {domain first last : RawTerm} (code : Read host site domain)
  (requirements : Requirements code.tree code.leaves)

private abbrev certificate := synthesize code.tree code.leaves requirements

variable (lower : SelectedMember code.tree.evaluate (code.tree.motions code.leaves) first)
  (upper : SelectedMember code.tree.evaluate (code.tree.motions code.leaves) last)

private abbrev expectedRead : Read host site (.memberIdentity domain first last) :=
  Read.known (meaning code.tree.evaluate (code.tree.motions code.leaves) lower upper)
    (meaningPaths code.tree.evaluate (code.tree.motions code.leaves) lower upper (certificate code requirements).naming).1

private def identityFromFibres (cert : FibreCertificate (P := P) code.tree.evaluate.endpoint (code.tree.motions code.leaves)) :
    Option (Represented host site (.memberIdentity domain first last)) :=
  let known := meaning code.tree.evaluate (code.tree.motions code.leaves) lower upper
  let moved := (meaningPaths code.tree.evaluate (code.tree.motions code.leaves) lower upper cert.naming).1
  (choices.boundary (Read.known known moved)).map
    (SignatureNativeRawMemberIdentity.represented code.tree.evaluate (code.tree.motions code.leaves)
      lower upper cert.naming cert.support cert.terminal.thin)

/-- Read both written operands from the installed member table, run
    their ordinary source conversions, and check the boundary at that
    exact pair. The identity's own certificate is derived from the code. -/
def representedIn (reader : ScopedReader host P) (table : ReadTables host site)
    (fallback : ∀ {source : RawTerm} (read : Read host site source),
      Option (FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)))
    (domain first last : RawTerm) :
    Option (Represented host site (.memberIdentity domain first last)) :=
  match codeIn reader table domain with
  | none => none
  | some read =>
    match sectionIn reader table read first, sectionIn reader table read last with
    | some lowerRead, some upperRead =>
      match lowerRead.select, upperRead.select with
      | some a, some b =>
        match choices.requirements read with
        | some typed =>
          (choices.boundary (expectedRead read typed a b)).map
            (identityAt read.tree.evaluate (read.tree.motions read.leaves) (certificate read typed) a b)
        | none => (fallback read).bind (identityFromFibres choices read a b)
      | _, _ => none
    | _, _ => none

abbrev represented (domain first last : RawTerm) :=
  representedIn choices (ScopedReader.legacy choices noOpening noOperands)
    (ReadTables.legacy codeSlots memberSlots (ExternalFunctions.empty host site) (Functions.empty host site))
    (guardCertificate choices) domain first last

theorem represented_replays
    (sourceCode : readCode choices codeSlots memberSlots domain = some code)
    {a : SectionRead code.tree.evaluate (code.tree.motions code.leaves) first}
    {b : SectionRead code.tree.evaluate (code.tree.motions code.leaves) last}
    (firstRead : (readMember choices codeSlots memberSlots first).bind (atNativeCode code) = some a)
    (lastRead : (readMember choices codeSlots memberSlots last).bind (atNativeCode code) = some b)
    (firstConv : a.select = some lower) (lastConv : b.select = some upper)
    (typed : choices.requirements code = some requirements)
    {boundary : Boundary (expectedRead code requirements lower upper).tree.evaluate
      ((expectedRead code requirements lower upper).tree.motions (expectedRead code requirements lower upper).leaves)}
    (writtenBoundary : choices.boundary (expectedRead code requirements lower upper) = some boundary) :
    represented choices codeSlots memberSlots domain first last =
      some (identityAt code.tree.evaluate (code.tree.motions code.leaves) (certificate code requirements) lower upper boundary) :=
  by
    change scopedCode choices noOpening noOperands codeSlots memberSlots (ExternalFunctions.empty host site) (Functions.empty host site) domain = some code at sourceCode
    change (scopedMember choices noOpening noOperands codeSlots memberSlots (ExternalFunctions.empty host site) (Functions.empty host site) first).down.bind (atNativeCode code) = some a at firstRead
    change (scopedMember choices noOpening noOperands codeSlots memberSlots (ExternalFunctions.empty host site) (Functions.empty host site) last).down.bind (atNativeCode code) = some b at lastRead
    simp only [represented, representedIn, sourceCode, sectionIn, sectionFrom, firstRead, lastRead, Option.orElse_some,
      firstConv, lastConv, typed, writtenBoundary]
    rfl

end Identity

/-- The ordinary code resolver and the member table advance together on
    the exact same installed native head. -/
structure State (host : Host.{u}) (site : Site P.paths scope) where
  codes : CodeSlots host site
  members : Slots host site
  certificates : Option (SupportedSlots codes)
  externalCodes : CertifiedExternalFunctions host site
  positiveCodes : Functions host site
  universeSpines : UniverseSpines host site
  decodedSpines : DecodedSpines host site
  codePathSpines : CodePathSpines host site

abbrev State.functions (state : State host site) : ExternalFunctions host site := state.externalCodes.functions

abbrev State.codeState (state : State host site) : SignatureNativeSupportedCodeLineResolver.State host site :=
  ⟨state.codes, state.certificates⟩

abbrev State.guardEvidence (state : State host site) : SignatureNativeScopedGuardCertificates.ScopeEvidence host site :=
  ⟨state.codes, state.certificates, state.externalCodes, state.positiveCodes, state.members, state.universeSpines,
    state.decodedSpines, state.codePathSpines⟩

abbrev State.readTables (state : State host site) : ReadTables host site :=
  ⟨state.codes, state.members, state.functions, state.positiveCodes, state.universeSpines, state.certificates,
    state.decodedSpines, state.codePathSpines⟩

def initial {C : Context.{u}} (site : Site P.paths (Scope.empty C)) : State host site :=
  let base := SignatureNativeSupportedCodeLineResolver.initial site (host := host)
  ⟨base.slots, SignatureNativeRawMemberSlotEnvironment.empty site, base.supported, CertifiedExternalFunctions.empty host site,
    Functions.empty host site, SignatureNativeInstalledUniverseSpines.Functions.empty host site,
    SignatureNativeInstalledDecodedSpines.Functions.empty host site,
    SignatureNativeInstalledCodePathSpines.Functions.empty host site⟩

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits)
  (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))

def externalOpening : ExternalOpening host P := fun domain members functions positives => by
  classical
  exact if admitted : Admits domain.family.projection then
    some ⟨SignatureNativeRawMemberSlotEnvironment.externalBinder converts external applications domain members admitted,
      ExternalFunctions.externalBinder converts external applications domain admitted functions, positives.externalBinder domain⟩
  else none

def openTables {domain : Fibrant.{u+1,u} scope.base} (table : ReadTables host site)
    (admitted : Admits domain.family.projection) : ReadTables host (site.externalBinder domain) :=
  ⟨table.codes.external domain,
    SignatureNativeRawMemberSlotEnvironment.externalBinder converts external applications domain table.members admitted,
    table.functions.externalBinder converts external applications domain admitted, table.positives.externalBinder domain,
    table.spines.externalBinder domain,
    table.supported.map (SignatureNativeExternalSlotSupport.supported domain table.codes), table.decodedSpines.externalBinder domain,
    table.codePathSpines.externalBinder domain⟩

def retainedCodeJ (table : ReadTables host site) (source : RawTerm) :
    Option (SignatureNativeScopedGuardCertificates.Answer host site source) :=
  SignatureNativeRawComputedJRetained.read table.codes (fun old =>
    (guardCertificate choices old).orElse (fun _ => SignatureNativeScopedGuardCertificates.storedCode table.codes table.supported old)) source

/-- Integrate the installed program and the original checked eliminators
    at each native scope opened by the source reader. -/
def nativeReader : ScopedReader host P where
  choices := choices
  external := fun domain table => by
    classical
    exact if admitted : Admits domain.family.projection then some (openTables converts external applications table admitted)
    else none
  operands := nativeOperands
  members := fun {_ current _} codes members reached source => by
    classical
    exact if admitted : Admits (Map.identityMap current.base) then
      SignatureNativeRawDependentMemberJOperands.readMemberWith choices codes members converts external applications admitted reached source
    else none
  codeMember := fun table found => SignatureNativeRawDependentMemberJOperands.readCodeJElimination table.codes table.members found
  computed := fun table source => (retainedCodeJ choices table source).map Sigma.fst

/-- Open each written external product using its actual lexical
    domain. When the original projection is admitted, both code and
    native member slots are transported into the real body site. -/
abbrev readScopedWith (operands : ScopedOperands B host) : {current : Scope.{u}} → {atSite : Site P.paths current} →
    CodeSlots host atSite → Slots host atSite → ExternalFunctions host atSite → Functions host atSite →
    (source : RawTerm) → Option (Read host atSite source) :=
  fun codes members functions positives source =>
    scopedCode choices (externalOpening converts external applications) operands codes members functions positives source

abbrev readScoped (operands : ScopedOperands B host) : {current : Scope.{u}} → {atSite : Site P.paths current} →
    CodeSlots host atSite → Slots host atSite → ExternalFunctions host atSite → (source : RawTerm) → Option (Read host atSite source) :=
  fun {_ atSite} codes members functions =>
    readScopedWith choices converts external applications operands codes members functions (Functions.empty host atSite)

abbrev readExternal : {current : Scope.{u}} → {atSite : Site P.paths current} →
    CodeSlots host atSite → Slots host atSite → ExternalFunctions host atSite → (source : RawTerm) → Option (Read host atSite source) :=
  readScoped choices converts external applications nativeOperands

abbrev readAtState (state : State host site) (source : RawTerm) : Option (Read host site source) :=
  codeIn (nativeReader choices converts external applications) state.readTables source

abbrev readMemberAtState (state : State host site) (source : RawTerm) : Option (MemberRead host site source) :=
  (memberIn (nativeReader choices converts external applications) state.readTables source).down

abbrev readCodePathAtState (state : State host site) (proof : RawTerm) :=
  SignatureNativeRawGroundCodePaths.readShared state.codePathSpines
    (spineOperands (nativeReader choices converts external applications) state.readTables proof).down proof

theorem readCodePathAtState_variable (state : State host site) (address : Nat)
    {entry : SignatureNativeInstalledCodePathSpines.Entry host site}
    (stored : state.codePathSpines.atAddress address = some entry)
    {packet : SignatureNativeInstalledCodePathSpines.Packet host site (.variable address)}
    (selected : entry.read (fun _ => none) address [] = some packet) :
    readCodePathAtState choices converts external applications state (.variable address) = some packet := by
  change ((state.codePathSpines.atAddress address).bind fun entry => entry.read (fun _ => none) address []) = _
  rw [stored, Option.bind_some, selected]

abbrev readSpineCodeJAtState (state : State host site) (start motive method endpoint proof : RawTerm) :=
  readCodeJWithSpine state.readTables (spineOperands (nativeReader choices converts external applications) state.readTables proof).down
    start motive method endpoint proof

theorem readSpineCodeJAtState_replays (state : State host site) {start motive method endpoint proof : RawTerm}
    {packet : SignatureNativeInstalledCodePathSpines.Packet host site proof}
    (selected : readCodePathAtState choices converts external applications state proof = some packet)
    {found : SignatureNativePrefixCodeJSource.Elimination host scope start motive method endpoint proof}
    (kernel : SignatureNativeCodeJSpineReplay.read packet start motive method endpoint = some found) :
    readSpineCodeJAtState choices converts external applications state start motive method endpoint proof = some found := by
  change (readCodePathAtState choices converts external applications state proof).bind _ = _
  rw [selected, Option.bind_some, kernel]

theorem readMemberAtState_spineCodeJ (state : State host site) {start motive method endpoint proof : RawTerm}
    {found : SignatureNativePrefixCodeJSource.Elimination host scope start motive method endpoint proof}
    (kernel : readSpineCodeJAtState choices converts external applications state start motive method endpoint proof = some found)
    {member : MemberRead host site (.codeJ start motive method endpoint proof)}
    (located : SignatureNativeRawDependentMemberJOperands.readCodeJElimination state.codes state.members found = some member) :
    readMemberAtState choices converts external applications state (.codeJ start motive method endpoint proof) = some member := by
  have checked : (nativeReader choices converts external applications).codeMember state.readTables found = some member :=
    located
  simp only [readSpineCodeJAtState] at kernel
  simp only [readMemberAtState, memberIn, kernel, Option.bind_some, checked]
  rfl

theorem readMemberAtState_memberBeta (state : State host site) (domain point motive method : RawTerm) :
    readMemberAtState choices converts external applications state (.memberBeta domain point motive method) =
      (readScopedBeta state.readTables (.memberBeta domain point motive method)).orElse fun _ =>
        (readAtState choices converts external applications state domain).bind fun type =>
          (readMemberAtState choices converts external applications state point).bind fun first =>
            (readMemberAtState choices converts external applications state method).bind
              (readScopedMovingMemberBeta choices state.readTables type first) := by
  simp only [readMemberAtState, readAtState, memberIn]
  have unsupported : (nativeReader (P := P) choices converts external applications).members state.codes state.members
      (fun _ => none) (.memberBeta domain point motive method) = none := by
    classical
    simp only [nativeReader]
    split <;> rfl
  rw [unsupported]
  rfl

theorem readMemberAtState_codeBeta (state : State host site) (start motive method : RawTerm) :
    readMemberAtState choices converts external applications state (.codeBeta start motive method) =
      (readScopedBeta state.readTables (.codeBeta start motive method)).orElse fun _ =>
        (readMemberAtState choices converts external applications state method).bind
          (readScopedMovingCodeBeta choices state.readTables) := by
  simp only [readMemberAtState, memberIn]
  have unsupported : (nativeReader (P := P) choices converts external applications).members state.codes state.members
      (fun _ => none) (.codeBeta start motive method) = none := by
    classical
    simp only [nativeReader]
    split <;> rfl
  rw [unsupported]
  rfl

theorem readMemberAtState_decoded (state : State host site) {function : RawTerm} (step : Operand)
    {member : MemberRead host site (step.apply function)}
    (selected : decodedSpineRead (nativeReader choices converts external applications) state.readTables
      (step.apply function) = some member) :
    readMemberAtState choices converts external applications state (step.apply function) = some member := by
  cases step <;>
    simp only [decodedSpineRead, Operand.apply, spineOperands] at selected <;>
    simp only [Operand.apply, readMemberAtState, memberIn, selected] <;> rfl

/-- Reuse the exact recursive section reader at every opened scope. A
    reflected proof can itself supply the argument of an installed function. -/
def certifiedApplications : SignatureNativeScopedGuardCertificates.Packets B host :=
  fun {_ _ _} reached source =>
    let table := ⟨reached.codes, reached.members, reached.functions.functions, reached.positives, reached.spines,
      reached.supported, reached.decodedSpines, reached.codePathSpines⟩
    let reader := nativeReader choices converts external applications
    let spine := fun written => (spinePacket reader table written).map SignatureNativeScopedGuardCertificates.checkedPacket
    match source with
    | .positiveApply function argument =>
      (((memberIn reader table argument).down.bind
        (fun operand => reached.positives.readSection operand function)).map SignatureNativeScopedGuardCertificates.checkedPacket).orElse
        (fun _ => (spine (.positiveApply function argument)).orElse
          (fun _ => retainedCodeJ choices table (.positiveApply function argument)))
    | .externalApply function token => spine (.externalApply function token)
    | _ => none

abbrev readPositiveAt (state : State host site) (function argument : RawTerm) :
    Option (CertifiedRead host site (.positiveApply function argument)) :=
  (readMemberAtState choices converts external applications state argument).bind
    (fun operand => state.positiveCodes.readSection operand function)

theorem readMemberAtState_refl (state : State host site) {domain point : RawTerm} {code : Read host site domain}
    (domainRead : readAtState choices converts external applications state domain = some code)
    {member : SectionRead code.tree.evaluate (code.tree.motions code.leaves) point}
    (pointRead : (readMemberAtState choices converts external applications state point).bind (atNativeCode code) = some member)
    {center : SelectedMember code.tree.evaluate (code.tree.motions code.leaves) point}
    (converted : member.select = some center) :
    readMemberAtState choices converts external applications state (.memberRefl domain point) = some (reflectedRead code center) := by
  simp only [readMemberAtState, memberIn, domainRead, sectionFrom, pointRead, Option.orElse_some, converted]

theorem readPositiveAt_replays (state : State host site) {function argument : RawTerm}
    {operand : MemberRead host site argument}
    (readOperand : readMemberAtState choices converts external applications state argument = some operand)
    {packet : CertifiedRead host site (.positiveApply function argument)}
    (application : state.positiveCodes.readSection operand function = some packet) :
    readPositiveAt choices converts external applications state function argument = some packet := by
  change (readMemberAtState choices converts external applications state argument).bind _ = _
  rw [readOperand, Option.bind_some, application]

theorem readAtState_positive (state : State host site) {function argument : RawTerm}
    {packet : CertifiedRead host site (.positiveApply function argument)}
    (found : readPositiveAt choices converts external applications state function argument = some packet) :
    readAtState choices converts external applications state (.positiveApply function argument) = some packet.read := by
  simp only [readAtState, codeIn, found, Option.map_some, Option.orElse_some]

theorem scoped_external_product_with (operands : ScopedOperands B host) (functions : ExternalFunctions host site)
    (positives : Functions host site)
    {token : Nat} {body : RawTerm} {domain : Fibrant.{u+1,u} scope.base}
    (selected : host.external.type scope.base token = some domain)
    (admitted : Admits domain.family.projection)
    {read : Read host (site.externalBinder domain) body}
    (found : readScopedWith choices converts external applications operands (codeSlots.external domain)
      (SignatureNativeRawMemberSlotEnvironment.externalBinder converts external applications domain memberSlots admitted)
      (ExternalFunctions.externalBinder converts external applications domain admitted functions) (positives.externalBinder domain)
      body = some read) :
    readScopedWith choices converts external applications operands codeSlots memberSlots functions positives (.infinitaryProduct token body) =
      some (Read.product selected read) := by
  change scopedCode choices (externalOpening (P := P) converts external applications) operands (codeSlots.external domain)
    (SignatureNativeRawMemberSlotEnvironment.externalBinder converts external applications domain memberSlots admitted)
    (ExternalFunctions.externalBinder converts external applications domain admitted functions) (positives.externalBinder domain) body = some read at found
  simp only [scopedCode, ScopedReader.legacy, ReadTables.legacy, externalOpening] at found
  simp only [readScopedWith, scopedCode, codeIn, ScopedReader.legacy, ReadTables.legacy, externalOpening,
    Option.attach_eq_some _ ⟨domain, selected⟩, Option.bind_some,
    dite_eq_left admitted, found, Option.map_some, Option.orElse_some]

theorem scoped_external_product_replays (operands : ScopedOperands B host) (functions : ExternalFunctions host site)
    {token : Nat} {body : RawTerm} {domain : Fibrant.{u+1,u} scope.base}
    (selected : host.external.type scope.base token = some domain) (admitted : Admits domain.family.projection)
    {read : Read host (site.externalBinder domain) body}
    (found : readScoped choices converts external applications operands (codeSlots.external domain)
      (SignatureNativeRawMemberSlotEnvironment.externalBinder converts external applications domain memberSlots admitted)
      (ExternalFunctions.externalBinder converts external applications domain admitted functions) body = some read) :
    readScoped choices converts external applications operands codeSlots memberSlots functions (.infinitaryProduct token body) =
      some (Read.product selected read) :=
  scoped_external_product_with choices codeSlots memberSlots converts external applications operands functions
    (Functions.empty host site) selected admitted found

abbrev external_product_replays :=
  @scoped_external_product_replays B P host scope site choices codeSlots memberSlots Admits converts external applications
    nativeOperands

theorem native_external_product_replays (table : ReadTables host site) {token : Nat} {body : RawTerm}
    {domain : Fibrant.{u+1,u} scope.base} (selected : host.external.type scope.base token = some domain)
    (admitted : Admits domain.family.projection) {read : Read host (site.externalBinder domain) body}
    (found : codeIn (nativeReader choices converts external applications)
      (openTables converts external applications table admitted) body = some read) :
    codeIn (nativeReader choices converts external applications) table (.infinitaryProduct token body) =
      some (Read.product selected read) := by
  have opened : (nativeReader choices converts external applications).external domain table =
      some (openTables converts external applications table admitted) := by
    simp only [nativeReader, dite_eq_left admitted]
  simp only [codeIn, Option.attach_eq_some _ ⟨domain, selected⟩, Option.bind_some, opened, found, Option.map_some, Option.orElse_some]

theorem native_external_application_replays (table : ReadTables host site) {address token : Nat}
    {read : Read host site (.externalApply (.variable address) token)}
    (stored : table.functions.atAddress address token = some read) :
    codeIn (nativeReader choices converts external applications) table (.externalApply (.variable address) token) = some read := by
  simp only [codeIn, ExternalFunctions.read, stored, Option.orElse_some]

def guardCertificateAt (state : State host site) {source : RawTerm} (read : Read host site source) :
    Option (FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)) :=
  SignatureNativeScopedGuardCertificates.read converts external applications
    (fun {_ _ _ _} checked => guardCertificate choices checked)
    (certifiedApplications choices converts external applications) state.guardEvidence read

theorem guardCertificateAt_ordinary (state : State host site) {source : RawTerm} (read : Read host site source)
    {cert : FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)}
    (found : guardCertificate choices read = some cert) : guardCertificateAt choices converts external applications state read = some cert :=
  SignatureNativeScopedGuardCertificates.read_ordinary converts external applications
    (fun {_ _ _ _} checked => guardCertificate choices checked)
    (certifiedApplications choices converts external applications) state.guardEvidence read found

theorem guardCertificateAt_recorded (state : State host site) {address : Nat}
    {read : Read host site (.variable address)} (stored : state.codes.variableAt address = some read)
    {support : SupportedSlots state.codes} (available : state.certificates = some support) :
    ∃ cert, guardCertificateAt choices converts external applications state read = some cert :=
  SignatureNativeScopedGuardCertificates.read_recorded_code converts external applications
    (fun {_ _ _ _} checked => guardCertificate choices checked)
    (certifiedApplications choices converts external applications) state.guardEvidence stored available

theorem guardCertificateAt_positive (state : State host site) {function argument : RawTerm}
    {packet : CertifiedRead host site (.positiveApply function argument)}
    (found : readPositiveAt choices converts external applications state function argument = some packet) :
    ∃ cert, guardCertificateAt choices converts external applications state packet.read = some cert := by
  have checked : certifiedApplications choices converts external applications state.guardEvidence (.positiveApply function argument) =
      some (SignatureNativeScopedGuardCertificates.checkedPacket packet) := by
    simp only [certifiedApplications, found, Option.map_some, Option.orElse_some]
  exact SignatureNativeScopedGuardCertificates.read_recorded_positive converts external applications
    (fun {_ _ _ _} checked => guardCertificate choices checked)
    (certifiedApplications choices converts external applications) state.guardEvidence checked

abbrev representedIdentity (state : State host site) (domain first last : RawTerm) :=
  representedIn choices (nativeReader choices converts external applications) state.readTables
    (guardCertificateAt choices converts external applications state) domain first last

private theorem unaryPositive_missing (state : State host site) (function argument : RawTerm)
    (nested : ∀ address, function ≠ .variable address) :
    readPositiveAt choices converts external applications state function argument = none := by
  have absent (operand : MemberRead host site argument) : state.positiveCodes.readSection operand function = none := by
    cases function with
    | «variable» address => exact (nested address rfl).elim
    | _ => rfl
  cases selected : readMemberAtState choices converts external applications state argument <;>
    simp only [readPositiveAt, selected, Option.bind_none, Option.bind_some, absent]

def readUnaryAt (state : State host site) (function : RawTerm) :
    (step : Operand) → Option (CertifiedRead host site (step.apply function))
  | .positive argument => readPositiveAt choices converts external applications state function argument
  | .external token => state.externalCodes.read (.externalApply function token)

theorem readUnaryAt_nested (state : State host site) (function : RawTerm) (step : Operand)
    (nested : ∀ address, function ≠ .variable address) :
    readUnaryAt choices converts external applications state function step = none := by
  cases step with
  | positive argument => exact unaryPositive_missing choices converts external applications state function argument nested
  | external token =>
    cases function with
    | «variable» address => exact (nested address rfl).elim
    | _ => rfl

theorem readAtState_spine (state : State host site) {function : RawTerm} (step : Operand)
    (noUnary : readUnaryAt choices converts external applications state function step = none)
    {packet : CertifiedRead host site (step.apply function)}
    (found : spinePacket (nativeReader choices converts external applications) state.readTables (step.apply function) = some packet) :
    readAtState choices converts external applications state (step.apply function) = some packet.read := by
  cases step with
  | positive argument =>
    have missing : readPositiveAt choices converts external applications state function argument = none := noUnary
    simp only [readPositiveAt, readMemberAtState] at missing
    simp only [spinePacket, Operand.apply, spineOperands] at found
    simp only [Operand.apply, readAtState, codeIn, missing, Option.map_none, Option.orElse_none, found]
    rfl
  | external token =>
    have noneAt : state.externalCodes.read (.externalApply function token) = none := noUnary
    have missing : state.functions.read (.externalApply function token) = none := by
      rw [← CertifiedExternalFunctions.read_erases state.externalCodes, noneAt]
      rfl
    simp only [spinePacket, Operand.apply, spineOperands] at found
    simp only [Operand.apply, readAtState, codeIn, State.readTables, missing, Option.orElse_none, found]
    rfl

theorem guardCertificateAt_spine (state : State host site) {function : RawTerm} (step : Operand)
    (noUnary : readUnaryAt choices converts external applications state function step = none)
    {packet : CertifiedRead host site (step.apply function)}
    (found : spinePacket (nativeReader choices converts external applications) state.readTables (step.apply function) = some packet) :
    ∃ cert, guardCertificateAt choices converts external applications state packet.read = some cert := by
  have recovered : certifiedApplications choices converts external applications state.guardEvidence (step.apply function) =
      some (SignatureNativeScopedGuardCertificates.checkedPacket packet) := by
    cases step with
    | positive argument =>
      have missing : readPositiveAt choices converts external applications state function argument = none := noUnary
      simp only [State.readTables, State.functions, Operand.apply] at found
      simp only [Operand.apply, certifiedApplications, missing, found, Option.map_none, Option.orElse_none]
      rfl
    | external =>
      simp only [State.readTables, State.functions, Operand.apply] at found
      simp only [Operand.apply, certifiedApplications, found]
      rfl
  exact SignatureNativeScopedGuardCertificates.read_recorded_call converts external applications
    (fun {_ _ _ _} checked => guardCertificate choices checked)
    (certifiedApplications choices converts external applications) state.guardEvidence step recovered

theorem retainedCodeJ_replays (state : State host site) {function argument : RawTerm}
    (noUnary : readPositiveAt choices converts external applications state function argument = none)
    (noSpine : spinePacket (nativeReader choices converts external applications) state.readTables
      (.positiveApply function argument) = none)
    {answer : SignatureNativeScopedGuardCertificates.Answer host site (.positiveApply function argument)}
    (computed : retainedCodeJ choices state.readTables (.positiveApply function argument) = some answer) :
    readAtState choices converts external applications state (.positiveApply function argument) = some answer.1 ∧
      ∃ cert, guardCertificateAt choices converts external applications state answer.1 = some cert := by
  constructor
  · have chosen : (nativeReader choices converts external applications).computed state.readTables
        (.positiveApply function argument) = some answer.1 := by
      change (retainedCodeJ choices state.readTables (.positiveApply function argument)).map Sigma.fst = some answer.1
      rw [computed]
      rfl
    simp only [readPositiveAt, readMemberAtState] at noUnary
    simp only [spinePacket, spineOperands] at noSpine
    simp only [readAtState, codeIn, noUnary, noSpine, chosen, Option.map_none, Option.orElse_none]
    rfl
  · have recovered : certifiedApplications choices converts external applications state.guardEvidence (.positiveApply function argument) =
        some answer := by
      simp only [State.readTables, State.functions] at noSpine computed
      simp only [certifiedApplications, noUnary, noSpine, computed, Option.map_none, Option.orElse_none]
    exact SignatureNativeScopedGuardCertificates.read_recorded_positive converts external applications
      (fun {_ _ _ _} checked => guardCertificate choices checked)
      (certifiedApplications choices converts external applications) state.guardEvidence recovered

private def representScopedRead (state : State host site) (source : RawTerm) : Option (Represented host site source) :=
  (readAtState choices converts external applications state source).bind fun read =>
    (SignatureNativeCodeSlotResolver.representRead choices read).orElse fun _ =>
      (guardCertificateAt choices converts external applications state read).bind fun cert =>
        (choices.boundary read).map fun boundary => ⟨read.tree, read.leaves, boundary, cert.declaration boundary⟩

private def representedExternalApplication (state : State host site) (source : RawTerm) : Option (Represented host site source) :=
  (state.externalCodes.read source).bind fun packet =>
    (choices.boundary packet.read).map packet.represented

private def representedPositiveApplication (state : State host site) (function argument : RawTerm) :
    Option (Represented host site (.positiveApply function argument)) :=
  (readPositiveAt choices converts external applications state function argument).bind fun packet =>
    (choices.boundary packet.read).map packet.represented

private def checkedHead (state : State host site) : (source : RawTerm) → Option (Represented host site source)
  | .variable address => representScopedRead choices converts external applications state (.variable address)
  | .memberIdentity domain first last =>
    representedIdentity choices converts external applications state domain first last
  | .infinitaryProduct token body => representScopedRead choices converts external applications state (.infinitaryProduct token body)
  | .positiveApply function argument =>
    (representedPositiveApplication choices converts external applications state function argument).orElse
      (fun _ => representScopedRead choices converts external applications state (.positiveApply function argument))
  | .externalApply function token =>
    (representedExternalApplication choices state (.externalApply function token)).orElse
      (fun _ => representScopedRead choices converts external applications state (.externalApply function token))
  | _ => none

private def scopedLine (state : State host site) (first last : RawTerm) : Option (RepresentedLine host site first last) := do
  let lower ← readAtState choices converts external applications state first
  let upper ← readAtState choices converts external applications state last
  match choices.line lower upper with
  | some supported => some ⟨lower.tree, upper.tree, supported⟩
  | none => none

private def variablePair : RawTerm → RawTerm → Bool
  | .variable _, .variable _ => true
  | _, _ => false

/-- Read both written endpoints in the installed tables and compute
    their complete original chosen signed data. -/
def readNamedLine (state : State host site) (first last : RawTerm) :
    Option (SignatureNativeRawNamedCodeIdentity.Checked host site first last) := do
  let lower ← readAtState choices converts external applications state first
  let upper ← readAtState choices converts external applications state last
  match guardCertificateAt choices converts external applications state lower,
      guardCertificateAt choices converts external applications state upper with
  | some lo, some hi => some ⟨lower, upper, lo, hi⟩
  | _, _ => none

theorem readNamedLine_certified (state : State host site) {first last : RawTerm}
    {lower : Read host site first} {upper : Read host site last}
    (findLower : readAtState choices converts external applications state first = some lower)
    (findUpper : readAtState choices converts external applications state last = some upper)
    {lo : FibreCertificate (P := P) lower.tree.evaluate.endpoint (lower.tree.motions lower.leaves)}
    {hi : FibreCertificate (P := P) upper.tree.evaluate.endpoint (upper.tree.motions upper.leaves)}
    (lowerCert : guardCertificateAt choices converts external applications state lower = some lo)
    (upperCert : guardCertificateAt choices converts external applications state upper = some hi) :
    readNamedLine choices converts external applications state first last = some ⟨lower, upper, lo, hi⟩ := by
  simp only [readNamedLine, findLower, findUpper, Option.bind_eq_bind, Option.bind_some, lowerCert, upperCert]

theorem readNamedLine_replays (state : State host site) {first last : RawTerm}
    {lower : Read host site first} {upper : Read host site last}
    (findLower : readAtState choices converts external applications state first = some lower)
    (findUpper : readAtState choices converts external applications state last = some upper)
    {lo : FibreCertificate (P := P) lower.tree.evaluate.endpoint (lower.tree.motions lower.leaves)}
    {hi : FibreCertificate (P := P) upper.tree.evaluate.endpoint (upper.tree.motions upper.leaves)}
    (lowerCert : guardCertificate choices lower = some lo) (upperCert : guardCertificate choices upper = some hi) :
    readNamedLine choices converts external applications state first last = some ⟨lower, upper, lo, hi⟩ :=
  readNamedLine_certified choices converts external applications state findLower findUpper
    (guardCertificateAt_ordinary choices converts external applications state lower lowerCert)
    (guardCertificateAt_ordinary choices converts external applications state upper upperCert)

/-- Use the original ordinary resolver, with an additional lookup for
    identity heads that can be synthesized from installed members. -/
def resolver : Resolver B host where
  State := State host
  queries state := (SignatureNativeSupportedCodeLineResolver.resolver choices).queries state.codeState
  represented state source := (checkedHead choices converts external applications state source).orElse
    (fun _ => (SignatureNativeSupportedCodeLineResolver.resolver choices).represented state.codeState source)
  codeLine state first last :=
    let ordinary := (SignatureNativeSupportedCodeLineResolver.resolver choices).codeLine state.codeState first last
    if variablePair first last then ordinary
    else ordinary.orElse (fun _ => scopedLine choices converts external applications state first last)
  advance := fun {_ current _ _} state head =>
    let next := (SignatureNativeSupportedCodeLineResolver.resolver choices).advance state.codeState head
    ⟨next.slots,
      SignatureNativeRawMemberSlotEnvironment.advance converts external applications (identity current.base) head state.members,
      next.supported,
      SignatureNativeFreshExternalCertificateAncestry.advanceInstalled converts external applications
        state.externalCodes head (identity current.base), state.positiveCodes.advance head, state.universeSpines.advance head,
      state.decodedSpines.advance head, SignatureNativeRawGroundCodePaths.advanceShared state.codePathSpines head⟩
  resolvedEndpoint state := (SignatureNativeSupportedCodeLineResolver.resolver choices).resolvedEndpoint state.codeState
  namedLine state first last :=
    if variablePair first last then none else readNamedLine choices converts external applications state first last

/-- Use the same native state transitions with the automatic lexical
    capture reader for supported applications. -/
abbrev withCapturedApplications (operands : Operands B host) : Resolver B host :=
  resolver (choices.withCapturedApplications operands) converts external applications identity

theorem identity_head {domain first last : RawTerm} (state : State host site)
    {found : Represented host site (.memberIdentity domain first last)}
    (accepted : representedIdentity choices converts external applications state domain first last = some found) :
    readHead (resolver choices converts external applications identity) state (.decode (.memberIdentity domain first last)) =
      some (.represented found) := by
  simp [readHead, resolver, checkedHead, accepted]

local notation "Native" => resolver choices converts external applications identity

theorem code_identity_head (state : State host site) (first last : Nat) :
    readHead Native state (.codeIdentity (.variable first) (.variable last)) =
      readHead (SignatureNativeSupportedCodeLineResolver.resolver choices) state.codeState
        (.codeIdentity (.variable first) (.variable last)) :=
  rfl

theorem named_code_identity_head (state : State host site) {first last : RawTerm}
    (computed : ∀ left right, ¬ (first = .variable left ∧ last = .variable right))
    (missing : (Native).codeLine state first last = none)
    {found : SignatureNativeRawNamedCodeIdentity.Checked host site first last}
    (reads : readNamedLine choices converts external applications state first last = some found) :
    readHead Native state (.codeIdentity first last) = some (.namedCodeLine found) := by
  have mixed : variablePair first last = false := by
    cases first with
    | «variable» left =>
      cases last with
      | «variable» right => exact (computed left right ⟨rfl, rfl⟩).elim
      | _ => rfl
    | _ => rfl
  have named : (Native).namedLine state first last = some found := by
    simp only [resolver, mixed, Bool.false_eq_true, ite_false, reads]
  simp only [readHead, missing, named]

theorem legacy_product_line_unavailable (state : State host site) {token : Nat} {body last : RawTerm}
    (unsupported : ∀ (lower : Read host site (.infinitaryProduct token body)) (upper : Read host site last),
      choices.line lower upper = none) :
    (Native).codeLine state (.infinitaryProduct token body) last = none := by
  have legacy : SignatureNativeCodeSlotResolver.codeLine choices state.codes (.infinitaryProduct token body) last = none := by
    unfold SignatureNativeCodeSlotResolver.codeLine
    cases choices.read state.codes (.infinitaryProduct token body) <;> cases choices.read state.codes last <;> simp [unsupported]
  have current : scopedLine choices converts external applications state (.infinitaryProduct token body) last = none := by
    unfold scopedLine
    cases readAtState choices converts external applications state (.infinitaryProduct token body) <;>
      cases readAtState choices converts external applications state last <;> simp [unsupported]
  change ((SignatureNativeCodeSlotResolver.codeLine choices state.codes (.infinitaryProduct token body) last).orElse
    (fun _ => scopedLine choices converts external applications state (.infinitaryProduct token body) last)) = none
  rw [legacy, Option.orElse_none, current]

theorem computed_code_identity_head (state : State host site) {first last : RawTerm}
    (computed : ∀ left right, ¬ (first = .variable left ∧ last = .variable right))
    (missing : (SignatureNativeSupportedCodeLineResolver.resolver choices).codeLine state.codeState first last = none)
    {lower : Read host site first} {upper : Read host site last}
    (readsLower : readAtState choices converts external applications state first = some lower)
    (readsUpper : readAtState choices converts external applications state last = some upper)
    {supported : SignatureNativeMixedCodeLineEvaluated.Endpoints P
      (SignatureNativeCheckedMixedTelescope.lineEnds lower.tree.evaluate upper.tree.evaluate)}
    (paths : choices.line lower upper = some supported) :
    readHead Native state (.codeIdentity first last) = some (.codeLine ⟨lower.tree, upper.tree, supported⟩) := by
  have chosen : scopedLine choices converts external applications state first last =
      some ⟨lower.tree, upper.tree, supported⟩ := by
    simp only [scopedLine, readsLower, readsUpper, paths, Option.bind_eq_bind, Option.bind_some]
  have mixed : variablePair first last = false := by
    cases first with
    | «variable» left =>
      cases last with
      | «variable» right => exact (computed left right ⟨rfl, rfl⟩).elim
      | _ => rfl
    | _ => rfl
  have branch : (Native).codeLine state first last = some ⟨lower.tree, upper.tree, supported⟩ := by
    simp only [resolver, mixed, Bool.false_eq_true, ite_false, missing, Option.orElse_none, chosen]
  simp only [readHead, branch]

theorem external_product_head (state : State host site) {token : Nat} {body : RawTerm}
    {code : Read host site (.infinitaryProduct token body)}
    (accepted : readAtState choices converts external applications state
      (.infinitaryProduct token body) = some code)
    {found : Represented host site (.infinitaryProduct token body)}
    (boundary : SignatureNativeCodeSlotResolver.representRead choices code = some found) :
    readHead Native state (.decode (.infinitaryProduct token body)) = some (.represented found) := by
  simp [readHead, resolver, checkedHead, representScopedRead, accepted, boundary]

theorem scoped_external_product_head (state : State host site) {token : Nat} {body : RawTerm}
    {code : Read host site (.infinitaryProduct token body)}
    (accepted : readAtState choices converts external applications state
      (.infinitaryProduct token body) = some code)
    {cert : FibreCertificate (P := P) code.tree.evaluate.endpoint (code.tree.motions code.leaves)}
    (derives : guardCertificateAt choices converts external applications state code = some cert)
    {boundary : Boundary code.tree.evaluate (code.tree.motions code.leaves)}
    (reads : choices.boundary code = some boundary) :
    ∃ head, readHead Native state (.decode (.infinitaryProduct token body)) = some head := by
  cases ordinary : SignatureNativeCodeSlotResolver.representRead choices code with
  | none =>
    refine ⟨.represented ⟨code.tree, code.leaves, boundary, cert.declaration boundary⟩, ?_⟩
    simp [readHead, resolver, checkedHead, representScopedRead, accepted, ordinary, derives, reads]
  | some head => exact ⟨_, external_product_head choices converts external applications identity state accepted ordinary⟩

theorem derived_external_product_head (state : State host site) {token : Nat} {body : RawTerm}
    {code : Read host site (.infinitaryProduct token body)}
    (accepted : readAtState choices converts external applications state
      (.infinitaryProduct token body) = some code)
    {cert : FibreCertificate (P := P) code.tree.evaluate.endpoint (code.tree.motions code.leaves)}
    (derives : guardCertificate choices code = some cert)
    {boundary : Boundary code.tree.evaluate (code.tree.motions code.leaves)}
    (reads : choices.boundary code = some boundary) :
    ∃ head, readHead Native state (.decode (.infinitaryProduct token body)) = some head :=
  scoped_external_product_head choices converts external applications identity state accepted
    (guardCertificateAt_ordinary choices converts external applications state code derives) reads

/-- A decoded declaration at a retained code installs a member of that
    very code, regardless of which certificate supplies its guards. -/
theorem retained_code_head_exact (state : State host site) {address : Nat}
    {code : Read host site (.variable address)} (stored : state.codes.variableAt address = some code)
    {support : SupportedSlots state.codes} (hasSupport : state.certificates = some support)
    (accepted : readAtState choices converts external applications state (.variable address) = some code)
    {boundary : Boundary code.tree.evaluate (code.tree.motions code.leaves)}
    (reads : choices.boundary code = some boundary) :
    ∃ point : Represented host site (.variable address),
      readHead Native state (.decode (.variable address)) = some (.represented point) ∧
        point.tree.evaluate.code = code.tree.evaluate.code := by
  obtain ⟨cert, certificate⟩ := SignatureNativeScopedGuardCertificates.read_recorded_code converts external applications
    (fun {_ _ _ _} checked => guardCertificate choices checked)
    (certifiedApplications choices converts external applications) state.guardEvidence stored hasSupport
  change guardCertificateAt choices converts external applications state code = some cert at certificate
  cases ordinary : SignatureNativeCodeSlotResolver.representRead choices code with
  | none =>
    refine ⟨⟨code.tree, code.leaves, boundary, cert.declaration boundary⟩, ?_, rfl⟩
    simp [readHead, resolver, checkedHead, representScopedRead, accepted, ordinary, certificate, reads]
  | some found =>
    refine ⟨found, by simp [readHead, resolver, checkedHead, representScopedRead, accepted, ordinary], ?_⟩
    unfold SignatureNativeCodeSlotResolver.representRead at ordinary
    split at ordinary <;> cases ordinary <;> rfl

theorem retained_code_head (state : State host site) {address : Nat}
    {code : Read host site (.variable address)} (stored : state.codes.variableAt address = some code)
    {support : SupportedSlots state.codes} (hasSupport : state.certificates = some support)
    (accepted : readAtState choices converts external applications state (.variable address) = some code)
    {boundary : Boundary code.tree.evaluate (code.tree.motions code.leaves)}
    (reads : choices.boundary code = some boundary) :
    ∃ head, readHead Native state (.decode (.variable address)) = some head := by
  obtain ⟨point, found, _⟩ := retained_code_head_exact choices converts external applications identity
    state stored hasSupport accepted reads
  exact ⟨.represented point, found⟩

theorem read_external_application_with (table : ExternalFunctions host site) (positives : Functions host site) {address token : Nat}
    {read : Read host site (.externalApply (.variable address) token)}
    (stored : table.atAddress address token = some read) :
    readScopedWith choices converts external applications nativeOperands codeSlots memberSlots table positives
      (.externalApply (.variable address) token) = some read := by
  simp only [readScopedWith, scopedCode, codeIn, ReadTables.legacy, ExternalFunctions.read, stored, Option.orElse_some]

abbrev read_external_application_replays (table : ExternalFunctions host site) {address token : Nat}
    {read : Read host site (.externalApply (.variable address) token)} (stored : table.atAddress address token = some read) :=
  read_external_application_with choices codeSlots memberSlots converts external applications table (Functions.empty host site) stored

theorem read_installed_external_function (state : State host site) {address token : Nat}
    {read : Read host site (.externalApply (.variable address) token)}
    (stored : state.functions.atAddress address token = some read) :
    readAtState choices converts external applications state
      (.externalApply (.variable address) token) = some read := by
  simp only [readAtState, codeIn, State.readTables, ExternalFunctions.read, stored, Option.orElse_some]

theorem external_application_head (state : State host site) {address token : Nat}
    {packet : SignatureNativeFreshExternalUniverseTape.CertifiedRead host site (.externalApply (.variable address) token)}
    (reads : state.externalCodes.read (.externalApply (.variable address) token) = some packet)
    {boundary : Boundary packet.read.tree.evaluate (packet.read.tree.motions packet.read.leaves)}
    (checks : choices.boundary packet.read = some boundary) :
    readHead Native state (.decode (.externalApply (.variable address) token)) = some (.represented (packet.represented boundary)) := by
  simp [readHead, resolver, checkedHead, representedExternalApplication, reads, checks]

theorem positive_application_head (state : State host site) {function argument : RawTerm}
    (noInstalled : readPositiveAt choices converts external applications state function argument = none)
    {code : Read host site (.positiveApply function argument)}
    (accepted : readAtState choices converts external applications state (.positiveApply function argument) = some code)
    {found : Represented host site (.positiveApply function argument)}
    (boundary : SignatureNativeCodeSlotResolver.representRead choices code = some found) :
    readHead Native state (.decode (.positiveApply function argument)) = some (.represented found) := by
  simp [readHead, resolver, checkedHead, representedPositiveApplication, noInstalled, representScopedRead, accepted, boundary]

theorem installed_positive_application_head (state : State host site) {function argument : RawTerm}
    {packet : CertifiedRead host site (.positiveApply function argument)}
    (reads : readPositiveAt choices converts external applications state function argument = some packet)
    {boundary : Boundary packet.read.tree.evaluate (packet.read.tree.motions packet.read.leaves)}
    (checks : choices.boundary packet.read = some boundary) :
    readHead Native state (.decode (.positiveApply function argument)) = some (.represented (packet.represented boundary)) := by
  simp [readHead, resolver, checkedHead, representedPositiveApplication, reads, checks]

private theorem representScopedRead_some (state : State host site) {source : RawTerm} {read : Read host site source}
    (reads : readAtState choices converts external applications state source = some read)
    {cert : FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)}
    (known : guardCertificateAt choices converts external applications state read = some cert)
    {boundary : Boundary read.tree.evaluate (read.tree.motions read.leaves)}
    (checks : choices.boundary read = some boundary) :
    ∃ field, representScopedRead choices converts external applications state source = some field := by
  cases earlier : SignatureNativeCodeSlotResolver.representRead choices read with
  | none =>
    refine ⟨⟨read.tree, read.leaves, boundary, cert.declaration boundary⟩, ?_⟩
    simp [representScopedRead, reads, earlier, known, checks]
  | some field => exact ⟨field, by simp [representScopedRead, reads, earlier]⟩

/-- A checked multi-step application installs its declaration in the
    ordinary compiler with the boundary at the recovered result family. -/
theorem installed_spine_head (state : State host site) {function : RawTerm} (step : Operand)
    (noUnary : readUnaryAt choices converts external applications state function step = none)
    {packet : CertifiedRead host site (step.apply function)}
    (found : spinePacket (nativeReader choices converts external applications) state.readTables (step.apply function) = some packet)
    {boundary : Boundary packet.read.tree.evaluate (packet.read.tree.motions packet.read.leaves)}
    (checks : choices.boundary packet.read = some boundary) :
    ∃ head, readHead Native state (.decode (step.apply function)) = some head := by
  have reads := readAtState_spine choices converts external applications state step noUnary found
  obtain ⟨cert, known⟩ := guardCertificateAt_spine choices converts external applications state step noUnary found
  obtain ⟨field, accepted⟩ := representScopedRead_some choices converts external applications state reads known checks
  cases step with
  | positive argument =>
    have absent : readPositiveAt choices converts external applications state function argument = none := noUnary
    change representScopedRead choices converts external applications state (.positiveApply function argument) = some field at accepted
    exact ⟨.represented field, by
      simp [Operand.apply, readHead, resolver, checkedHead, representedPositiveApplication, absent, accepted]
      rfl⟩
  | external token =>
    have absent : state.externalCodes.read (.externalApply function token) = none := noUnary
    change representScopedRead choices converts external applications state (.externalApply function token) = some field at accepted
    exact ⟨.represented field, by
      simp [Operand.apply, readHead, resolver, checkedHead, representedExternalApplication, absent, accepted]
      rfl⟩

theorem retainedCodeJ_head (state : State host site) {function argument : RawTerm}
    (noUnary : readPositiveAt choices converts external applications state function argument = none)
    (noSpine : spinePacket (nativeReader choices converts external applications) state.readTables
      (.positiveApply function argument) = none)
    {answer : SignatureNativeScopedGuardCertificates.Answer host site (.positiveApply function argument)}
    (computed : retainedCodeJ choices state.readTables (.positiveApply function argument) = some answer)
    {boundary : Boundary answer.1.tree.evaluate (answer.1.tree.motions answer.1.leaves)}
    (checks : choices.boundary answer.1 = some boundary) :
    ∃ head, readHead Native state (.decode (.positiveApply function argument)) = some head := by
  obtain ⟨reads, _, known⟩ := retainedCodeJ_replays choices converts external applications state noUnary noSpine computed
  obtain ⟨field, accepted⟩ := representScopedRead_some choices converts external applications state reads known checks
  exact ⟨.represented field, by simp [readHead, resolver, checkedHead, representedPositiveApplication, noUnary, accepted]⟩

/-- The ordinary compiler installs the member-table identity and then
    runs the original written suffix at the actual successor state. -/
theorem compile_identity_then_suffix {domain first last : RawTerm} (state : State host site)
    {found : Represented host site (.memberIdentity domain first last)}
    (accepted : representedIdentity choices converts external applications state domain first last = some found)
    (rest : RawSignature) :
    compile Native site state (.decode (.memberIdentity domain first last) :: rest) =
      (compile Native (Head.represented found).bound ((Native).advance state (.represented found)) rest).map
        (fun next => ⟨next.finalPrefix, next.finalScope, next.finalSite, .cons (.represented found) next.tape, next.state⟩) :=
  compile_after_head Native state (identity_head choices converts external applications identity state accepted) rest

section Terminal

variable {Q : Prefix B} {final : Scope.{u}} {finish : Site Q.paths final} {written : RawSignature}
  (tape : Tape host site written finish) (state : State host site)

theorem final_members : (tape.finalState Native state).members =
    SignatureNativeRawMemberSlotEnvironment.run converts external applications tape (identity scope.base) state.members := by
  induction tape with
  | nil _ => rfl
  | cons head _ tail => exact tail ((Native).advance state head)

theorem final_functions : (tape.finalState Native state).functions =
    ExternalFunctions.run converts external applications tape (identity scope.base) state.functions := by
  induction tape with
  | nil _ => rfl
  | cons head _ tail => exact tail ((Native).advance state head)

/-- Every stored positive function keeps its original address shifted by
    the number of declarations actually installed by the tape. -/
theorem final_positive_present {address : Nat} (present : (state.positiveCodes.atAddress address).isSome) :
    ((tape.finalState Native state).positiveCodes.atAddress (address + written.length)).isSome := by
  induction tape generalizing address with
  | nil _ => exact present
  | @cons _ _ _ _ _ _ _ suffix head _ ih =>
    have shifted : address + (suffix.length + 1) = (address + 1) + suffix.length :=
      (Nat.add_assoc address suffix.length 1).symm.trans (Nat.add_right_comm address suffix.length 1)
    rw [List.length_cons, shifted]
    apply ih ((Native).advance state head)
    change (((state.positiveCodes.advance head).atAddress (address + 1))).isSome
    rw [Functions.advance_older, Option.isSome_map]
    exact present

theorem final_spine_present {address : Nat} (present : (state.universeSpines.atAddress address).isSome) :
    ((tape.finalState Native state).universeSpines.atAddress (address + written.length)).isSome := by
  induction tape generalizing address with
  | nil _ => exact present
  | @cons _ _ _ _ _ _ _ suffix head _ ih =>
    have shifted : address + (suffix.length + 1) = (address + 1) + suffix.length :=
      (Nat.add_assoc address suffix.length 1).symm.trans (Nat.add_right_comm address suffix.length 1)
    rw [List.length_cons, shifted]
    apply ih ((Native).advance state head)
    change ((state.universeSpines.advance head).atAddress (address + 1)).isSome
    rw [SignatureNativeInstalledUniverseSpines.Functions.advance_older, Option.isSome_map]
    exact present

/-- A later declaration shifts the address of the stored path-valued
    function along the very tape that transports its path interpretation. -/
theorem final_code_path_spine_present {address : Nat} (present : (state.codePathSpines.atAddress address).isSome) :
    ((tape.finalState Native state).codePathSpines.atAddress (address + written.length)).isSome := by
  induction tape generalizing address with
  | nil _ => exact present
  | @cons _ _ _ _ _ _ _ suffix head _ ih =>
    have shifted : address + (suffix.length + 1) = (address + 1) + suffix.length :=
      (Nat.add_assoc address suffix.length 1).symm.trans (Nat.add_right_comm address suffix.length 1)
    rw [List.length_cons, shifted]
    apply ih ((Native).advance state head)
    change ((SignatureNativeRawGroundCodePaths.advanceShared state.codePathSpines head).atAddress (address + 1)).isSome
    rw [SignatureNativeRawGroundCodePaths.advanceShared_older, Option.isSome_map]
    exact present

end Terminal

/-- Any successful ordinary compilation exposes the exact complete
    transport of its originally stored native member table. -/
theorem compiled_members (state : State host site) {written : RawSignature}
    {result : Result Native site written} (accepted : compile Native site state written = some result) :
    result.state.members =
      SignatureNativeRawMemberSlotEnvironment.run converts external applications result.tape
        (identity scope.base) state.members :=
  (congrArg State.members ((compile_exact Native state result).mp accepted).2).symm.trans
    (final_members choices converts external applications identity result.tape state)

/-- The actual successful tape retains every freshly installed external
    function, at the addresses of the corresponding raw applications. -/
theorem compiled_functions (state : State host site) {written : RawSignature}
    {result : Result Native site written} (accepted : compile Native site state written = some result) :
    result.state.functions = ExternalFunctions.run converts external applications result.tape
      (identity scope.base) state.functions :=
  (congrArg State.functions ((compile_exact Native state result).mp accepted).2).symm.trans
    (final_functions choices converts external applications identity result.tape state)

theorem compiled_positive_present (state : State host site) {written : RawSignature}
    {result : Result Native site written} (accepted : compile Native site state written = some result)
    {address : Nat} (present : (state.positiveCodes.atAddress address).isSome) :
    (result.state.positiveCodes.atAddress (address + written.length)).isSome := by
  rw [← ((compile_exact Native state result).mp accepted).2]
  exact final_positive_present choices converts external applications identity result.tape state present

theorem compiled_spine_present (state : State host site) {written : RawSignature}
    {result : Result Native site written} (accepted : compile Native site state written = some result)
    {address : Nat} (present : (state.universeSpines.atAddress address).isSome) :
    (result.state.universeSpines.atAddress (address + written.length)).isSome := by
  rw [← ((compile_exact Native state result).mp accepted).2]
  exact final_spine_present choices converts external applications identity result.tape state present

theorem compiled_code_path_spine_present (state : State host site) {written : RawSignature}
    {result : Result Native site written} (accepted : compile Native site state written = some result)
    {address : Nat} (present : (state.codePathSpines.atAddress address).isSome) :
    (result.state.codePathSpines.atAddress (address + written.length)).isSome := by
  rw [← ((compile_exact Native state result).mp accepted).2]
  exact final_code_path_spine_present choices converts external applications identity result.tape state present

section Projection

open SignatureNativeSupportedCodeLineResolver (VariableCodeSignature)

local notation "Lines" => SignatureNativeSupportedCodeLineResolver.resolver choices

private def codeResult {written : RawSignature} (result : Result Native site written) : Result Lines site written :=
  ⟨result.finalPrefix, result.finalScope, result.finalSite, result.tape, result.state.codeState⟩

private theorem after_known {written : SignatureKaposiKovacsSyntax.RawType} (state : State host site)
    (rest : RawSignature) (head : Head host site written)
    (nativeHead : readHead Native state written = some head)
    (plainHead : readHead Lines state.codeState written = some head)
    (tail : (compile Native head.bound ((Native).advance state head) rest).map
        (codeResult choices converts external applications identity) =
      compile Lines head.bound ((Lines).advance state.codeState head) rest) :
    (compile Native site state (written :: rest)).map (codeResult choices converts external applications identity) =
      compile Lines site state.codeState (written :: rest) := by
  rw [compile_after_head Native state nativeHead, compile_after_head Lines state.codeState plainHead, ← tail]
  cases compile Native head.bound ((Native).advance state head) rest <;> rfl

private theorem declines {base : Resolver B host} (state : base.State site)
    {written : SignatureKaposiKovacsSyntax.RawType} (rest : RawSignature)
    (missing : readHead base state written = none) : compile base site state (written :: rest) = none := by
  rw [compile, missing]
  rfl

/-- On the universe and variable-code-line grammar, adding
    member reads preserves the exact native code compiler result. -/
theorem code_tape_projection {written : RawSignature} (grammar : VariableCodeSignature written) :
    ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} (state : State host site),
      (compile Native site state written).map (codeResult choices converts external applications identity) =
        compile Lines site state.codeState written := by
  induction grammar with
  | empty => intro P scope site state; rfl
  | @universeHead rest _ later =>
    intro P scope site state
    exact after_known choices converts external applications identity state rest Head.universe rfl rfl
      (later ((Native).advance state Head.universe))
  | @lineHead first last rest _ later =>
    intro P scope site state
    have same := code_identity_head choices converts external applications identity state first last
    cases accepted : readHead Lines state.codeState (.codeIdentity (.variable first) (.variable last)) with
    | none =>
      rw [declines (base := Native) state rest (same.trans accepted),
        declines (base := Lines) state.codeState rest accepted]
      rfl
    | some head =>
      exact after_known choices converts external applications identity state rest head (same.trans accepted) accepted
        (later ((Native).advance state head))

/-- With empty input, ordinary acceptance implies success of the
    integrated compiler on the certified code-line grammar. -/
theorem compile_empty_code_tape {C : Context.{u}} (site : Site P.paths (Scope.empty C))
    {written : RawSignature} {final : Scope.{u}}
    (grammar : VariableCodeSignature written)
    (accepted : SignatureKaposiKovacsSyntax.checkSignature host (Scope.empty C) written = some final) :
    ∃ result, compile Native site (initial site) written = some result := by
  obtain ⟨same, compiled⟩ := SignatureNativeSupportedCodeLineResolver.compile_variable_codes_empty choices site grammar accepted
  obtain ⟨result, found, _⟩ := Option.map_eq_some_iff.mp
    ((code_tape_projection choices converts external applications identity grammar (initial site)).trans compiled)
  exact ⟨result, found⟩

end Projection

end
end NatCubical.Glue.Sections.SignatureNativeRawMemberSlotIdentityCompiler
