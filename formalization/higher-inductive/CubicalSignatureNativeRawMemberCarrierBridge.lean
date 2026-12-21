import CubicalSignatureNativeRawMemberSlotEnvironment
import CubicalSignatureNativeRawCapturedApplications

namespace NatCubical.Glue.Sections.SignatureNativeRawMemberCarrierBridge

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureNativePrefixTermExpressions (Member nativeObservation)
open SignatureNativePrefixNativePullbackDisplays (NativePullback)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawCapturedApplications (Operands)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain source : RawTerm}

section Project

variable {code : Meaning host site domain} {index : Morphism site.input (indices P.paths)}
  (display : NativePullback index code.endpoint)
  (sectionRead : SectionRead code display.motion source)

/-- Compose the actual section with the Cartesian reading into the
    active native carrier. Both factors preserve the whole motion. -/
def project : Member host site source where
  lexical := sectionRead.value.lexical
  checked := sectionRead.value.checked
  code := sectionRead.value.code
  member := sectionRead.value.member
  erased := sectionRead.value.erased
  native := sectionRead.value.native.thenMap display.read
  reads X := (sectionRead.value.observes X).trans
    (congrArg (sectionRead.value.native.map X).thenMap (display.payload X).symm)

theorem project_index : (project display sectionRead).index = index := by
  calc
    _ = sectionRead.value.native.thenMap (display.read.thenMap (SignatureNativePrefixExpressions.projection P.paths)) :=
      Morphism.ext (funext fun _ => rfl)
    _ = sectionRead.value.native.thenMap ((projection code.endpoint display.motion).thenMap index) :=
      congrArg sectionRead.value.native.thenMap display.cartesian.square
    _ = sectionRead.value.index.thenMap index := Morphism.ext (funext fun _ => rfl)
    _ = index := by
      rw [sectionRead.sectionAt]
      exact Morphism.ext (funext fun _ => rfl)

end Project

section Recorded

variable (old : MemberRead host site source) (code : CodeRead host site domain)

private abbrev selected := SignatureNativePrefixNativePullbackDisplays.actual (P := P) code.index

/-- This condition compares the actual endpoint action and all its
    motions with the selected pullback, rather than just its classifier. -/
structure Fits : Prop where
  endpoint : old.type.endpoint = SignatureNativePrefixNativePullbackDisplays.endpoint (P := P) code.index
  motion : HEq old.paths (SignatureNativePrefixNativePullbackDisplays.motion (P := P) code.index)

private theorem retag_motion {index : Morphism site.input (indices P.paths)}
    {first last : Endpoint site.input}
    (same : first = last) (display : NativePullback index first) :
    HEq (NativePullback.retag index same display).motion display.motion := by
  cases same
  rfl

private theorem retag_read {index : Morphism site.input (indices P.paths)}
    {first last : Endpoint site.input}
    (same : first = last) (display : NativePullback index first) :
    HEq (NativePullback.retag index same display).read display.read := by
  cases same
  rfl

private theorem total_eq {first last : Endpoint site.input} (same : first = last)
    {left : Motions first} {right : Motions last} (paths : HEq left right) :
    total first left = total last right := by
  cases same
  exact congrArg (total first) (eq_of_heq paths)

private theorem compose_transport {A R S T : SignatureNativePrefixExpressions.Shape P.paths}
    (same : R = S) {first : Morphism A R} {left : Morphism R T}
    {next : Morphism A S} {right : Morphism S T}
    (first_eq : HEq first next) (last_eq : HEq left right) :
    first.thenMap left = next.thenMap right := by
  cases same
  rw [eq_of_heq first_eq, eq_of_heq last_eq]

variable (fits : Fits old code)

private def display : NativePullback code.index old.type.endpoint :=
  NativePullback.retag code.index fits.endpoint.symm (selected code)

private theorem motions_match : old.paths = (display old code fits).motion :=
  eq_of_heq (fits.motion.trans (retag_motion fits.endpoint.symm (selected code)).symm)

private def movedSection : SectionRead old.type (display old code fits).motion source :=
  motions_match old code fits ▸ old.sectionRead

private theorem movedSection_native :
    HEq (movedSection old code fits).value.native old.sectionRead.value.native := by
  unfold movedSection
  generalize motions_match old code fits = same
  generalize (display old code fits).motion = movedMotion at same
  cases same
  rfl

/-- Read the original checked value as a native operand at the explicitly
    represented carrier index, retaining its complete section. -/
def toMember : Member host site source :=
  project (display old code fits) (movedSection old code fits)

theorem toMember_index : (toMember old code fits).index = code.index :=
  project_index (display old code fits) (movedSection old code fits)

theorem toMember_lexical : (toMember old code fits).lexical = old.sectionRead.value.lexical := by
  change (movedSection old code fits).value.lexical = _
  unfold movedSection
  generalize motions_match old code fits = same
  generalize (display old code fits).motion = movedMotion at same
  cases same
  rfl

/-- The original section transported into the canonical carrier pullback.
    Transport identifies the endpoint action and all cubical motions. -/
def carrierSection : Morphism site.input
    (total (SignatureNativePrefixNativePullbackDisplays.endpoint (P := P) code.index)
      (SignatureNativePrefixNativePullbackDisplays.motion (P := P) code.index)) :=
  total_eq fits.endpoint fits.motion ▸ old.sectionRead.value.native

theorem carrierSection_original :
    HEq (carrierSection old code fits) old.sectionRead.value.native :=
  eqRec_heq _ _

/-- The full native morphism is the original section followed by the
    canonical carrier map, including its map on each old-model motion. -/
theorem toMember_carrier :
    (toMember old code fits).native =
      (carrierSection old code fits).thenMap (SignatureNativePrefixNativePullbackDisplays.read (P := P) code.index) :=
  compose_transport (total_eq fits.endpoint (retag_motion fits.endpoint.symm (selected code)))
    ((movedSection_native old code fits).trans (carrierSection_original old code fits).symm)
    (retag_read fits.endpoint.symm (selected code))

end Recorded

/-- Each available domain retains its independently checked source and
    represented index. The same table can serve every member slot. -/
abbrev Domains (host : Host.{u}) (site : Site P.paths scope) :=
  List ((written : RawTerm) × CodeRead host site written)

structure MatchingDomain (old : MemberRead host site source) where
  written : RawTerm
  code : CodeRead host site written
  fits : Fits old code

variable (old : MemberRead host site source)

private def matchDomain (entry : (written : RawTerm) × CodeRead host site written) :
    Option (MatchingDomain old) := by
  classical
  exact if fits : Fits old entry.2 then some ⟨entry.1, entry.2, fits⟩ else none

/-- Check the complete interpreted display at the available active
    carrier indices in their original order. -/
def selectDomain (domains : Domains host site) : Option (MatchingDomain old) :=
  domains.findSome? (matchDomain old)

theorem selectDomain_complete {domains : Domains host site} {code : CodeRead host site domain}
    (present : ⟨domain, code⟩ ∈ domains) (fits : Fits old code) :
    ∃ found, selectDomain old domains = some found := by
  have atCode : matchDomain old ⟨domain, code⟩ = some ⟨domain, code, fits⟩ := by
    simp only [matchDomain, dite_eq_left fits]
  exact Option.isSome_iff_exists.mp (List.findSome?_isSome_iff.mpr ⟨_, present, by simp [atCode]⟩)

section Variables

variable (slots : Slots host site) (domains : Domains host site)

/-- Literal positive operands use the installed member at the actual
    de Bruijn address and a matching native carrier projection. -/
def readVariable : (source : RawTerm) → Option (Member host site source)
  | .variable address =>
    (slots.memberAt address).bind fun old =>
      (selectDomain old domains).map fun selected => toMember old selected.code selected.fits
  | _ => none

theorem readVariable_replays {address : Nat} {old : MemberRead host site (.variable address)}
    (stored : slots.memberAt address = some old)
    {selected : MatchingDomain old} (matched : selectDomain old domains = some selected) :
    readVariable slots domains (.variable address) = some (toMember old selected.code selected.fits) := by
  rw [readVariable, stored, Option.bind_some, matched, Option.map_some]

theorem readVariable_complete {address : Nat} {old : MemberRead host site (.variable address)}
    (stored : slots.memberAt address = some old)
    {code : CodeRead host site domain} (present : ⟨domain, code⟩ ∈ domains) (fits : Fits old code) :
    ∃ selected : MatchingDomain old,
      readVariable slots domains (.variable address) = some (toMember old selected.code selected.fits) := by
  obtain ⟨selected, matched⟩ := selectDomain_complete old present fits
  exact ⟨selected, readVariable_replays slots domains stored matched⟩

end Variables

/-- Use literal variable operands at any reached site that has both the
    actual member table and represented domain indices. -/
def operands (atSite : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope},
    CodeSlots host site → Slots host site × Domains host site) : Operands B host :=
  fun codes => readVariable (atSite codes).1 (atSite codes).2

/-- The existing captured-application resolver consumes the transported
    variable at its literal source address. -/
theorem capturedApplication_replays
    (choices : Choices B host)
    (atSite : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope},
      CodeSlots host site → Slots host site × Domains host site)
    (codes : CodeSlots host site) {function : RawTerm} {address : Nat}
    {old : MemberRead host site (.variable address)}
    (stored : (atSite codes).1.memberAt address = some old)
    {selected : MatchingDomain old}
    (matched : selectDomain old (atSite codes).2 = some selected)
    {output : Read host site (.positiveApply function (.variable address))}
    (compiled : SignatureNativeRawCapturedApplications.positive (toMember old selected.code selected.fits)
      codes function = some output) :
    (choices.withCapturedApplications (operands atSite)).read codes (.positiveApply function (.variable address)) =
      some output :=
  SignatureNativeRawCapturedApplications.readCode_positive choices (operands atSite)
    (readVariable_replays (atSite codes).1 (atSite codes).2 stored matched) compiled

end
end NatCubical.Glue.Sections.SignatureNativeRawMemberCarrierBridge
