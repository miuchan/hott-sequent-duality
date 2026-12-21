import CubicalSignatureNativeRawLocalizedCodeJPositive
import CubicalSignatureNativeRawMemberSlotJ
import CubicalSignatureNativeRetainedCodeLineCertificates
import CubicalSignatureNativeOpenedMotiveSupport
import CubicalSignatureNativeRawMemberSlotIdentityCompiler
import CubicalSignatureNativeMotiveMatching

namespace NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJPreparation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center CallPath opened prior binder chart chart_prior chart_reflexivity refl)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (includeTotal includeTotal_over)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeRawMemberSlotJ (MemberReader atGeometry)
open SignatureNativePrefixRawCodeElimination (methodOfRead)
open SignatureNativePrefixResolvedCodeJ (Method motiveTotal chosen_family)
open SignatureNativeRawCodeFrontend (Read CodeSlots)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)
open SignatureNativeOpenedMotiveSupport (findCarrier)
open SignatureNativeScopedGuardCertificates (storedCode)
open SignatureNativeRawMemberSlotIdentityCompiler (guardCertificate)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawLocalizedCodeJPositive (Backend)
open SignatureNativeMotiveMatching (MatchingRead)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section
set_option maxHeartbeats 1900000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {U : Universe P} {start motive method reached proof : RawTerm}
  (found : Elimination host scope start motive method reached proof) (center : Center host site U start found.first)

def opening : Substitution (opened center) site :=
  ⟨prior center, (binder (code := found.first)).forget, chart_prior center⟩

def openedCodes (slots : CodeSlots host site) (endpoint : Option (Read host (opened center) (.variable 1))) :
    CodeSlots host (opened center) where
  variableAt
    | 0 => none
    | 1 => endpoint
    | address + 2 => (slots.variableAt address).map
      (Read.retain address (opening found center) (ScopeWeakening.motive scope (binder (code := found.first))) rfl)

set_option backward.isDefEq.respectTransparency false in
def openedSupport (slots : CodeSlots host site) (previous : SupportedSlots slots) :
    SupportedSlots (openedCodes found center slots none) where
  evidence {slot} {read} foundSlot := by
    match slot with
    | 0 => cases foundSlot
    | 1 => cases foundSlot
    | address + 2 =>
      change (slots.variableAt address).map _ = some read at foundSlot
      cases stored : slots.variableAt address with
      | none => simp [stored] at foundSlot
      | some before =>
        rw [stored, Option.map_some] at foundSlot
        cases Option.some.inj foundSlot
        let known := previous.evidence stored
        exact ⟨known.inputs, known.paths⟩

section Method

variable (body : Meaning host (opened center) motive) (motion : Motions body.endpoint)

abbrev methodDisplay := reindex body.endpoint (refl center)
abbrev methodMotion := reindexMotions body.endpoint (refl center) motion

variable (selected : ValueRead (methodMotion found center body motion) host site method)
  (over : selected.index = Morphism.id site.input)

private def methodAt : ValueRead motion host site method where
  lexical := selected.lexical
  checked := selected.checked
  code := selected.code
  member := selected.member
  erased := selected.erased
  native := selected.native.thenMap (includeTotal body.endpoint motion (refl center))
  observes X := (selected.observes X).trans (congrArg (selected.native.map X).thenMap
    (ambient_universal (body.endpoint.family X) ((methodDisplay found center body).family X) ((refl center).map X) rfl)).symm

include over in
private theorem method_index : (methodAt found center body motion selected).index = refl center :=
  (congrArg selected.native.thenMap (includeTotal_over body.endpoint motion (refl center))).trans
    ((congrArg (fun map => map.thenMap (refl center)) over).trans (Morphism.ext (funext fun _ => rfl)))

/-- Reuse the reached method at the actual reflexivity fibre of the
opened code motive. The kernel preparation verifies its complete value. -/
def preparedMethod : SignatureNativePrefixResolvedCodeJ.Method found center body motion :=
  methodOfRead found center body motion (methodAt found center body motion selected)
    (method_index found center body motion selected over)

end Method

section PreparedPayload

variable (body : Meaning host (opened center) motive) (motion : Motions body.endpoint)

private abbrev data := found.fixed.premises.data

private abbrev liftMethod (X : P.models.Obj) :=
  (data found).family.family.realizedLift (chart center X) (congrArg Fibrant.family (chosen_family found center body X))

private theorem method_fits (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (data found).family.family.projection.apply ((site.chart X).thenMap (data found).method |>.apply point) =
      (chart center X).apply (((refl center).map X).apply point) :=
  ((data found).method_at ((site.chart X).apply point)).trans
    (congrArg (fun map => map.apply point) (chart_reflexivity center X)).symm

/-- The exact prepared lexical method has a unique value in the native
display over reflexivity, before testing its model and motion laws. -/
def preparedMap (X : P.models.Obj) : Map (site.input.space X) (body.endpoint.family X).family.total :=
  liftMap (liftMethod found center body X) ((refl center).map X) ((site.chart X).thenMap (data found).method)
    (method_fits found center X)

structure MethodLaws : Prop where
  natural : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (preparedMap found center body X).thenMap ((motiveTotal found center body motion).change f) =
      (site.input.change f).thenMap (preparedMap found center body Y)
  preserves : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (preparedMap found center body (P.paths f).apex).thenMap ((motiveTotal found center body motion).motion f) =
      (site.input.motion f).thenMap (applyPaths (preparedMap found center body Y))

def fromPrepared (laws : MethodLaws found center body motion) : Method found center body motion where
  value := ⟨preparedMap found center body, laws.natural, laws.preserves⟩
  over := Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    (liftMethod found center body X).lift_parameter _ _ (method_fits found center X point))
  reads X := Map.equal_of_apply_eq fun point => (liftMethod found center body X).lift_value _ _ (method_fits found center X point)

def checkMethod : Option (Method found center body motion) := by
  classical
  exact if laws : MethodLaws found center body motion then some (fromPrepared found center body motion laws) else none

theorem checkMethod_exact : (checkMethod found center body motion).isSome ↔ MethodLaws found center body motion := by
  classical
  unfold checkMethod
  split <;> simp_all

end PreparedPayload

section SlotMatching

variable (choices : Choices B host) (slots : CodeSlots host site) (supported : Option (SupportedSlots slots))

def slotMatching {source : RawTerm} (read : Read host site source) : Option (EndpointSupport P read.tree.evaluate.endpoint) :=
  (findCarrier (site := site) read.tree.evaluate.endpoint).orElse fun _ =>
    ((guardCertificate choices read).orElse fun _ => storedCode slots supported read).map
      (fun certificate => (fun {_ _ _} => certificate.support))

def matchingSlots (endpoint : SignatureNativeMotiveMatching.MatchingRead host (opened center) (.variable 1)) :
    SignatureNativeMotiveMatching.Slots host (opened center) :=
  let moved := openedCodes found center slots none
  let marked := supported.map (openedSupport found center slots)
  fun
    | 0 => none
    | 1 => some endpoint
    | address + 2 => (moved.variableAt (address + 2)).bind fun code =>
      (slotMatching choices moved marked code).map fun matching => ⟨code, matching⟩

end SlotMatching

/-- Additional checked motives use the actual endpoint and proof opening. -/
abbrev OpenedMotiveReader (host : Host.{u}) (site : Site P.paths scope) :=
  ∀ {U : Universe P} {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof)
    (center : Center host site U start found.first),
    SignatureNativeMotiveMatching.Slots host (opened center) → Option (MatchingRead host (opened center) motive)

def readOpened (extra : OpenedMotiveReader host site)
    (codes : SignatureNativeMotiveMatching.Slots host (opened center)) :
    Option (MatchingRead host (opened center) motive) :=
  (SignatureNativeMotiveMatching.read codes motive).orElse fun _ => extra found center codes

section Read

variable (path : CallPath found center) (members : MemberReader host site)

structure SupportedMotive where
  read : Read host (opened center) motive
  matching : EndpointSupport P read.tree.evaluate.endpoint

/-- Once the opened motive is read, select the ordinary reached method
at its complete reflexivity geometry and assemble the code J backend. -/
def readWith (motive : SupportedMotive found center) :
    Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint) :=
  let body := motive.read.tree.evaluate
  let motion := motive.read.tree.motions motive.read.leaves
  let checked := ((members method).bind fun stored =>
    (atGeometry (methodMotion found center body motion) stored).map fun selected =>
      preparedMethod found center body motion selected.val selected.property).orElse fun _ => checkMethod found center body motion
  match checked with
  | none => none
  | some methodRead =>
    let backend : Backend (site := site) found := ⟨U, center, body, motion, methodRead, path⟩
    some ⟨backend, motive.matching⟩

variable (choices : Choices B host) (slots : CodeSlots host site) (supported : Option (SupportedSlots slots))

/-- Read the original motive at the actual code/path binders. Intrinsic
reads and retained code slots carry matching through that exact opening. -/
def readMotive : Option (SupportedMotive found center) :=
  let openedSlots := openedCodes found center slots none
  let marked := supported.map (openedSupport found center slots)
  (choices.read openedSlots motive).bind fun read =>
    (slotMatching choices openedSlots marked read).map fun matching => ⟨read, matching⟩

def read (choices : Choices B host) (slots : CodeSlots host site) (supported : Option (SupportedSlots slots)) :
    Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint) :=
  (readMotive found center choices slots supported).bind (readWith found center path members)

end Read

end
end NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJPreparation
