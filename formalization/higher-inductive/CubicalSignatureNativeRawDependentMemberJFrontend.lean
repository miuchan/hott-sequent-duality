import CubicalSignatureNativeRawDependentMemberJ
import CubicalSignatureNativeRawMemberSlotJ
import CubicalSignatureNativeRawMotiveMethodComparison

namespace NatCubical.Glue.Sections.SignatureNativeRawDependentMemberJFrontend

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead readJ)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixBasedMotiveSite (opened)
open SignatureNativePrefixResolvedMemberJCall (RepresentedProof center accepted)
open SignatureNativePrefixNativeResolvedCall (chosen)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeRawDependentMemberMethod (methodPaths methodEndpoint)
open SignatureNativeRawMotiveMethodComparison (ObservationAlignment checkAtReflexivity readAtReflexivity
  checkAtReflexivity_replays checkAtReflexivity_exact observationAlignment_of_thin)
open SignatureNativeRawMemberSlotJ (MemberReader readCarrierWith readCarrier atGeometry atGeometry_replays alignSection
  proofReaderWith proofReader_replays compactEndpoint compactSection)
open SignatureNativeRawMemberProof (proofMotion representedProof)
open SignatureNativeRawMemberElimination (readStart)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeRawMemberSlotIdentityCompiler (readMember)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativePrefixTermExpressions (Member)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive source last proof : RawTerm} (type : CodeRead host site domain)

abbrev OpenedMotive (start : Endpoint type first) (motive : RawTerm) :=
  Σ body : Meaning host (opened type start) motive, Motions body.endpoint

/-- The checked original call retains the represented dependent motive
    and the exact native method and proof used by its evaluation. -/
structure Checked where
  start : Endpoint type first
  call : JRead host scope (center type start).start motive source last proof
  motive : OpenedMotive type start motive
  method : ValueRead (methodPaths type start motive.1 motive.2) host site source
  methodSection : method.index = Morphism.id site.input
  represented : RepresentedProof type start call

namespace Checked

variable {type} (checked : Checked (first := first) (motive := motive) (source := source) (last := last) (proof := proof) type)

def evaluate := SignatureNativeRawDependentMemberJ.evaluate type checked.start checked.call
  checked.motive.1 checked.motive.2 checked.method checked.methodSection checked.represented

theorem checks : RawTerm.elaborate host scope (.memberJ domain first motive source last proof) =
    some (accepted type checked.start checked.call).output :=
  (accepted type checked.start checked.call).checks

end Checked

variable (choices : Choices B host) (codes : CodeSlots host site) (members : Slots host site)
  (body : ∀ start : Endpoint type first, Option (OpenedMotive type start motive))

section Method

variable (start : Endpoint type first) (call : JRead host scope (center type start).start motive source last proof)
  (actual : OpenedMotive type start motive) (stored : MemberRead host site source)

/-- Try the original exact display match first. A stored method also
    works if its own universal observations respect the actual motive. -/
def readMethod : Option {read : ValueRead (methodPaths type start actual.1 actual.2) host site source //
    read.index = Morphism.id site.input} :=
  (atGeometry (methodPaths type start actual.1 actual.2) stored).orElse fun _ =>
    checkAtReflexivity type start (chosen type start call) actual.1 stored actual.2

theorem readMethod_geometry (same : stored.type.endpoint = methodEndpoint type start actual.1)
    (paths : HEq stored.paths (methodPaths type start actual.1 actual.2)) :
    readMethod type start call actual stored =
      some (alignSection stored.sectionRead.value stored.sectionRead.sectionAt same paths) := by
  simp only [readMethod, atGeometry_replays _ _ same paths, Option.orElse_some]

theorem readMethod_observed (absent : atGeometry (methodPaths type start actual.1 actual.2) stored = none)
    (aligned : ObservationAlignment type start (chosen type start call) actual.1 stored actual.2) :
    readMethod type start call actual stored =
      some (readAtReflexivity type start (chosen type start call) actual.1 stored actual.2 aligned) := by
  simp only [readMethod, absent, Option.orElse_none, checkAtReflexivity_replays _ _ _ _ _ _ aligned]

theorem readMethod_thin (thin : ∀ (X : P.models.Obj) (d : Nat),
    Function.Injective (((methodEndpoint type start actual.1).family X).family.projection.apply (d := d))) :
    (readMethod type start call actual stored).isSome := by
  cases found : atGeometry (methodPaths type start actual.1 actual.2) stored with
  | none =>
    simp only [readMethod, found, Option.orElse_none]
    exact (checkAtReflexivity_exact type start (chosen type start call) actual.1 stored actual.2).2
      (observationAlignment_of_thin type start (chosen type start call) actual.1 stored actual.2 thin)
  | some _ => simp only [readMethod, found, Option.orElse_some, Option.isSome_some]

end Method

/-- Only the motive is read under the two opened binders. The original
    endpoints, method, and proof use the reached evaluator's sections. -/
def elaborateWith (reads : MemberReader host site) :
    Option (Checked (first := first) (motive := motive) (source := source) (last := last) (proof := proof) type) := by
  classical
  exact match readCarrierWith type reads first, readCarrierWith type reads last, reads source with
  | some lower, some upper, some method =>
    (readStart type lower.val).bind fun start =>
      (readJ host scope (center type start).start motive source last proof).bind fun call =>
        (body start).bind fun motive =>
          (readMethod type start call motive method).bind fun selected =>
            (proofReaderWith type upper.val upper.property reads start call).bind fun proof =>
              if sectionAt : proof.index = Morphism.id site.input then
                some ⟨start, call, motive, selected.val, selected.property,
                  representedProof type start call upper.val upper.property proof sectionAt⟩
              else none
  | _, _, _ => none

abbrev elaborate : Option (Checked (first := first) (motive := motive) (source := source) (last := last) (proof := proof) type) :=
  elaborateWith type body (readMember choices codes members)

/-- Replay the actual child sections through the ordinary kernel call and
    its full compact proof interpretation. -/
theorem elaborateWith_replays (reads : MemberReader host site)
    {lower : {value : Member host site first // value.index = type.index}}
    {upper : {value : Member host site last // value.index = type.index}}
    (lowerRead : readCarrierWith type reads first = some lower)
    (upperRead : readCarrierWith type reads last = some upper)
    {start : Endpoint type first} (startRead : readStart type lower.val = some start)
    (call : JRead host scope (center type start).start motive source last proof)
    {openedMotive : OpenedMotive type start motive} (motiveRead : body start = some openedMotive)
    {method : MemberRead host site source} (methodRead : reads source = some method)
    {selected : {read : ValueRead (methodPaths type start openedMotive.1 openedMotive.2) host site source //
      read.index = Morphism.id site.input}}
    (foundMethod : readMethod type start call openedMotive method = some selected)
    {compact : ValueRead (proofMotion type start call upper.val upper.property) host site proof}
    (foundProof : proofReaderWith type upper.val upper.property reads start call = some compact)
    (atSite : compact.index = Morphism.id site.input) :
    elaborateWith (last := last) (proof := proof) type body reads =
      some ⟨start, call, openedMotive, selected.val, selected.property,
        representedProof type start call upper.val upper.property compact atSite⟩ := by
  classical
  simp only [elaborateWith, lowerRead, upperRead, methodRead, startRead, call.replay, motiveRead, Option.bind_some,
    foundMethod, foundProof, dite_eq_left atSite]

variable {lower : {value : Member host site first // value.index = type.index}}
  {upper : {value : Member host site last // value.index = type.index}}
  (lowerRead : readCarrier type choices codes members first = some lower)
  (upperRead : readCarrier type choices codes members last = some upper)
  {start : Endpoint type first} (startRead : readStart type lower.val = some start)
  (call : JRead host scope (center type start).start motive source last proof)
  (openedMotive : OpenedMotive type start motive) (motiveRead : body start = some openedMotive)
  {method : MemberRead host site source} (methodRead : readMember choices codes members source = some method)
  (methodFamily : method.type.endpoint = methodEndpoint type start openedMotive.1)
  (methodMotion : HEq method.paths (methodPaths type start openedMotive.1 openedMotive.2))
  {proofValue : MemberRead host site proof} (proofRead : readMember choices codes members proof = some proofValue)
  (proofFamily : proofValue.type.endpoint = compactEndpoint type upper.val upper.property start call)
  (proofPaths : HEq proofValue.paths (proofMotion type start call upper.val upper.property))

private abbrev checkedMethod := alignSection method.sectionRead.value method.sectionRead.sectionAt methodFamily methodMotion
private abbrev checkedProof := compactSection type upper.val upper.property start call proofFamily proofPaths

include lowerRead upperRead startRead motiveRead methodRead proofRead in
theorem elaborate_with_method
    {selected : {read : ValueRead (methodPaths type start openedMotive.1 openedMotive.2) host site source //
      read.index = Morphism.id site.input}}
    (foundMethod : readMethod type start call openedMotive method = some selected) :
    elaborate (source := source) (last := last) (proof := proof) type choices codes members body =
      some ⟨start, call, openedMotive, selected.val, selected.property,
        representedProof type start call upper.val upper.property (checkedProof type call proofFamily proofPaths).val
          (checkedProof type call proofFamily proofPaths).property⟩ :=
  elaborateWith_replays type body (readMember choices codes members) lowerRead upperRead startRead call motiveRead
    methodRead foundMethod
    (proofReader_replays choices codes members type upper.val upper.property start call proofRead proofFamily proofPaths).1
    (checkedProof type call proofFamily proofPaths).property

include lowerRead upperRead startRead motiveRead methodRead proofRead in
theorem elaborate_replays :
    elaborate (source := source) (last := last) (proof := proof) type choices codes members body =
      some ⟨start, call, openedMotive, (checkedMethod type openedMotive methodFamily methodMotion).val,
        (checkedMethod type openedMotive methodFamily methodMotion).property,
        representedProof type start call upper.val upper.property (checkedProof type call proofFamily proofPaths).val
          (checkedProof type call proofFamily proofPaths).property⟩ :=
  elaborate_with_method type choices codes members body lowerRead upperRead startRead call openedMotive motiveRead methodRead
    proofRead proofFamily proofPaths (readMethod_geometry type start call openedMotive method methodFamily methodMotion)

end
end NatCubical.Glue.Sections.SignatureNativeRawDependentMemberJFrontend
