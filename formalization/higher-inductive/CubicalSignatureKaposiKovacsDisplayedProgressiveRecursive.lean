import CubicalSignatureKaposiKovacsDisplayedRecursiveAtomsRuntime
import CubicalSignatureKaposiKovacsDisplayedScopedReplay
import CubicalSignatureKaposiKovacsDisplayedProofMotiveDriver
import CubicalSignatureKaposiKovacsDisplayedProofMotiveJ
import CubicalSignatureKaposiKovacsDisplayedGeneralMotiveJ
import CubicalSignatureKaposiKovacsDisplayedCodeMotiveScope
import CubicalSignatureKaposiKovacsDisplayedCodePathField
import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation
import CubicalSignatureKaposiKovacsDisplayedCompoundProductOrigin
import CubicalSignatureKaposiKovacsDisplayedPathProduct
import CubicalSignatureKaposiKovacsDisplayedReflexiveMethodSource

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Compiled selectCode noCodeIdentities compileField)
open SignatureKaposiKovacsDisplayedCodeIdentityCompiler (fromCodes)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Roots Members Stage tryLiftAtCompatible)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Codes MemberBetas MemberJs CodeBetas CodeJs CodeRules Readback readCode readMember readCodeWith readMemberWith readCodePathWith
   readMemberBeta readMemberJ readCodeBeta evaluate_member_beta_hook evaluate_member_j_hook
   evaluate_code_beta_hook evaluate_code_j_hook)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (openedScope openedErase PathInput)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (readReflexivePath read_reflexive_path_variable read_reflexive_path_miss)
open SignatureKaposiKovacsDisplayedCodePathField (DeclaredPath readDeclared)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (ProductSource ProductOrigin)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedMotiveHistory (Entry)
open SignatureKaposiKovacsDisplayedProofMotive
  (MethodBodyReads memberBetaReaderWithMethod member_beta_method_replays memberBetaReader motiveSource
   reflexiveSource readReflexiveMethod readProofBetaWith readProofJWith readOpened proofReading)
open SignatureKaposiKovacsDisplayedReflexiveMethodSource (MethodSource)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {written : RawSignature} {fields : Fields host scope written}
  {P : Context.{u}} {over : Map P scope.total} {locals : Locals host over}
  {compiled : Compiled fields over}

namespace History

variable (history : History locals compiled)

/-- Both kinds of function cursor are opened at the actual recorded
field and carried through its actual checked suffix. -/
noncomputable def roots : Roots host compiled.display.total.erase :=
  fun slot =>
    if inRange : slot < written.length then
      let chosen := (history.locate (Trace.slotIndex slot inRange)).2.2
      cast (congrArg (fun index => Option (Stage host compiled.display.total.erase (.variable index)))
        (history.slot_depth slot inRange)) chosen.openRecursiveStage
    else none

noncomputable def members : Members host compiled.display.total.erase
  | .variable slot => (history.points slot).map Reading.ofPoint
  | _ => none

noncomputable def atomCodes : Codes host compiled.display.total.erase
  | .variable slot => compiled.locals slot
  | source => history.currentCode source

noncomputable def recheckedMotiveAt {type pointSource : RawTerm}
    (annotation : CheckedCode host compiled.display.total.erase type)
    (point : LiftedMember compiled.display.total.erase annotation.code annotation.witness host pointSource)
    (methodIndex slot : Nat) : Option (Entry.OpenedResult annotation point slot) :=
  if inRange : methodIndex < written.length then
    let index := Trace.slotIndex methodIndex inRange
    let reference := (history.locate index).2.2
    (history.motiveAt index).bind fun entry => reference.recheckMotive entry annotation point slot
  else none

theorem recheckedMotiveAt_of_entry {type pointSource : RawTerm}
    (annotation : CheckedCode host compiled.display.total.erase type)
    (point : LiftedMember compiled.display.total.erase annotation.code annotation.witness host pointSource)
    {methodIndex slot : Nat} (inRange : methodIndex < written.length)
    {entry : Entry host (history.locate (Trace.slotIndex methodIndex inRange)).2.2.field.over
      (history.locate (Trace.slotIndex methodIndex inRange)).2.2.field.written}
    (recorded : history.motiveAt (Trace.slotIndex methodIndex inRange) = some entry) :
    history.recheckedMotiveAt annotation point methodIndex slot =
      (history.locate (Trace.slotIndex methodIndex inRange)).2.2.recheckMotive entry annotation point slot := by
  unfold recheckedMotiveAt
  rw [dite_eq_left inRange]
  dsimp only
  rw [recorded, Option.bind_some]

noncomputable def recordedMotiveReads : MethodBodyReads host compiled.display.total.erase :=
  fun {_ _ methodSource} annotation point _ slot =>
    match methodSource with
    | .variable methodIndex => history.recheckedMotiveAt annotation point methodIndex slot
    | _ => none

private noncomputable def motiveEnvironment : Environment host compiled.display.total.erase :=
  ⟨compiled.locals, readCode history.roots history.atomCodes history.members⟩

open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening) in
/-- Open the actual endpoint and proof binders, then read the motive
using the inherited declarations and the two new displayed inputs. -/
noncomputable def readMotiveBody {type pointSource : RawTerm}
    (annotation : CheckedCode host compiled.display.total.erase type)
    (point : LiftedMember compiled.display.total.erase annotation.code annotation.witness host pointSource)
    (motive : RawTerm) :
    Option (CheckedCode host (scope := opened annotation point) (eraseOpening annotation point) motive) :=
  readOpened annotation point history.motiveEnvironment history.roots history.members
    (proofReading annotation point) motive

noncomputable def generalMotiveReads : MemberBetas host compiled.display.total.erase :=
  fun annotation selected method motive => do
    let point ← tryLiftAtCompatible annotation selected
    let body ← history.readMotiveBody annotation point motive
    SignatureKaposiKovacsDisplayedGeneralMotive.readBeta annotation point body method

noncomputable def compoundMotiveReads : MemberBetas host compiled.display.total.erase :=
  fun domain point method motive =>
    (memberBetaReaderWithMethod history.recordedMotiveReads domain point method motive).orElse fun _ =>
      memberBetaReader history.motiveEnvironment history.roots history.members domain point method motive

noncomputable def proofMotiveReads : MemberBetas host compiled.display.total.erase :=
  fun domain point method motive =>
    (history.compoundMotiveReads domain point method motive).orElse fun _ =>
      history.generalMotiveReads domain point method motive

open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening) in
theorem proofMotiveReads_ofOpened {type pointSource methodSource motive : RawTerm}
    (annotation : CheckedCode host compiled.display.total.erase type)
    (selected : Reading host compiled.display.total.erase pointSource)
    (method : Reading host compiled.display.total.erase methodSource)
    {point : LiftedMember compiled.display.total.erase annotation.code annotation.witness host pointSource}
    (pointRead : tryLiftAtCompatible annotation selected = some point)
    {body : CheckedCode host (scope := opened annotation point) (eraseOpening annotation point) motive}
    (bodyRead : history.readMotiveBody annotation point motive = some body)
    (compound : history.compoundMotiveReads annotation selected method motive = none)
    {result : Reading host compiled.display.total.erase (.memberBeta type pointSource motive methodSource)}
    (found : SignatureKaposiKovacsDisplayedGeneralMotive.readBeta annotation point body method = some result) :
    history.proofMotiveReads annotation selected method motive = some result := by
  simp only [proofMotiveReads, compound, Option.orElse_none, generalMotiveReads, Option.bind_eq_bind,
    pointRead, Option.bind_some, bodyRead, found]

theorem proofMotiveReads_ofRecorded {type pointSource : RawTerm} {methodIndex slot : Nat}
    (annotation : CheckedCode host compiled.display.total.erase type)
    (selected : Reading host compiled.display.total.erase pointSource)
    (method : Reading host compiled.display.total.erase (.variable methodIndex))
    {point : LiftedMember compiled.display.total.erase annotation.code annotation.witness host pointSource}
    (pointRead : tryLiftAtCompatible annotation selected = some point)
    {result : Reading host compiled.display.total.erase (.memberBeta type pointSource (motiveSource slot) (.variable methodIndex))}
    (found : readProofBetaWith annotation point method (history.recheckedMotiveAt annotation point methodIndex slot) =
      some result) :
    history.proofMotiveReads annotation selected method (motiveSource slot) = some result := by
  unfold proofMotiveReads compoundMotiveReads
  rw [member_beta_method_replays annotation point method history.recordedMotiveReads selected pointRead found]
  rfl

noncomputable def compoundMotiveCalls : MemberJs host compiled.display.total.erase :=
  fun annotation selected method motive endpoint proof =>
    match motive with
    | .positiveApply (.positiveApply (.variable (slot+2)) (.variable 1)) (.variable 0) => do
      let point ← tryLiftAtCompatible annotation selected
      let reached ← endpoint ()
      let path ← proof ()
      let recorded := history.recordedMotiveReads annotation point method slot
      (readProofJWith annotation point method recorded reached path).orElse fun _ =>
        readProofJWith annotation point method
          (history.readMotiveBody annotation point (motiveSource slot)) reached path
    | _ => none

noncomputable def generalMotiveCalls : MemberJs host compiled.display.total.erase :=
  fun annotation selected method motive endpoint proof => do
    let point ← tryLiftAtCompatible annotation selected
    let body ← history.readMotiveBody annotation point motive
    let reached ← endpoint ()
    let path ← proof ()
    SignatureKaposiKovacsDisplayedGeneralMotive.readJ annotation point body method reached path

/-- The actual endpoint and proof use the same recursive readings as
the surrounding expression. Prefer a recorded checked motive. -/
noncomputable def proofMotiveCalls : MemberJs host compiled.display.total.erase :=
  fun annotation selected method motive endpoint proof =>
    (history.compoundMotiveCalls annotation selected method motive endpoint proof).orElse fun _ =>
      history.generalMotiveCalls annotation selected method motive endpoint proof

open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening) in
theorem proofMotiveCalls_ofOpened {type pointSource methodSource motive endpointSource proofSource : RawTerm}
    (annotation : CheckedCode host compiled.display.total.erase type)
    (selected : Reading host compiled.display.total.erase pointSource)
    (method : Reading host compiled.display.total.erase methodSource)
    (endpoint : Reading host compiled.display.total.erase endpointSource)
    (proof : Reading host compiled.display.total.erase proofSource)
    {point : LiftedMember compiled.display.total.erase annotation.code annotation.witness host pointSource}
    (pointRead : tryLiftAtCompatible annotation selected = some point)
    {body : CheckedCode host (scope := opened annotation point) (eraseOpening annotation point) motive}
    (bodyRead : history.readMotiveBody annotation point motive = some body)
    (compound : history.compoundMotiveCalls annotation selected method motive (fun _ => some endpoint)
      (fun _ => some proof) = none)
    {result : Reading host compiled.display.total.erase (.memberJ type pointSource motive methodSource endpointSource proofSource)}
    (found : SignatureKaposiKovacsDisplayedGeneralMotive.readJ annotation point body method endpoint proof = some result) :
    history.proofMotiveCalls annotation selected method motive (fun _ => some endpoint) (fun _ => some proof) = some result := by
  simp only [proofMotiveCalls, compound, Option.orElse_none, generalMotiveCalls, Option.bind_eq_bind,
    pointRead, Option.bind_some, bodyRead, found]

theorem proofMotiveCalls_ofRecorded {type pointSource endpointSource proofSource : RawTerm} {methodIndex slot : Nat}
    (annotation : CheckedCode host compiled.display.total.erase type)
    (selected : Reading host compiled.display.total.erase pointSource)
    (method : Reading host compiled.display.total.erase (.variable methodIndex))
    (endpoint : Reading host compiled.display.total.erase endpointSource)
    (proof : Reading host compiled.display.total.erase proofSource)
    {point : LiftedMember compiled.display.total.erase annotation.code annotation.witness host pointSource}
    (pointRead : tryLiftAtCompatible annotation selected = some point)
    {result : Reading host compiled.display.total.erase
      (.memberJ type pointSource (motiveSource slot) (.variable methodIndex) endpointSource proofSource)}
    (found : readProofJWith annotation point method (history.recheckedMotiveAt annotation point methodIndex slot) endpoint proof =
      some result) :
    history.proofMotiveCalls annotation selected method (motiveSource slot) (fun _ => some endpoint) (fun _ => some proof) =
      some result := by
  unfold proofMotiveCalls compoundMotiveCalls SignatureKaposiKovacsDisplayedProofMotive.motiveSource
    SignatureKaposiKovacsDisplayedProofMotive.firstApplication
  simp only [Option.bind_eq_bind, pointRead, Option.bind_some, recordedMotiveReads, found]
  rfl

noncomputable def readCodeMotiveBody {source : RawTerm} (domain : CheckedCode host compiled.display.total.erase source)
    (motive : RawTerm) : Option (CheckedCode host (scope := openedScope domain) (openedErase domain) motive) :=
  SignatureKaposiKovacsDisplayedCodeMotiveScope.readOpened domain history.motiveEnvironment history.roots history.members motive

noncomputable def codeMotiveBetas : CodeBetas host compiled.display.total.erase :=
  fun domain method motive => do
    let body ← history.readCodeMotiveBody domain motive
    SignatureKaposiKovacsDisplayedGeneralCodeMotive.readBeta domain body method

/-- Recover a path when the recorded field agrees with the canonical
code-identity display from its existing endpoint readings. -/
noncomputable def canonicalCodePath {other : OtherCodes host} {identities : CodeIdentities host}
    {last : Scope.{u}} {Q : Context.{u}} {erase : Map Q last.total}
    (reference : FieldSuffix other identities last Q erase) :
    Option (DeclaredPath (host := host) (over := erase) (.variable reference.rest.length)) := by
  classical
  let field := reference.field
  exact if accepted : compileField other (fromCodes other) field.locals (Recipe.ofDerives field.source) = some field.generated then
    readDeclared other ⟨⟨field.scope, field.context, field.over, field.locals, field.written, field.type,
      field.source, field.generated, accepted⟩, reference.rest, reference.original, reference.displayed,
      reference.nativeEnd, reference.displayedEnd, reference.erasure⟩
  else none

theorem canonicalCodePath_replays {other : OtherCodes host}
    {last : Scope.{u}} {Q : Context.{u}} {erase : Map Q last.total}
    (reference : FieldSuffix other (fromCodes other) last Q erase) :
    canonicalCodePath reference = readDeclared other reference := by
  unfold canonicalCodePath
  rw [dite_eq_left reference.field.accepted]

noncomputable def declaredCodePathAt (slot : Nat) :
    Option (DeclaredPath (host := host) (over := compiled.display.total.erase) (.variable slot)) :=
  if present : slot < written.length then
    let reference := (history.locate (Trace.slotIndex slot present)).2.2
    (canonicalCodePath reference).map (cast (congrArg
      (fun index => DeclaredPath (host := host) (over := compiled.display.total.erase) (.variable index))
      (history.slot_depth slot present)))
  else none

theorem declaredCodePathAt_replays (slot : Nat) (present : slot < written.length)
    {value : DeclaredPath (host := host) (over := compiled.display.total.erase)
      (.variable (history.locate (Trace.slotIndex slot present)).2.2.rest.length)}
    (found : canonicalCodePath ((history.locate (Trace.slotIndex slot present)).2.2) = some value) :
    history.declaredCodePathAt slot = some (cast (congrArg
      (fun index => DeclaredPath (host := host) (over := compiled.display.total.erase) (.variable index))
      (history.slot_depth slot present)) value) := by
  unfold declaredCodePathAt
  rw [dite_eq_left present]
  dsimp only
  rw [found, Option.map_some]

noncomputable def codePathInput {source endpointSource : RawTerm}
    (domain : CheckedCode host compiled.display.total.erase source)
    (endpoint : CheckedCode host compiled.display.total.erase endpointSource)
    (proof : RawTerm) : Option (PathInput domain endpoint proof) :=
  (readReflexivePath domain endpoint proof).orElse fun _ =>
    match proof with
    | .variable slot => (history.declaredCodePathAt slot).bind (fun selected => selected.checkInput domain endpoint)
    | _ => none

theorem codePathInput_of_declared {source endpointSource : RawTerm} {slot : Nat}
    (domain : CheckedCode host compiled.display.total.erase source)
    (endpoint : CheckedCode host compiled.display.total.erase endpointSource)
    {selected : DeclaredPath (host := host) (over := compiled.display.total.erase) (.variable slot)}
    (found : history.declaredCodePathAt slot = some selected) :
    history.codePathInput domain endpoint (.variable slot) = selected.checkInput domain endpoint := by
  unfold codePathInput
  rw [read_reflexive_path_variable, Option.orElse_none]
  change (history.declaredCodePathAt slot).bind (fun path => path.checkInput domain endpoint) = _
  rw [found, Option.bind_some]

theorem codePathInput_application {source endpointSource proof : RawTerm}
    (domain : CheckedCode host compiled.display.total.erase source)
    (endpoint : CheckedCode host compiled.display.total.erase endpointSource)
    (application : (∃ fn n, proof = .externalApply fn n) ∨ (∃ fn arg, proof = .positiveApply fn arg)) :
    history.codePathInput domain endpoint proof = none := by
  rcases application with ⟨fn, n, rfl⟩ | ⟨fn, arg, rfl⟩ <;>
    (unfold codePathInput
     rw [read_reflexive_path_miss domain endpoint (fun wrong => RawTerm.noConfusion wrong)]
     rfl)

/-- The proof child of a universe eliminator can be a saturated
application in the same recursive evaluator. -/
noncomputable def codeMotiveCallsWith : CodeJs host compiled.display.total.erase :=
  fun domain method endpoint motive proof readProof => do
    let body ← history.readCodeMotiveBody domain motive
    let input ← (history.codePathInput domain endpoint proof).orElse fun _ =>
      (readProof ()).bind (fun path => path.checkInput domain endpoint)
    SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ domain body method endpoint input

noncomputable def codeMotiveCalls {source methodSource endpointSource : RawTerm}
    (domain : CheckedCode host compiled.display.total.erase source)
    (method : Reading host compiled.display.total.erase methodSource)
    (endpoint : CheckedCode host compiled.display.total.erase endpointSource) (motive proof : RawTerm) :
    Option (Reading host compiled.display.total.erase (.codeJ source motive methodSource endpointSource proof)) :=
  history.codeMotiveCallsWith domain method endpoint motive proof (fun _ => none)

noncomputable def codeMotiveRules : CodeRules host compiled.display.total.erase :=
  { beta := history.codeMotiveBetas, elim := history.codeMotiveCallsWith }

noncomputable def appliedCodePath (source : RawTerm) :
    Option (DeclaredPath (host := host) (over := compiled.display.total.erase) source) :=
  readCodePathWith history.roots history.atomCodes history.members history.proofMotiveReads
    source history.proofMotiveCalls history.codeMotiveRules

theorem codeMotiveBetas_ofOpened {source methodSource motive : RawTerm}
    (domain : CheckedCode host compiled.display.total.erase source)
    (method : Reading host compiled.display.total.erase methodSource)
    {body : CheckedCode host (scope := openedScope domain) (openedErase domain) motive}
    (bodyRead : history.readCodeMotiveBody domain motive = some body)
    {result : Reading host compiled.display.total.erase (.codeBeta source motive methodSource)}
    (computed : SignatureKaposiKovacsDisplayedGeneralCodeMotive.readBeta domain body method = some result) :
    history.codeMotiveBetas domain method motive = some result := by
  unfold codeMotiveBetas
  simp only [Option.bind_eq_bind, bodyRead, Option.bind_some, computed]

theorem codeMotiveCalls_ofPath {source methodSource motive endpointSource proof : RawTerm}
    (domain : CheckedCode host compiled.display.total.erase source)
    (method : Reading host compiled.display.total.erase methodSource)
    (endpoint : CheckedCode host compiled.display.total.erase endpointSource)
    {body : CheckedCode host (scope := openedScope domain) (openedErase domain) motive}
    (bodyRead : history.readCodeMotiveBody domain motive = some body)
    {input : PathInput domain endpoint proof}
    (pathRead : history.codePathInput domain endpoint proof = some input)
    {result : Reading host compiled.display.total.erase (.codeJ source motive methodSource endpointSource proof)}
    (computed : SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ domain body method endpoint input = some result) :
    history.codeMotiveCalls domain method endpoint motive proof = some result := by
  unfold codeMotiveCalls codeMotiveCallsWith
  simp only [Option.bind_eq_bind, bodyRead, Option.bind_some, pathRead, Option.orElse_some, computed]

theorem codeMotiveCallsWith_ofApplied {source methodSource motive endpointSource proof : RawTerm}
    (domain : CheckedCode host compiled.display.total.erase source)
    (method : Reading host compiled.display.total.erase methodSource)
    (endpoint : CheckedCode host compiled.display.total.erase endpointSource)
    {body : CheckedCode host (scope := openedScope domain) (openedErase domain) motive}
    (bodyRead : history.readCodeMotiveBody domain motive = some body)
    (atomic : history.codePathInput domain endpoint proof = none)
    (readProof : Unit → Option (DeclaredPath (host := host) (over := compiled.display.total.erase) proof))
    {path : DeclaredPath (host := host) (over := compiled.display.total.erase) proof}
    (pathRead : readProof () = some path)
    {input : PathInput domain endpoint proof}
    (checkedPath : path.checkInput domain endpoint = some input)
    {result : Reading host compiled.display.total.erase (.codeJ source motive methodSource endpointSource proof)}
    (computed : SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ domain body method endpoint input = some result) :
    history.codeMotiveCallsWith domain method endpoint motive proof readProof = some result := by
  unfold codeMotiveCallsWith
  simp only [Option.bind_eq_bind, bodyRead, Option.bind_some, atomic, Option.orElse_none, pathRead, checkedPath, computed]

theorem codeMotiveCallsWith_ofAtomic {source methodSource motive endpointSource proof : RawTerm}
    (domain : CheckedCode host compiled.display.total.erase source)
    (method : Reading host compiled.display.total.erase methodSource)
    (endpoint : CheckedCode host compiled.display.total.erase endpointSource)
    (readProof : Unit → Option (DeclaredPath (host := host) (over := compiled.display.total.erase) proof))
    {result : Reading host compiled.display.total.erase (.codeJ source motive methodSource endpointSource proof)}
    (computed : history.codeMotiveCalls domain method endpoint motive proof = some result) :
    history.codeMotiveCallsWith domain method endpoint motive proof readProof = some result := by
  unfold codeMotiveCalls codeMotiveCallsWith at computed
  unfold codeMotiveCallsWith
  cases atomic : history.codePathInput domain endpoint proof with
  | none =>
    obtain ⟨body, _, found⟩ := Option.bind_eq_some_iff.mp computed
    rw [atomic] at found
    cases found
  | some input =>
    rw [atomic] at computed
    exact computed

theorem codeMotiveCalls_ofOpened {source methodSource motive endpointSource proof : RawTerm}
    (domain : CheckedCode host compiled.display.total.erase source)
    (method : Reading host compiled.display.total.erase methodSource)
    (endpoint : CheckedCode host compiled.display.total.erase endpointSource)
    {body : CheckedCode host (scope := openedScope domain) (openedErase domain) motive}
    (bodyRead : history.readCodeMotiveBody domain motive = some body)
    {input : PathInput domain endpoint proof}
    (pathRead : readReflexivePath domain endpoint proof = some input)
    {result : Reading host compiled.display.total.erase (.codeJ source motive methodSource endpointSource proof)}
    (computed : SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ domain body method endpoint input = some result) :
    history.codeMotiveCalls domain method endpoint motive proof = some result := by
  apply history.codeMotiveCalls_ofPath domain method endpoint bodyRead _ computed
  unfold codePathInput
  rw [pathRead]
  rfl

/-- Recover the product body from the field selected by the same
de Bruijn slot as the function. -/
noncomputable def declaredProductAt (slot : Nat) : Option ProductSource :=
  if present : slot < written.length then
    ProductSource.ofFieldSuffix (history.locate (Trace.slotIndex slot present)).2.2 0
  else none

theorem declaredProductAt_replays (slot : Nat) (present : slot < written.length)
    {source : ProductSource}
    (found : ProductSource.ofFieldSuffix (history.locate (Trace.slotIndex slot present)).2.2 0 = some source) :
    history.declaredProductAt slot = some source := by
  unfold declaredProductAt
  rw [dite_eq_left present]
  exact found

/-- Locate the typed product and its predicate at the source of the
actual selected field. The lexical suffix never reforms that product. -/
noncomputable def declaredProductOriginAt (slot : Nat) : Option (ProductOrigin host) :=
  if present : slot < written.length then
    let located := history.locate (Trace.slotIndex slot present)
    (ProductOrigin.ofFieldSuffix located.2.2).orElse fun _ =>
      ProductOrigin.ofCompoundFieldSuffix located.1 located.2.1 located.2.2
  else none

theorem declaredProductOriginAt_replays (slot : Nat) (present : slot < written.length)
    {origin : ProductOrigin host}
    (found : ProductOrigin.ofFieldSuffix (history.locate (Trace.slotIndex slot present)).2.2 = some origin) :
    history.declaredProductOriginAt slot = some origin := by
  simp only [declaredProductOriginAt, dite_eq_left present, found, Option.orElse_some]

/-- The actual terminal plan serves as a fallback when the selected declaration is a large spine. -/
theorem declaredProductOriginAt_compound_replays (slot : Nat) (present : slot < written.length)
    {origin : ProductOrigin host}
    (direct : ProductOrigin.ofFieldSuffix (history.locate (Trace.slotIndex slot present)).2.2 = none)
    (found : let located := history.locate (Trace.slotIndex slot present)
      ProductOrigin.ofCompoundFieldSuffix located.1 located.2.1 located.2.2 = some origin) :
    history.declaredProductOriginAt slot = some origin := by
  simp only [declaredProductOriginAt, dite_eq_left present, direct, Option.orElse_none]
  exact found

noncomputable def scopedReader : SignatureKaposiKovacsDisplayedScopedEvaluation.Reader host compiled.display.total.erase where
  environment := history.motiveEnvironment
  roots := history.roots
  members := history.members
  paths := fun
    | .variable slot => history.declaredCodePathAt slot
    | _ => none
  productSources := history.declaredProductAt
  productOrigins := history.declaredProductOriginAt

/-- Applications, annotated member identities and reflexivity share
one source recursion rooted at the actual accepted fields. -/
noncomputable def codeExpression (source : RawTerm) :
    Option (CheckedCode host compiled.display.total.erase source) :=
  (readCode history.roots history.atomCodes history.members source).orElse fun _ =>
    (readCodeWith history.roots history.atomCodes history.members history.proofMotiveReads source history.proofMotiveCalls
      history.codeMotiveRules).orElse fun _ =>
      SignatureKaposiKovacsDisplayedScopedEvaluation.readCode (sizeOf source) history.scopedReader source

noncomputable def memberExpression (source : RawTerm) :
    Option (Reading host compiled.display.total.erase source) :=
  (readMember history.roots history.atomCodes history.members source).orElse fun _ =>
    (readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads source history.proofMotiveCalls
      history.codeMotiveRules).orElse fun _ =>
      SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (sizeOf source) history.scopedReader source

theorem codeExpression_ofBase {source : RawTerm} {selected : CheckedCode host compiled.display.total.erase source}
    (found : readCode history.roots history.atomCodes history.members source = some selected) :
    history.codeExpression source = some selected := by
  unfold codeExpression
  rw [found]
  rfl

theorem memberExpression_ofBase {source : RawTerm} {selected : Reading host compiled.display.total.erase source}
    (found : readMember history.roots history.atomCodes history.members source = some selected) :
    history.memberExpression source = some selected := by
  unfold memberExpression
  rw [found]
  rfl

theorem memberExpression_ofRules {source : RawTerm} {selected : Reading host compiled.display.total.erase source}
    (base : readMember history.roots history.atomCodes history.members source = none)
    (found : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads source
      history.proofMotiveCalls history.codeMotiveRules = some selected) :
    history.memberExpression source = some selected := by
  unfold memberExpression
  rw [base, Option.orElse_none, found]
  rfl

theorem memberExpression_ofScoped {source : RawTerm} {selected : Reading host compiled.display.total.erase source}
    (base : readMember history.roots history.atomCodes history.members source = none)
    (current : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads source
      history.proofMotiveCalls history.codeMotiveRules = none)
    (found : SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (sizeOf source) history.scopedReader source = some selected) :
    history.memberExpression source = some selected := by
  unfold memberExpression
  rw [base, Option.orElse_none, current, Option.orElse_none, found]

/-- Replay a compound product application through the default history reader's checked scoped branch. -/
theorem memberExpression_ofCompoundProduct {function : RawTerm} {token slot : Nat}
    {steps : List SignatureKaposiKovacsDisplayedRecursiveArgument.Argument} {origin : ProductOrigin host}
    (input : ProductOrigin.Input origin compiled.display.total.erase function)
    {value : Reading host compiled.display.total.erase (.infinitaryApply function token)}
    (compound : ∀ index, function ≠ .variable index)
    (parsed : SignatureKaposiKovacsDisplayedRecursiveArgument.parse function = some (slot, steps))
    (retained : history.declaredProductOriginAt slot = some origin)
    (functionRead : SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (sizeOf (RawTerm.infinitaryApply function token))
      history.scopedReader function = some input.reading)
    (applied : input.readApplication token = some value)
    (base : readMember history.roots history.atomCodes history.members (.infinitaryApply function token) = none)
    (current : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads
      (.infinitaryApply function token) history.proofMotiveCalls history.codeMotiveRules = none) :
    history.memberExpression (.infinitaryApply function token) = some value := by
  apply history.memberExpression_ofScoped base current
  exact SignatureKaposiKovacsDisplayedScopedEvaluation.readMember_infinitaryApply_of_compound history.scopedReader
    (sizeOf (RawTerm.infinitaryApply function token)) input compound parsed retained functionRead applied

theorem memberExpression_ofMemberBeta {type point method motive : RawTerm}
    {domain : CheckedCode host compiled.display.total.erase type}
    {start : Reading host compiled.display.total.erase point}
    {checkedMethod : Reading host compiled.display.total.erase method}
    {selected : Reading host compiled.display.total.erase (.memberBeta type point motive method)}
    (base : readMember history.roots history.atomCodes history.members (.memberBeta type point motive method) = none)
    (typeRead : readCodeWith history.roots history.atomCodes history.members history.proofMotiveReads type history.proofMotiveCalls history.codeMotiveRules = some domain)
    (pointRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads point history.proofMotiveCalls history.codeMotiveRules = some start)
    (methodRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads method history.proofMotiveCalls history.codeMotiveRules = some checkedMethod)
    (builtIn : readMemberBeta history.roots history.atomCodes domain start checkedMethod motive = none)
    (found : history.proofMotiveReads domain start checkedMethod motive = some selected) :
    history.memberExpression (.memberBeta type point motive method) = some selected := by
  exact history.memberExpression_ofRules base (congrArg (fun outcome => outcome.bind Readback.asMember)
    (evaluate_member_beta_hook _ _ _ _ typeRead pointRead methodRead builtIn found))

theorem memberExpression_ofProofMotive {type point method : RawTerm} {slot : Nat}
    {domain : CheckedCode host compiled.display.total.erase type}
    {start : Reading host compiled.display.total.erase point}
    {checkedMethod : Reading host compiled.display.total.erase method}
    {selected : Reading host compiled.display.total.erase
      (.memberBeta type point (SignatureKaposiKovacsDisplayedProofMotive.motiveSource slot) method)}
    (base : readMember history.roots history.atomCodes history.members
      (.memberBeta type point (SignatureKaposiKovacsDisplayedProofMotive.motiveSource slot) method) = none)
    (typeRead : readCodeWith history.roots history.atomCodes history.members history.proofMotiveReads type history.proofMotiveCalls history.codeMotiveRules = some domain)
    (pointRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads point history.proofMotiveCalls history.codeMotiveRules = some start)
    (methodRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads method history.proofMotiveCalls history.codeMotiveRules = some checkedMethod)
    (found : history.proofMotiveReads domain start checkedMethod (SignatureKaposiKovacsDisplayedProofMotive.motiveSource slot) =
      some selected) :
    history.memberExpression (.memberBeta type point (SignatureKaposiKovacsDisplayedProofMotive.motiveSource slot) method) =
      some selected :=
    history.memberExpression_ofMemberBeta base typeRead pointRead methodRead rfl found

theorem memberExpression_ofMemberJ {type point method motive endpoint proof : RawTerm}
    {domain : CheckedCode host compiled.display.total.erase type}
    {start : Reading host compiled.display.total.erase point} {checkedMethod : Reading host compiled.display.total.erase method}
    {reached : Reading host compiled.display.total.erase endpoint} {path : Reading host compiled.display.total.erase proof}
    {selected : Reading host compiled.display.total.erase (.memberJ type point motive method endpoint proof)}
    (base : readMember history.roots history.atomCodes history.members
      (.memberJ type point motive method endpoint proof) = none)
    (typeRead : readCodeWith history.roots history.atomCodes history.members history.proofMotiveReads type history.proofMotiveCalls history.codeMotiveRules = some domain)
    (pointRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads point history.proofMotiveCalls history.codeMotiveRules = some start)
    (methodRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads method history.proofMotiveCalls history.codeMotiveRules = some checkedMethod)
    (endpointRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads endpoint history.proofMotiveCalls history.codeMotiveRules = some reached)
    (proofRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads proof history.proofMotiveCalls history.codeMotiveRules = some path)
    (builtIn : readMemberJ history.atomCodes domain start checkedMethod motive endpoint proof
      (fun _ => some reached) (fun _ => some path) = none)
    (found : history.proofMotiveCalls domain start checkedMethod motive (fun _ => some reached) (fun _ => some path) = some selected) :
    history.memberExpression (.memberJ type point motive method endpoint proof) = some selected := by
  exact history.memberExpression_ofRules base (congrArg (fun outcome => outcome.bind Readback.asMember)
    (evaluate_member_j_hook _ _ _ _ _ typeRead pointRead methodRead endpointRead proofRead builtIn found))

theorem memberExpression_ofProofJ {type point method endpoint proof : RawTerm} {slot : Nat}
    {domain : CheckedCode host compiled.display.total.erase type}
    {start : Reading host compiled.display.total.erase point} {checkedMethod : Reading host compiled.display.total.erase method}
    {reached : Reading host compiled.display.total.erase endpoint} {path : Reading host compiled.display.total.erase proof}
    {selected : Reading host compiled.display.total.erase (.memberJ type point (motiveSource slot) method endpoint proof)}
    (base : readMember history.roots history.atomCodes history.members
      (.memberJ type point (motiveSource slot) method endpoint proof) = none)
    (typeRead : readCodeWith history.roots history.atomCodes history.members history.proofMotiveReads type history.proofMotiveCalls history.codeMotiveRules = some domain)
    (pointRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads point history.proofMotiveCalls history.codeMotiveRules = some start)
    (methodRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads method history.proofMotiveCalls history.codeMotiveRules = some checkedMethod)
    (endpointRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads endpoint history.proofMotiveCalls history.codeMotiveRules = some reached)
    (proofRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads proof history.proofMotiveCalls history.codeMotiveRules = some path)
    (found : history.proofMotiveCalls domain start checkedMethod (motiveSource slot) (fun _ => some reached) (fun _ => some path) = some selected) :
    history.memberExpression (.memberJ type point (motiveSource slot) method endpoint proof) = some selected :=
  history.memberExpression_ofMemberJ base typeRead pointRead methodRead endpointRead proofRead rfl found

theorem memberExpression_ofCodeBeta {source motive method : RawTerm}
    {domain : CheckedCode host compiled.display.total.erase source}
    {checkedMethod : Reading host compiled.display.total.erase method}
    {selected : Reading host compiled.display.total.erase (.codeBeta source motive method)}
    (base : readMember history.roots history.atomCodes history.members (.codeBeta source motive method) = none)
    (pointRead : readCodeWith history.roots history.atomCodes history.members history.proofMotiveReads
      source history.proofMotiveCalls history.codeMotiveRules = some domain)
    (methodRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads
      method history.proofMotiveCalls history.codeMotiveRules = some checkedMethod)
    (builtIn : readCodeBeta domain checkedMethod motive = none)
    (found : history.codeMotiveBetas domain checkedMethod motive = some selected) :
    history.memberExpression (.codeBeta source motive method) = some selected := by
  exact history.memberExpression_ofRules base (congrArg (fun outcome => outcome.bind Readback.asMember)
    (evaluate_code_beta_hook _ _ _ _ _ history.codeMotiveRules pointRead methodRead builtIn found))

theorem memberExpression_ofCodeJWith {source motive method endpoint proof : RawTerm}
    {domain : CheckedCode host compiled.display.total.erase source}
    {checkedMethod : Reading host compiled.display.total.erase method}
    {reached : CheckedCode host compiled.display.total.erase endpoint}
    {selected : Reading host compiled.display.total.erase (.codeJ source motive method endpoint proof)}
    (base : readMember history.roots history.atomCodes history.members (.codeJ source motive method endpoint proof) = none)
    (pointRead : readCodeWith history.roots history.atomCodes history.members history.proofMotiveReads
      source history.proofMotiveCalls history.codeMotiveRules = some domain)
    (methodRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads
      method history.proofMotiveCalls history.codeMotiveRules = some checkedMethod)
    (endpointRead : readCodeWith history.roots history.atomCodes history.members history.proofMotiveReads
      endpoint history.proofMotiveCalls history.codeMotiveRules = some reached)
    (found : history.codeMotiveCallsWith domain checkedMethod reached motive proof
      (fun _ => history.appliedCodePath proof) = some selected) :
    history.memberExpression (.codeJ source motive method endpoint proof) = some selected := by
  exact history.memberExpression_ofRules base (congrArg (fun outcome => outcome.bind Readback.asMember)
    (evaluate_code_j_hook _ _ _ _ _ history.codeMotiveRules pointRead methodRead endpointRead found))

theorem memberExpression_ofCodeJ {source motive method endpoint proof : RawTerm}
    {domain : CheckedCode host compiled.display.total.erase source}
    {checkedMethod : Reading host compiled.display.total.erase method}
    {reached : CheckedCode host compiled.display.total.erase endpoint}
    {selected : Reading host compiled.display.total.erase (.codeJ source motive method endpoint proof)}
    (base : readMember history.roots history.atomCodes history.members (.codeJ source motive method endpoint proof) = none)
    (pointRead : readCodeWith history.roots history.atomCodes history.members history.proofMotiveReads
      source history.proofMotiveCalls history.codeMotiveRules = some domain)
    (methodRead : readMemberWith history.roots history.atomCodes history.members history.proofMotiveReads
      method history.proofMotiveCalls history.codeMotiveRules = some checkedMethod)
    (endpointRead : readCodeWith history.roots history.atomCodes history.members history.proofMotiveReads
      endpoint history.proofMotiveCalls history.codeMotiveRules = some reached)
    (found : history.codeMotiveCalls domain checkedMethod reached motive proof = some selected) :
    history.memberExpression (.codeJ source motive method endpoint proof) = some selected :=
  history.memberExpression_ofCodeJWith base pointRead methodRead endpointRead
    (history.codeMotiveCallsWith_ofAtomic domain checkedMethod reached _ found)

end History

namespace State

variable (state : State locals)

/-- Supply a checked reflexive code at the exact prefix and source
for which it was read. -/
noncomputable def motiveMethodReader {source : RawTerm}
    (code : CheckedCode host state.compiled.display.total.erase source) : OtherCodes host := by
  classical
  exact Trace.atScope state.compiled.display.total.erase fun requested =>
    if same : source = requested then
      some (cast (congrArg (CheckedCode host state.compiled.display.total.erase) same) code)
    else none

theorem motiveMethodReader_here {source : RawTerm}
    (code : CheckedCode host state.compiled.display.total.erase source) :
    state.motiveMethodReader code state.compiled.locals source = some code := by
  classical
  unfold motiveMethodReader
  rw [Trace.atScope_here, dite_eq_left rfl]
  rfl

noncomputable def advanceMotiveMethodAt (slot : Nat) (typeSource pointSource : RawTerm) : Option (State locals) := do
  let annotation ← state.accepted.codeExpression typeSource
  let selected ← state.accepted.memberExpression pointSource
  let point ← tryLiftAtCompatible annotation selected
  let environment : Environment host state.compiled.display.total.erase :=
    ⟨state.compiled.locals, state.accepted.codeExpression⟩
  let (body, code) ← readReflexiveMethod environment state.accepted.roots state.accepted.members annotation point (slot := slot)
  state.advanceUsing (state.motiveMethodReader code) noCodeIdentities (.decode (reflexiveSource slot typeSource pointSource))
    (some (Entry.ofBody annotation point body))

open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening) in
theorem advanceMotiveMethodAt_replays {slot : Nat} {typeSource pointSource : RawTerm}
    {annotation : CheckedCode host state.compiled.display.total.erase typeSource}
    {selected : Reading host state.compiled.display.total.erase pointSource}
    {point : LiftedMember state.compiled.display.total.erase annotation.code annotation.witness host pointSource}
    {body : CheckedCode host (scope := opened annotation point) (eraseOpening annotation point) (motiveSource slot)}
    {code : CheckedCode host state.compiled.display.total.erase (reflexiveSource slot typeSource pointSource)}
    (annotationRead : state.accepted.codeExpression typeSource = some annotation)
    (selectedRead : state.accepted.memberExpression pointSource = some selected)
    (pointRead : tryLiftAtCompatible annotation selected = some point)
    (methodRead : readReflexiveMethod ⟨state.compiled.locals, state.accepted.codeExpression⟩ state.accepted.roots
      state.accepted.members annotation point (slot := slot) = some (body, code)) :
    state.advanceMotiveMethodAt slot typeSource pointSource =
      state.advanceUsing (state.motiveMethodReader code) noCodeIdentities (.decode (reflexiveSource slot typeSource pointSource))
        (some (Entry.ofBody annotation point body)) := by
  simp only [advanceMotiveMethodAt, Option.bind_eq_bind, annotationRead, Option.bind_some, selectedRead, pointRead, methodRead]

theorem advanceMotiveMethodAt_written (slot : Nat) (typeSource pointSource : RawTerm) {next : State locals}
    (accepted : state.advanceMotiveMethodAt slot typeSource pointSource = some next) :
    next.written = state.written ++ [.decode (reflexiveSource slot typeSource pointSource)] := by
  unfold advanceMotiveMethodAt at accepted
  obtain ⟨annotation, _, tail⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨selected, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨point, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨body, code⟩, _, final⟩ := Option.bind_eq_some_iff.mp tail
  exact state.advanceUsing_written _ _ _ final

noncomputable def advanceMotiveMethod (written : RawType) : Option (State locals) :=
  match MethodSource.parse written with
  | none => none
  | some chosen => state.advanceMotiveMethodAt chosen.slot chosen.typeSource chosen.pointSource

theorem advanceMotiveMethod_at (slot : Nat) (typeSource pointSource : RawTerm) :
    state.advanceMotiveMethod (.decode (reflexiveSource slot typeSource pointSource)) =
      state.advanceMotiveMethodAt slot typeSource pointSource := by
  rw [advanceMotiveMethod, MethodSource.parse_reflexive]

theorem advanceMotiveMethod_written (written : RawType) {next : State locals}
    (accepted : state.advanceMotiveMethod written = some next) : next.written = state.written ++ [written] := by
  unfold advanceMotiveMethod at accepted
  split at accepted
  · cases accepted
  · rename_i selected _
    rw [selected.exact_source]
    exact state.advanceMotiveMethodAt_written _ _ _ accepted

private def pathProductSlots (written : RawType) : Option ({ slots : Nat × Nat //
    SignatureKaposiKovacsDisplayedPathProduct.written slots.1 slots.2 = written }) :=
  match written with
  | .positiveProduct (.variable outer)
      (.positiveProduct (.memberIdentity (.variable (inner+1)) (.variable (point+1)) (.variable 0)) .typeUniverse) =>
    if same : outer = inner then some ⟨(outer, point), by cases same; rfl⟩ else none
  | _ => none

open SignatureKaposiKovacsDisplayedPathProduct (pathSource coordinates readPath) in
/-- Compile the path domain in the actual first binder of the
function, then replay the original declaration with that reading. -/
noncomputable def advancePathProductAt (typeSlot pointSlot : Nat) : Option (State locals) := do
  let annotation ← state.compiled.locals typeSlot
  let native ← RawTerm.code host (state.fields.finish.decoded annotation.code) (pathSource typeSlot pointSlot)
  let point ← state.accepted.memberExpression (.variable pointSlot)
  let observed ← readPath annotation point (coordinates annotation native)
  let reader : OtherCodes host := SignatureKaposiKovacsDisplayedPathProduct.reader annotation native observed
  state.advanceUsing reader noCodeIdentities (SignatureKaposiKovacsDisplayedPathProduct.written typeSlot pointSlot)

theorem advancePathProductAt_written (typeSlot pointSlot : Nat) {next : State locals}
    (accepted : state.advancePathProductAt typeSlot pointSlot = some next) :
    next.written = state.written ++ [SignatureKaposiKovacsDisplayedPathProduct.written typeSlot pointSlot] := by
  unfold advancePathProductAt at accepted
  obtain ⟨annotation, _, tail⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨native, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨point, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨observed, _, final⟩ := Option.bind_eq_some_iff.mp tail
  exact state.advanceUsing_written _ _ _ final

open SignatureKaposiKovacsDisplayedPathProduct (pathSource coordinates readPath entered) in
theorem advancePathProductAt_replay {typeSlot pointSlot : Nat}
    {annotation : CheckedCode host state.compiled.display.total.erase (.variable typeSlot)}
    {native : SignatureSurface.Term (state.fields.finish.decoded annotation.code).total russellUniverse.{u}}
    {point : Reading host state.compiled.display.total.erase (.variable pointSlot)}
    {observed : CheckedCode host (entered annotation native) (pathSource typeSlot pointSlot)}
    (annotationRead : state.compiled.locals typeSlot = some annotation)
    (nativeRead : RawTerm.code host (state.fields.finish.decoded annotation.code) (pathSource typeSlot pointSlot) = some native)
    (pointRead : state.accepted.memberExpression (.variable pointSlot) = some point)
    (pathRead : readPath annotation point (coordinates annotation native) = some observed) :
    state.advancePathProductAt typeSlot pointSlot =
      state.advanceUsing (SignatureKaposiKovacsDisplayedPathProduct.reader annotation native observed) noCodeIdentities
        (SignatureKaposiKovacsDisplayedPathProduct.written typeSlot pointSlot) := by
  simp only [advancePathProductAt, Option.bind_eq_bind, annotationRead, Option.bind_some, nativeRead, pointRead, pathRead]

noncomputable def advancePathProduct (written : RawType) : Option (State locals) :=
  match pathProductSlots written with
  | none => none
  | some chosen => state.advancePathProductAt chosen.val.1 chosen.val.2

theorem advancePathProduct_written (written : RawType) {next : State locals}
    (accepted : state.advancePathProduct written = some next) : next.written = state.written ++ [written] := by
  unfold advancePathProduct at accepted
  split at accepted
  · cases accepted
  · rename_i chosen _
    exact (state.advancePathProductAt_written chosen.val.1 chosen.val.2 accepted).trans (by rw [chosen.property])

theorem advancePathProduct_at (typeSlot pointSlot : Nat) :
    state.advancePathProduct (SignatureKaposiKovacsDisplayedPathProduct.written typeSlot pointSlot) =
      state.advancePathProductAt typeSlot pointSlot := by
  unfold advancePathProduct SignatureKaposiKovacsDisplayedPathProduct.written SignatureKaposiKovacsDisplayedPathProduct.pathSource
  rw [pathProductSlots, dite_eq_left (rfl : typeSlot = typeSlot)]

noncomputable def recursiveReader (fallback : OtherCodes host) :
    ∀ {scope : Scope.{u}} {R : Context.{u}} {erase : Map R scope.total},
      Locals host erase → (source : RawTerm) → Option (CheckedCode host erase source) :=
  fun {_ _ _} active source =>
    let current : OtherCodes host := Trace.atScope state.compiled.display.total.erase state.accepted.codeExpression
    (current active source).orElse fun _ => fallback active source

theorem recursiveReader_at (fallback : OtherCodes host) {source : RawTerm}
    {code : CheckedCode host state.compiled.display.total.erase source}
    (computed : state.accepted.codeExpression source = some code) :
    state.recursiveReader fallback state.compiled.locals source = some code := by
  unfold recursiveReader
  dsimp only
  rw [Trace.atScope_here, computed]
  rfl

/-- Select the expression reader from the actual current prefix for
each declaration. If its code is used under a binder, the same
scoped replay retains the selected interpretation. -/
noncomputable def advanceRecursive (fallback : OtherCodes host) (written : RawType) : Option (State locals) :=
  let reader : OtherCodes host := state.recursiveReader fallback
  (state.advanceMotiveMethod written).orElse fun _ =>
    (state.advanceWithScopes reader written).orElse fun _ =>
      (state.advanceUsing reader (fromCodes reader) written).orElse fun _ => state.advancePathProduct written

theorem advanceRecursive_ofMotiveMethod (fallback : OtherCodes host) (written : RawType) {next : State locals}
    (accepted : state.advanceMotiveMethod written = some next) : state.advanceRecursive fallback written = some next := by
  rw [advanceRecursive, accepted]
  rfl

theorem advanceRecursive_ofPathProduct (fallback : OtherCodes host) (written : RawType)
    (accepted : (state.advancePathProduct written).isSome) : (state.advanceRecursive fallback written).isSome := by
  unfold advanceRecursive
  dsimp only
  cases state.advanceMotiveMethod written <;> try rfl
  change ((state.advanceWithScopes (state.recursiveReader fallback) written).orElse fun _ => _).isSome
  cases state.advanceWithScopes (state.recursiveReader fallback) written
  · change ((state.advanceUsing (state.recursiveReader fallback) (fromCodes (state.recursiveReader fallback)) written).orElse
      fun _ => state.advancePathProduct written).isSome
    cases state.advanceUsing (state.recursiveReader fallback) (fromCodes (state.recursiveReader fallback)) written
    · exact accepted
    · rfl
  · rfl

theorem advanceRecursive_written (fallback : OtherCodes host) (written : RawType) {next : State locals}
    (accepted : state.advanceRecursive fallback written = some next) : next.written = state.written ++ [written] := by
  unfold advanceRecursive at accepted
  dsimp only at accepted
  cases method : state.advanceMotiveMethod written
  case some result =>
    rw [method] at accepted
    cases Option.some.inj accepted
    exact state.advanceMotiveMethod_written written method
  rw [method] at accepted
  change ((state.advanceWithScopes (state.recursiveReader fallback) written).orElse fun _ => _) = some next at accepted
  cases found : state.advanceWithScopes (state.recursiveReader fallback) written with
  | none =>
    rw [found] at accepted
    change ((state.advanceUsing (state.recursiveReader fallback) (fromCodes (state.recursiveReader fallback)) written).orElse
      fun _ => state.advancePathProduct written) = some next at accepted
    cases direct : state.advanceUsing (state.recursiveReader fallback) (fromCodes (state.recursiveReader fallback)) written with
    | none =>
      rw [direct] at accepted
      exact state.advancePathProduct_written written accepted
    | some initial =>
      rw [direct] at accepted
      cases Option.some.inj accepted
      exact state.advanceUsing_written _ _ _ direct
  | some original =>
    rw [found] at accepted
    cases Option.some.inj accepted
    exact state.advanceWithScopes_written _ _ found

theorem advanceRecursive_decoded (fallback : OtherCodes host) {source : RawTerm}
    {code : CheckedCode host state.compiled.display.total.erase source}
    (application :
      (∃ fn n, source = .externalApply fn n) ∨ (∃ fn argument, source = .positiveApply fn argument))
    (direct : state.accepted.currentCode source = none)
    (computed : state.accepted.codeExpression source = some code) :
    (state.advanceRecursive fallback (.decode source)).isSome := by
  have forwarded := state.recursiveReader_at fallback computed
  have selected : selectCode (state.reader (state.recursiveReader fallback)) state.compiled.locals source = some code := by
    have reads := (state.accepted.reader_application_fallback (state.recursiveReader fallback) application direct).trans forwarded
    rcases application with ⟨fn, n, rfl⟩ | ⟨fn, argument, rfl⟩ <;> exact reads
  have sourceAccepted := state.advance_decoded (state.recursiveReader fallback) selected
  obtain ⟨next, accepted⟩ := Option.isSome_iff_exists.mp sourceAccepted
  unfold advanceRecursive advanceWithScopes
  dsimp only
  cases state.advanceMotiveMethod (.decode source) <;> try rfl
  rw [accepted]
  rfl

theorem advanceRecursive_identity_decoded (fallback : OtherCodes host) {source first next : RawTerm}
    {code : CheckedCode host state.compiled.display.total.erase (.memberIdentity source first next)}
    (computed : state.accepted.codeExpression (.memberIdentity source first next) = some code) :
    (state.advanceRecursive fallback (.decode (.memberIdentity source first next))).isSome := by
  have selected : selectCode (state.recursiveReader fallback) state.compiled.locals (.memberIdentity source first next) =
    some code := state.recursiveReader_at fallback computed
  have accepted := state.advanceUsing_decoded (state.recursiveReader fallback)
    (fromCodes (state.recursiveReader fallback)) selected
  unfold advanceRecursive
  dsimp only
  cases state.advanceMotiveMethod (.decode (.memberIdentity source first next)) <;> try rfl
  change ((state.advanceWithScopes (state.recursiveReader fallback) (.decode (.memberIdentity source first next))).orElse
    fun _ => _).isSome
  cases state.advanceWithScopes (state.recursiveReader fallback) (.decode (.memberIdentity source first next))
  · obtain ⟨result, installed⟩ := Option.isSome_iff_exists.mp accepted
    change ((state.advanceUsing (state.recursiveReader fallback) (fromCodes (state.recursiveReader fallback))
      (.decode (.memberIdentity source first next))).orElse _).isSome
    rw [installed]
    rfl
  · rfl

noncomputable def runRecursive (fallback : OtherCodes host) : State locals → RawSignature → Option (State locals)
  | state, [] => some state
  | state, first :: rest => (state.advanceRecursive fallback first).bind fun next => runRecursive fallback next rest

theorem runRecursive_written (fallback : OtherCodes host) (written : RawSignature) {next : State locals}
    (accepted : runRecursive fallback state written = some next) :
    next.written = state.written ++ written := by
  induction written generalizing state with
  | nil =>
    cases Option.some.inj accepted
    exact (List.append_nil _).symm
  | cons first rest ih =>
    obtain ⟨selected, firstRead, suffix⟩ := Option.bind_eq_some_iff.mp accepted
    rw [ih selected suffix, state.advanceRecursive_written fallback first firstRead]
    exact List.append_assoc _ _ _

theorem runRecursive_source (fallback : OtherCodes host) (written : RawSignature) {next : State locals}
    (accepted : runRecursive fallback state written = some next) :
    checkSignature host scope (state.written ++ written) = some next.fields.finish := by
  rw [← state.runRecursive_written fallback written accepted]
  exact next.fields.checks

end State
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
