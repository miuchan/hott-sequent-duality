import CubicalSignatureKaposiKovacsDisplayedPathProductSuffixBeta

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedLocalCompiler (Compiled OtherCodes CodeIdentities Step compileField)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedMotiveHistory (Entry)
open SignatureLexicalTypeClosure (TypeForm)

universe u
noncomputable section

/-- Name the terminal scope and its certified erasure together. -/
structure TerminalFrame where
  scope : Scope.{u}
  context : Context.{u}
  erase : Map context scope.total

namespace TerminalFrame

theorem equal_of_projections {left right : TerminalFrame.{u}}
    (scope : left.scope = right.scope) (context : left.context = right.context)
    (erase : HEq left.erase right.erase) : left = right := by
  rcases left with ⟨leftScope, leftContext, leftErase⟩
  rcases right with ⟨rightScope, rightContext, rightErase⟩
  dsimp only at scope context erase
  subst rightScope
  subst rightContext
  cases erase
  rfl

end TerminalFrame

namespace State

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total} {locals : Locals host over}

def terminalFrame (state : State locals) : TerminalFrame.{u} :=
  ⟨state.fields.finish, state.compiled.display.total.context, state.compiled.display.total.erase⟩

theorem terminalFrame_install (state : State locals) (reader : OtherCodes host) (identities : CodeIdentities host)
    {written : RawType} {type : TypeForm state.fields.finish.total}
    (source : RawType.Derives host state.fields.finish written type)
    {field : Step (host := host) type state.compiled.display.total.erase}
    (accepted : compileField reader identities state.compiled.locals (Recipe.ofDerives source) = some field)
    (motive : Option (Entry host state.compiled.display.total.erase written) := none) :
    (state.installWith reader identities source accepted motive).terminalFrame =
      ⟨state.fields.finish.bind type, field.family.total, fieldErase field.family⟩ := by
  let tail := Fields.extend type source (.empty _)
  let display := DisplayedFields.extend (checked := source) field.family (.empty (fieldErase field.family))
  let continuation : Compiled tail state.compiled.display.total.erase := ⟨display, field.locals⟩
  exact TerminalFrame.equal_of_projections (append_finish state.fields tail)
    (append_context state.compiled.display continuation) (append_erase state.compiled.display continuation)

end State
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductSuffixExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (RawType RawTerm RawSignature Scope)
open SignatureKaposiKovacsDisplayedLocalCompiler (selectCode evaluatedCode compileField)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedCompilationTrace (History FieldSuffix AcceptedField Trace State TerminalFrame)
open SignatureKaposiKovacsDisplayedLocalCompiler (Compiled OtherCodes CodeIdentities noOtherCodes noCodeIdentities)
open SignatureKaposiKovacsDisplayedPathProductMethod
open SignatureKaposiKovacsDisplayedPathProduct.Example (extended extendedScope extendedErase fieldType field checkedRecipe)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host initial start previous erase)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals)
open SignatureKaposiKovacsDisplayedOlderPositive (Point)
open SignatureKaposiKovacsDisplayedMotiveHistory (Entry)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)

noncomputable section

variable (body : OpenedCode)

private def upperTail : Fields host (afterMethod body) [.typeUniverse] :=
  .extend .universeType (.typeUniverse _) (.empty _)

private def upperDisplay : DisplayedFields (upperTail body) (afterErase body) :=
  .extend (suffixField body).family (.empty _)

private def methodReference :
    FieldSuffix (host := host) (methodReader body) noCodeIdentities (suffixScope body) _ (suffixErase body) :=
  ⟨⟨extendedScope, _, extendedErase, extended.compiled.locals, methodSource, formation body,
      method_derives body, methodStep body, method_field_accepted body⟩, _, upperTail body, upperDisplay body, rfl, rfl, HEq.rfl⟩

private theorem method_present : 1 < (withSuffix body).written.length := by change 1 < 5; decide

private abbrev atMethod := Trace.slotIndex 1 (method_present body)

private theorem fieldSuffix_eq_of_parts {other : OtherCodes host} {identities : CodeIdentities host}
    {last : Scope.{0}} {P : Context.{0}} {erase : Map P last.total}
    (left right : FieldSuffix other identities last P erase)
    (field : left.field = right.field) (rest : left.rest = right.rest)
    (original : HEq left.original right.original) (displayed : HEq left.displayed right.displayed) :
    left = right := by
  rcases left with ⟨leftField, leftRest, leftOriginal, leftDisplayed, _, _, _⟩
  rcases right with ⟨rightField, rightRest, rightOriginal, rightDisplayed, _, _, _⟩
  dsimp only at field rest original displayed
  cases field
  cases rest
  cases original
  cases displayed
  rfl

private abbrev LocatedField {last : Scope.{0}} {P : Context.{0}} (erase : Map P last.total) :=
  (other : OtherCodes host) × (identities : CodeIdentities host) × FieldSuffix other identities last P erase

private theorem located_eq_of_parts {last : Scope.{0}} {P : Context.{0}} {erase : Map P last.total}
    (left right : LocatedField erase)
    (reader : @Eq (OtherCodes host) left.1 right.1)
    (identities : @Eq (CodeIdentities host) left.2.1 right.2.1)
    (field : HEq left.2.2.field right.2.2.field) (rest : left.2.2.rest = right.2.2.rest)
    (original : HEq left.2.2.original right.2.2.original) (displayed : HEq left.2.2.displayed right.2.2.displayed) :
    left = right := by
  rcases left with ⟨leftReader, leftIdentities, left⟩
  rcases right with ⟨rightReader, rightIdentities, right⟩
  dsimp only at reader identities field rest original displayed
  change (@leftReader) = (@rightReader) at reader
  change (@leftIdentities) = (@rightIdentities) at identities
  subst rightReader
  subst rightIdentities
  have fields := fieldSuffix_eq_of_parts left right (eq_of_heq field) rest original displayed
  cases fields
  rfl

set_option maxHeartbeats 350000 in
private theorem locate_displayed_part :
    HEq ((withSuffix body).accepted.locate (atMethod body)).2.2.displayed (methodReference body).displayed := by
  change HEq ((withSuffix body).accepted.locate (atMethod body)).2.2.displayed (upperDisplay body)
  exact HEq.rfl

set_option maxHeartbeats 350000 in
theorem suffix_locates_method :
    (withSuffix body).accepted.locate (atMethod body) = ⟨methodReader body, noCodeIdentities, methodReference body⟩ := by
  apply located_eq_of_parts
  · rfl
  · rfl
  · exact HEq.rfl
  · rfl
  · exact HEq.rfl
  · exact locate_displayed_part body

theorem native_projection : (methodReference body).nativeProjection = suffixProjection body := rfl

theorem displayed_projection : (methodReference body).displayedProjection = suffixPrefix body := rfl

theorem motive_native_projection : (methodReference body).motiveNativePrefix = suffixFromOriginal body :=
  congrArg (fun proj => proj.thenMap (methodProjection body)) (native_projection body)

theorem motive_displayed_projection : (methodReference body).motiveDisplayedPrefix = suffixShownFromOriginal body :=
  congrArg (fun proj => proj.thenMap (methodPrefix body)) (displayed_projection body)


private def suffixFrame : TerminalFrame.{0} := ⟨suffixScope body, (suffixField body).family.total, suffixErase body⟩

private theorem terminal_exact : (withSuffix body).terminalFrame = suffixFrame body :=
  (withMethod body).terminalFrame_install noOtherCodes noCodeIdentities (.typeUniverse _)
    (suffix_field_accepted body) none

private def MotiveInputs (frame : TerminalFrame.{0}) :=
  (code : CheckedCode host frame.erase (.variable 4)) ×
    LiftedMember frame.erase code.code code.witness host (.variable 3)

private def historyRecheck (state : State (Locals.empty (host := host) (over := start)))
    (operands : MotiveInputs state.terminalFrame) (index slot : Nat) :
    Option (Entry.OpenedResult operands.1 operands.2 slot) :=
  state.accepted.recheckedMotiveAt operands.1 operands.2 index slot

private def modelInputs : MotiveInputs (suffixFrame body) := ⟨suffixDomain body, suffixLift body⟩

private def stateInputs : MotiveInputs (withSuffix body).terminalFrame :=
  cast (congrArg MotiveInputs (terminal_exact body).symm) (modelInputs body)

private theorem state_inputs_cast : HEq (stateInputs body) (modelInputs body) :=
  cast_heq _ _

private def recheckAt (frame : TerminalFrame.{0}) (location : LocatedField frame.erase)
    (entry : Entry host location.2.2.field.over location.2.2.field.written)
    (operands : MotiveInputs frame) : Option (Entry.OpenedResult operands.1 operands.2 2) :=
  location.2.2.recheckMotive entry operands.1 operands.2 2

private theorem recheckAt_congr {earlier next : TerminalFrame.{0}} (frame : earlier = next)
    {left : LocatedField earlier.erase} {right : LocatedField next.erase} (location : HEq left right)
    {first : Entry host left.2.2.field.over left.2.2.field.written}
    {later : Entry host right.2.2.field.over right.2.2.field.written} (entry : HEq first later)
    {previous : MotiveInputs earlier} {current : MotiveInputs next} (operands : HEq previous current) :
    HEq (recheckAt earlier left first previous) (recheckAt next right later current) := by
  subst next
  cases location
  cases entry
  cases operands
  rfl

private def locateState (state : State (Locals.empty (host := host) (over := start)))
    (index : Fin state.written.length) : LocatedField state.terminalFrame.erase :=
  state.accepted.locate index

private def locationEntry (frame : TerminalFrame.{0}) (location : LocatedField frame.erase) :=
  Entry host location.2.2.field.over location.2.2.field.written

private theorem recheckState (state : State (Locals.empty (host := host) (over := start)))
    (operands : MotiveInputs state.terminalFrame) {index slot : Nat} (inRange : index < state.written.length)
    (entry : locationEntry state.terminalFrame (locateState state (Trace.slotIndex index inRange)))
    (recorded : state.accepted.motiveAt (Trace.slotIndex index inRange) = some entry) :
    historyRecheck state operands index slot =
      (locateState state (Trace.slotIndex index inRange)).2.2.recheckMotive entry operands.1 operands.2 slot :=
  state.accepted.recheckedMotiveAt_of_entry operands.1 operands.2 inRange recorded

private abbrev modelLocation : LocatedField (suffixFrame body).erase := ⟨methodReader body, noCodeIdentities, methodReference body⟩
private abbrev stateLocation := locateState (withSuffix body) (atMethod body)

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
private theorem state_location_cast : HEq (stateLocation body) (modelLocation body) := by
  have same := suffix_locates_method body
  exact heq_of_eq same

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
private def stateEntry : locationEntry (withSuffix body).terminalFrame (stateLocation body) := methodMotive body

private theorem state_entry_cast : HEq (stateEntry body) (methodMotive body) := HEq.rfl

private theorem state_entry_read : (withSuffix body).accepted.motiveAt (atMethod body) = some (stateEntry body) :=
  method_stays_recorded body (method_present body)

private abbrev InitialState := State (Locals.empty (host := host) (over := start))

private def MemberResult (frame : TerminalFrame.{0}) (slot : Nat) := Option (Reading host frame.erase (.variable slot))

private def readMemberAt (state : InitialState) (slot : Nat) : MemberResult state.terminalFrame slot :=
  state.accepted.members (.variable slot)

private def readMemberSelected (frame : TerminalFrame.{0}) (location : LocatedField frame.erase)
    (source : RawTerm) (kind : location.2.2.field.written = .decode source)
    (slot : Nat) (depth : location.2.2.rest.length = slot) : MemberResult frame slot :=
  (cast (congrArg (fun depth => Option (Point (host := host) frame.erase depth)) depth)
    (location.2.2.decodedPoint kind)).map Reading.ofPoint

private theorem read_member_selected_congr
    {actual canon : TerminalFrame.{0}} (frame : actual = canon)
    {left : LocatedField actual.erase} {right : LocatedField canon.erase} (location : HEq left right)
    {source : RawTerm} (leftKind : left.2.2.field.written = .decode source) (rightKind : right.2.2.field.written = .decode source)
    {slot : Nat} (leftDepth : left.2.2.rest.length = slot) (rightDepth : right.2.2.rest.length = slot) :
    HEq (readMemberSelected actual left source leftKind slot leftDepth)
      (readMemberSelected canon right source rightKind slot rightDepth) := by
  subst canon
  cases location
  rfl

private theorem member_state_selected
    (state : InitialState) (slot : Nat) (present : slot < state.written.length)
    {source : RawTerm} (kind : state.written[(Trace.slotIndex slot present).val] = .decode source) :
    let location := locateState state (Trace.slotIndex slot present)
    let earlier := (state.accepted.locate_source (Trace.slotIndex slot present)).trans kind
    readMemberAt state slot =
      readMemberSelected state.terminalFrame location source earlier slot (state.accepted.slot_depth slot present) :=
  congrArg (fun result => result.map Reading.ofPoint) (state.accepted.points_at_decoded slot present kind)

private def MemberMatches (state : InitialState) (slot : Nat) (frame : TerminalFrame.{0}) (reading : MemberResult frame slot) : Prop :=
  HEq (readMemberAt state slot) reading

private theorem member_matches_of_transport
    (state : InitialState) (slot : Nat) (present : slot < state.written.length)
    {source : RawTerm} (kind : state.written[(Trace.slotIndex slot present).val] = .decode source)
    (canon : TerminalFrame.{0}) (reading : MemberResult canon slot) (frame : state.terminalFrame = canon)
    (model : LocatedField canon.erase) (location : HEq (locateState state (Trace.slotIndex slot present)) model)
    (modelKind : model.2.2.field.written = .decode source) (modelDepth : model.2.2.rest.length = slot)
    (readback : readMemberSelected canon model source modelKind slot modelDepth = reading) :
    MemberMatches state slot canon reading :=
  (heq_of_eq (member_state_selected state slot present kind)).trans
    ((read_member_selected_congr frame location ((state.accepted.locate_source _).trans kind)
      modelKind (state.accepted.slot_depth slot present) modelDepth).trans (heq_of_eq readback))

private theorem evaluated_selected {scope : Scope.{0}} {P : Context.{0}}
    {over : Map P scope.total} {written : RawTerm}
    (code : CheckedCode host over written) (locals : Locals host over) (other : OtherCodes host)
    (found : selectCode other locals written = some code) :
    evaluatedCode other locals code.checked = some code.witness := by
  unfold evaluatedCode
  rw [found]
  rfl

private def reconstructedMethod : Point (host := host) (suffixErase body) 1 :=
  Point.fromSuffix extendedErase (methodCode body).code (methodCode body).witness
    (upperTail body) (upperDisplay body)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem reconstructed_method_exact :
    Reading.ofPoint (reconstructedMethod body) = suffixMethod body := by
  unfold reconstructedMethod suffixMethod methodReading
  rfl

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem reference_method_found :
    (methodReference body).decodedPoint (token := sourceCode) rfl = some (reconstructedMethod body) :=
  FieldSuffix.decodedPoint_known (methodCode body) extended.compiled.locals
    (upperTail body) (upperDisplay body) (method_field_accepted body)
    (evaluated_selected (methodCode body) extended.compiled.locals _ (method_code_selected body))

set_option maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
private theorem model_method_read :
    readMemberSelected (suffixFrame body) (modelLocation body) sourceCode rfl 1 rfl = some (suffixMethod body) := by
  change ((methodReference body).decodedPoint (token := sourceCode) rfl).map Reading.ofPoint = _
  rw (config := { transparency := .default }) [reference_method_found]
  exact congrArg some (reconstructed_method_exact body)

private theorem method_written : (withSuffix body).written[(atMethod body).val] = .decode sourceCode := rfl

private theorem history_method_matches :
    MemberMatches (withSuffix body) 1 (suffixFrame body) (some (suffixMethod body)) :=
  member_matches_of_transport (withSuffix body) 1 (method_present body) (method_written body)
    (suffixFrame body) (some (suffixMethod body)) (terminal_exact body) (modelLocation body)
    (state_location_cast body) rfl rfl (model_method_read body)

private abbrev firstErase := fieldErase (universeDisplay initial start)
private def earlierAnnotation : CheckedCode host firstErase (.variable 0) := CheckedCode.ofUniverse start
private def sortLocals : Locals host firstErase := (Locals.empty (host := host) (over := start)).bindUniverse

private def earlierPointField :=
  SignatureKaposiKovacsDisplayedDerivedMember.canonicalStep earlierAnnotation sortLocals

private theorem earlier_point_accepted :
    compileField noOtherCodes noCodeIdentities sortLocals (Recipe.ofDerives (.decode earlierAnnotation.checked)) =
      some earlierPointField :=
  SignatureKaposiKovacsDisplayedDerivedMember.compileField_expected earlierAnnotation noOtherCodes noCodeIdentities sortLocals rfl

private abbrev firstRest :=
  [SignatureKaposiKovacsDisplayedPathProduct.Example.source, methodSource, RawType.typeUniverse]

private def pointTail : Fields host previous firstRest :=
  .extend fieldType checkedRecipe.recipe.derives (.extend (formation body) (method_derives body) (upperTail body))

private def pointDisplay : DisplayedFields (pointTail body) erase :=
  .extend field.family (.extend (methodFamily body) (upperDisplay body))

private def pointFrame : TerminalFrame.{0} :=
  ⟨(pointTail body).finish, (pointDisplay body).total.context, (pointDisplay body).total.erase⟩

private def retainedReference {other : OtherCodes host} {ids : CodeIdentities host}
    (field : AcceptedField other ids) {written : RawSignature} (tail : Fields host (field.scope.bind field.type) written)
    (displayed : DisplayedFields tail (fieldErase field.generated.family)) :
    FieldSuffix other ids tail.finish displayed.total.context displayed.total.erase :=
  ⟨field, written, tail, displayed, rfl, rfl, HEq.rfl⟩

private def earlierAccepted : AcceptedField (host := host) noOtherCodes noCodeIdentities :=
  ⟨initial.bind .universeType, _, firstErase, sortLocals, .decode (.variable 0), .decoded earlierAnnotation.code,
    .decode earlierAnnotation.checked, earlierPointField, earlier_point_accepted⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private def pointReference :
    FieldSuffix (host := host) noOtherCodes noCodeIdentities (pointFrame body).scope (pointFrame body).context
      (pointFrame body).erase :=
  retainedReference earlierAccepted (pointTail body) (pointDisplay body)

private def modelPointLocation : LocatedField (pointFrame body).erase :=
  ⟨noOtherCodes, noCodeIdentities, pointReference body⟩

private theorem point_present : 3 < (withSuffix body).written.length := by change 3 < 5; decide

private abbrev atPoint := Trace.slotIndex 3 (point_present body)
private abbrev statePointLocation := locateState (withSuffix body) (atPoint body)

private theorem point_scope : (pointFrame body).scope = (suffixFrame body).scope := rfl
private theorem point_context : (pointFrame body).context = (suffixFrame body).context := rfl
private theorem point_erase : HEq (pointFrame body).erase (suffixFrame body).erase := HEq.rfl

private theorem point_frame_matches : (withSuffix body).terminalFrame = pointFrame body :=
  (terminal_exact body).trans (TerminalFrame.equal_of_projections (point_scope body) (point_context body) (point_erase body)).symm

private theorem located_heq_of_parts {actual next : TerminalFrame.{0}} (frame : actual = next)
    (left : LocatedField actual.erase) (right : LocatedField next.erase)
    (reader : @Eq (OtherCodes host) left.1 right.1)
    (identities : @Eq (CodeIdentities host) left.2.1 right.2.1)
    (field : HEq left.2.2.field right.2.2.field) (rest : left.2.2.rest = right.2.2.rest)
    (original : HEq left.2.2.original right.2.2.original) (displayed : HEq left.2.2.displayed right.2.2.displayed) :
    HEq left right := by
  subst next
  exact heq_of_eq (located_eq_of_parts left right reader identities field rest original displayed)

set_option maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency false in
private theorem locate_point_displayed_part :
    HEq (statePointLocation body).2.2.displayed (pointReference body).displayed := by
  change HEq (statePointLocation body).2.2.displayed (pointDisplay body)
  exact HEq.rfl

private theorem history_rest {scope : Scope.{0}} {written : RawSignature}
    {fields : Fields host scope written} {P : Context.{0}} {over : Map P scope.total} {locals : Locals host over}
    {compiled : Compiled fields over} (history : History locals compiled) (index : Fin written.length) :
    (history.locate index).2.2.rest = written.drop (index.val + 1) := by
  induction history with
  | empty => exact Fin.elim0 index
  | extend other identities field read suffix motive ih =>
    induction index using Fin.cases with
    | zero => rfl
    | succ earlier => exact ih earlier

private theorem point_rest :
    (statePointLocation body).2.2.rest = (modelPointLocation body).2.2.rest :=
  (history_rest (withSuffix body).accepted (atPoint body)).trans rfl

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem state_point_location :
    HEq (statePointLocation body) (modelPointLocation body) := by
  apply located_heq_of_parts (point_frame_matches body)
  · rfl
  · rfl
  · exact HEq.rfl
  · exact point_rest body
  · exact HEq.rfl
  · exact locate_point_displayed_part body

private def reconstructedPoint : Point (host := host) (pointFrame body).erase 3 :=
  Point.fromSuffix firstErase earlierAnnotation.code earlierAnnotation.witness (pointTail body) (pointDisplay body)

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem reconstructed_point_exact :
    HEq (Reading.ofPoint (reconstructedPoint body)) (suffixPoint body) := by
  unfold reconstructedPoint suffixPoint laterPoint
  exact HEq.rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem reference_point_found :
    (pointReference body).decodedPoint (token := .variable 0) rfl = some (reconstructedPoint body) :=
  FieldSuffix.decodedPoint_known earlierAnnotation sortLocals (pointTail body) (pointDisplay body) earlier_point_accepted
    (evaluated_selected earlierAnnotation sortLocals noOtherCodes rfl)

private theorem read_member_selected_exact {frame : TerminalFrame.{0}} {location : LocatedField frame.erase}
    {source : RawTerm} (kind : location.2.2.field.written = .decode source)
    {point : Point (host := host) frame.erase location.2.2.rest.length}
    (found : location.2.2.decodedPoint kind = some point) :
    readMemberSelected frame location source kind location.2.2.rest.length rfl = some (Reading.ofPoint point) :=
  congrArg (fun result => result.map Reading.ofPoint) found

private theorem model_point_read :
    readMemberSelected (pointFrame body) (modelPointLocation body) (.variable 0) rfl 3 rfl =
      some (Reading.ofPoint (reconstructedPoint body)) :=
  @read_member_selected_exact (pointFrame body) (modelPointLocation body) (.variable 0) rfl
    (reconstructedPoint body) (reference_point_found body)

private theorem point_written : (withSuffix body).written[(atPoint body).val] = .decode (.variable 0) := rfl

private theorem history_point_matches :
    MemberMatches (withSuffix body) 3 (pointFrame body) (some (Reading.ofPoint (reconstructedPoint body))) :=
  member_matches_of_transport (withSuffix body) 3 (point_present body) (point_written body)
    (pointFrame body) (some (Reading.ofPoint (reconstructedPoint body))) (point_frame_matches body)
    (modelPointLocation body) (state_point_location body) rfl rfl (model_point_read body)
private theorem recheck_along_equal_maps {scope next : Scope.{0}} {P Q : Context.{0}}
    {before : Map P scope.total} {after : Map Q next.total} {written : RawType}
    (entry : Entry host before written) {type rawPoint : RawTerm} (annotation : CheckedCode host after type)
    (point : LiftedMember after annotation.code annotation.witness host rawPoint)
    {native nextNative : Map next.total scope.total} {shown nextShown : Map Q P}
    (sameNative : native = nextNative) (sameShown : shown = nextShown)
    (square : shown.thenMap before = after.thenMap native)
    (nextSquare : nextShown.thenMap before = after.thenMap nextNative)
    (same : entry.Compatible annotation point native shown)
    (nextSame : entry.Compatible annotation point nextNative nextShown) (slot : Nat) :
    entry.recheckOpened annotation point native shown square same slot =
      entry.recheckOpened annotation point nextNative nextShown nextSquare nextSame slot := by
  subst nextNative
  subst nextShown
  rfl

private theorem exact_model_recheck :
    recheckAt (suffixFrame body) (modelLocation body) (methodMotive body) (modelInputs body) = suffixRecheck body := by
  have shifted : (methodMotive body).AtShift (typeSource := .variable 4) (pointSource := .variable 3) 2 2 :=
    ⟨rfl, rfl, rfl⟩
  have same : (methodMotive body).Compatible (suffixDomain body) (suffixLift body)
      (methodReference body).motiveNativePrefix (methodReference body).motiveDisplayedPrefix := by
    rw [motive_native_projection, motive_displayed_projection]
    exact suffix_record_compatible body
  have reopened := (methodReference body).recheckMotive_replays (methodMotive body) (suffixDomain body)
    (suffixLift body) 2 shifted same
  refine reopened.trans ?_
  exact recheck_along_equal_maps (methodMotive body) (suffixDomain body) (suffixLift body)
    (motive_native_projection body) (motive_displayed_projection body) (methodReference body).motive_prefix_commutes
    (suffix_prefix_square body) same (suffix_record_compatible body) 2

private def RecheckMatches
    (state : State (Locals.empty (host := host) (over := start))) (operands : MotiveInputs state.terminalFrame)
    (frame : TerminalFrame.{0}) (canonical : MotiveInputs frame) (motive : Option (Entry.OpenedResult canonical.1 canonical.2 2)) : Prop :=
  HEq (historyRecheck state operands 1 2) motive

private theorem recheck_matches_of
    (state : State (Locals.empty (host := host) (over := start))) (operands : MotiveInputs state.terminalFrame)
    (canonicalFrame : TerminalFrame.{0}) (canonical : MotiveInputs canonicalFrame)
    (canonicalMotive : Option (Entry.OpenedResult canonical.1 canonical.2 2))
    (present : 1 < state.written.length)
    (record : locationEntry state.terminalFrame (locateState state (Trace.slotIndex 1 present)))
    (found : state.accepted.motiveAt (Trace.slotIndex 1 present) = some record)
    (comparison : HEq (recheckAt state.terminalFrame (locateState state (Trace.slotIndex 1 present)) record operands)
      canonicalMotive) : RecheckMatches state operands canonicalFrame canonical canonicalMotive :=
  (heq_of_eq (recheckState state operands (slot := 2) present record found)).trans comparison

private theorem recheck_matches_of_transport
    (state : State (Locals.empty (host := host) (over := start))) (operands : MotiveInputs state.terminalFrame)
    (canonicalFrame : TerminalFrame.{0}) (canonical : MotiveInputs canonicalFrame)
    (canonicalMotive : Option (Entry.OpenedResult canonical.1 canonical.2 2))
    (present : 1 < state.written.length)
    (record : locationEntry state.terminalFrame (locateState state (Trace.slotIndex 1 present)))
    (found : state.accepted.motiveAt (Trace.slotIndex 1 present) = some record)
    (model : LocatedField canonicalFrame.erase) (entry : locationEntry canonicalFrame model)
    (sameFrame : state.terminalFrame = canonicalFrame)
    (sameLocation : HEq (locateState state (Trace.slotIndex 1 present)) model)
    (sameEntry : HEq record entry)
    (sameOperands : HEq operands canonical)
    (canonicalRead : recheckAt canonicalFrame model entry canonical = canonicalMotive) :
    RecheckMatches state operands canonicalFrame canonical canonicalMotive :=
  recheck_matches_of state operands canonicalFrame canonical canonicalMotive present record found
    ((recheckAt_congr sameFrame sameLocation sameEntry sameOperands).trans (heq_of_eq canonicalRead))

private def RecheckComparison (body : OpenedCode) : Prop :=
  RecheckMatches (withSuffix body) (stateInputs body) (suffixFrame body) (modelInputs body) (suffixRecheck body)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual default history lookup rechecks the same body certified
by explicit reindexing through the installed universe field. -/
theorem default_suffix_recheck : RecheckComparison body :=
  recheck_matches_of_transport (withSuffix body) (stateInputs body) (suffixFrame body) (modelInputs body) (suffixRecheck body)
    (method_present body) (stateEntry body) (state_entry_read body)
    (modelLocation body) (methodMotive body) (terminal_exact body) (state_location_cast body)
    (state_entry_cast body) (state_inputs_cast body) (exact_model_recheck body)

open SignatureKaposiKovacsDisplayedPathProductMotiveExample (actualOpenedCode)
open SignatureKaposiKovacsDisplayedProofMotive (readProofBetaWith)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Roots Members tryLiftAtCompatible tryLiftAt)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Codes Readback readCodeWith readMemberWith readMember evaluate evaluateWith noMemberBetas noMemberJs noCodeRules)
open SignatureKaposiKovacsDisplayedPathProductHistoryExample (read_code_slot read_member_slot)

private def codeAtType (state : InitialState) :
    Option (CheckedCode host state.terminalFrame.erase (.variable 4)) :=
  state.accepted.atomCodes (.variable 4)

private def NoCodeAt (state : InitialState) (slot : Nat) : Prop :=
  state.accepted.atomCodes (.variable slot) = none

private def historyBetaAt (state : InitialState) :
    Option (Reading host state.terminalFrame.erase suffixBetaSource) :=
  state.accepted.memberExpression suffixBetaSource

private theorem ordinary_beta_declines {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
    (roots : Roots host over) (codes : Codes host over) (members : Members host over)
    (annotation : CheckedCode host over (.variable 4)) (point : Reading host over (.variable 3))
    (method : Reading host over (.variable 1))
    (typeRead : readCodeWith roots codes members noMemberBetas (.variable 4) = some annotation)
    (pointRead : readMemberWith roots codes members noMemberBetas (.variable 3) = some point)
    (methodRead : readMemberWith roots codes members noMemberBetas (.variable 1) = some method)
    (noCode : codes suffixBetaSource = none) (noMember : members suffixBetaSource = none) :
    readMember roots codes members suffixBetaSource = none := by
  unfold readCodeWith at typeRead
  unfold readMemberWith at pointRead methodRead
  unfold readMember evaluate
  rw [suffixBetaSource, evaluateWith]
  simp only [Option.bind_eq_bind, typeRead, Option.bind_some, pointRead, methodRead]
  change (((codes suffixBetaSource).map Readback.code).orElse (fun _ => (members suffixBetaSource).map Readback.member)).bind _ = _
  rw [noCode, noMember]
  rfl

private theorem beta_at_state_of_reads
    (state : InitialState) (operands : MotiveInputs state.terminalFrame)
    (point : Reading host state.terminalFrame.erase (.variable 3))
    (method : Reading host state.terminalFrame.erase (.variable 1))
    (annotationFound : codeAtType state = some operands.1)
    (pointFound : readMemberAt state 3 = some point)
    (methodFound : readMemberAt state 1 = some method)
    (pointNoCode : NoCodeAt state 3) (methodNoCode : NoCodeAt state 1)
    (lift : tryLiftAtCompatible operands.1 point = some operands.2)
    {result : Reading host state.terminalFrame.erase suffixBetaSource}
    (beta : readProofBetaWith operands.1 operands.2 method (historyRecheck state operands 1 2) = some result) :
    historyBetaAt state = some result := by
  let history := state.accepted
  have base := ordinary_beta_declines history.roots history.atomCodes history.members operands.1 point method
    (read_code_slot history.roots history.atomCodes history.members noMemberBetas noMemberJs noCodeRules annotationFound)
    (read_member_slot history.roots history.atomCodes history.members noMemberBetas noMemberJs noCodeRules pointNoCode pointFound)
    (read_member_slot history.roots history.atomCodes history.members noMemberBetas noMemberJs noCodeRules methodNoCode methodFound)
    rfl rfl
  have computed := history.proofMotiveReads_ofRecorded operands.1 point method lift beta
  exact history.memberExpression_ofProofMotive base
    (read_code_slot history.roots history.atomCodes history.members history.proofMotiveReads history.proofMotiveCalls
      history.codeMotiveRules annotationFound)
    (read_member_slot history.roots history.atomCodes history.members history.proofMotiveReads history.proofMotiveCalls
      history.codeMotiveRules pointNoCode pointFound)
    (read_member_slot history.roots history.atomCodes history.members history.proofMotiveReads history.proofMotiveCalls
      history.codeMotiveRules methodNoCode methodFound) computed

private theorem beta_match_of_transport
    (state : InitialState) (operands : MotiveInputs state.terminalFrame)
    (canon : TerminalFrame.{0}) (frame : state.terminalFrame = canon)
    (modelOperands : MotiveInputs canon) (same : HEq operands modelOperands)
    (point : Reading host canon.erase (.variable 3)) (method : Reading host canon.erase (.variable 1))
    (annotationFound : HEq (codeAtType state) (some modelOperands.1))
    (pointFound : MemberMatches state 3 canon (some point))
    (methodFound : MemberMatches state 1 canon (some method))
    (pointNoCode : NoCodeAt state 3) (methodNoCode : NoCodeAt state 1)
    (lift : tryLiftAtCompatible modelOperands.1 point = some modelOperands.2)
    (motive : Option (Entry.OpenedResult modelOperands.1 modelOperands.2 2))
    (motiveFound : RecheckMatches state operands canon modelOperands motive)
    (result : Reading host canon.erase suffixBetaSource)
    (beta : readProofBetaWith modelOperands.1 modelOperands.2 method motive = some result) :
    HEq (historyBetaAt state) (some result) := by
  subst canon
  cases same
  have motiveEq : historyRecheck state operands 1 2 = motive := eq_of_heq motiveFound
  rw [← motiveEq] at beta
  exact heq_of_eq (beta_at_state_of_reads state operands point method (eq_of_heq annotationFound)
    (eq_of_heq pointFound) (eq_of_heq methodFound) pointNoCode methodNoCode lift beta)

private theorem some_reading_heq {first next : TerminalFrame.{0}} (frame : first = next)
    {slot : Nat} {old : Reading host first.erase (.variable slot)} {new : Reading host next.erase (.variable slot)}
    (read : HEq old new) : HEq (some old) (some new) := by
  subst next
  cases read
  rfl

private theorem history_point_canonical :
    MemberMatches (withSuffix body) 3 (suffixFrame body) (some (suffixPoint body)) :=
  (history_point_matches body).trans
    (some_reading_heq (TerminalFrame.equal_of_projections (point_scope body) (point_context body) (point_erase body))
      (reconstructed_point_exact body))

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private theorem history_annotation : HEq (codeAtType (withSuffix body)) (some (suffixDomain body)) :=
  heq_of_eq (suffix_domain_reads body)

private theorem no_code_from_native (state : InitialState) (canon : TerminalFrame.{0})
    (frame : state.terminalFrame = canon) (slot : Nat)
    (native : RawTerm.code host canon.scope (.variable slot) = none) :
    NoCodeAt state slot := by
  subst canon
  unfold NoCodeAt
  cases actual : state.accepted.atomCodes (.variable slot) with
  | none => rfl
  | some chosen => cases native.symm.trans chosen.checked

private theorem suffix_point_code_miss : RawTerm.code host (suffixFrame body).scope (.variable 3) = none := by
  unfold RawTerm.code
  rw (config := { transparency := .default }) [(suffixPoint body).checked, Option.bind_some]
  rfl

private theorem suffix_method_code_miss : RawTerm.code host (suffixFrame body).scope (.variable 1) = none := by
  unfold RawTerm.code
  rw (config := { transparency := .default }) [(suffixMethod body).checked, Option.bind_some]
  rfl

private theorem history_point_is_member : NoCodeAt (withSuffix body) 3 :=
  no_code_from_native (withSuffix body) (suffixFrame body) (terminal_exact body) 3 (suffix_point_code_miss body)

private theorem history_method_is_member : NoCodeAt (withSuffix body) 1 :=
  no_code_from_native (withSuffix body) (suffixFrame body) (terminal_exact body) 1 (suffix_method_code_miss body)

private theorem model_lift :
    tryLiftAtCompatible (suffixDomain body) (suffixPoint body) = some (suffixLift body) := by
  unfold tryLiftAtCompatible
  rw [suffix_lift_reads]
  rfl

private def BetaMatches (body : OpenedCode) (result : Reading host (suffixErase body) suffixBetaSource) :=
  HEq (historyBetaAt (withSuffix body)) (some result)

/-- Along the actual additional declaration, the default History reader
recovers the retained annotation, point, method and shifted motive.
Its rechecked computation is the same displayed beta. -/
theorem history_suffix_beta_replays {result : Reading host (suffixErase body) suffixBetaSource}
    (found : suffixBetaDisplayed body = some result) : BetaMatches body result :=
  beta_match_of_transport (withSuffix body) (stateInputs body) (suffixFrame body) (terminal_exact body) (modelInputs body)
    (state_inputs_cast body) (suffixPoint body) (suffixMethod body) (history_annotation body) (history_point_canonical body)
    (history_method_matches body) (history_point_is_member body) (history_method_is_member body) (model_lift body)
    (suffixRecheck body) (default_suffix_recheck body) result found

/-- The actual beta of the f(y,p) signature is accepted by the default
reader even after the additional universe declaration. -/
theorem actual_history_suffix_beta :
    ∃ result : Reading host (suffixErase actualOpenedCode) suffixBetaSource,
      HEq ((withSuffix actualOpenedCode).accepted.memberExpression suffixBetaSource) (some result) ∧
        SignatureKaposiKovacsSyntax.RawTerm.elaborate host (suffixScope actualOpenedCode) suffixBetaSource = some result.lexical := by
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp (suffix_beta_accepts actualOpenedCode)
  exact ⟨result, history_suffix_beta_replays actualOpenedCode found, suffix_beta_native actualOpenedCode found⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductSuffixExample
