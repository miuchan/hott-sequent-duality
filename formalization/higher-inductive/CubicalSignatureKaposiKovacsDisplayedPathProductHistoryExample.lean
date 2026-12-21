import CubicalSignatureKaposiKovacsDisplayedPathProductBetaExample
import CubicalSignatureKaposiKovacsDisplayedPathProductMethodInstallExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductHistoryExample

open SignatureKaposiKovacsSyntax (RawTerm Scope)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host initial start previous erase)
open SignatureKaposiKovacsDisplayedPathProductMotiveExample (actualOpenedCode)
open SignatureKaposiKovacsDisplayedPathProductMethod
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix Trace)
open SignatureKaposiKovacsDisplayedPathProduct.Example (extendedScope extendedErase extended field fieldType checkedRecipe)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedLocalCompiler (evaluatedCode compileField selectCode OtherCodes noOtherCodes noCodeIdentities)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Readback Codes MemberBetas MemberJs CodeRules noMemberBetas noMemberJs noCodeRules evaluate evaluateWith readMember readCodeWith readMemberWith)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Roots Members)
open SignatureKaposiKovacsDisplayedOlderPositive (Point)
open SignatureKaposiKovacsDisplayedProofMotive (motiveSource readProofBetaWith)
open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAtCompatible)

noncomputable section

variable (body : OpenedCode)

set_option hygiene false in
local notation "state" => withMethod body

set_option hygiene false in
local notation "history" => (withMethod body).accepted

set_option maxHeartbeats 1500000 in
theorem history_domain :
    (history).atomCodes (.variable 3) = some (laterDomain body) := rfl

private theorem evaluated_selected {scope : Scope.{0}} {P : SignatureIdentityCompiler.Context.{0}}
    {over : Map P scope.total} {written : RawTerm}
    (code : CheckedCode host over written) (locals : Locals host over) (other : OtherCodes host)
    (found : selectCode other locals written = some code) :
    evaluatedCode other locals code.checked = some code.witness := by
  unfold evaluatedCode
  rw [found]
  rfl

set_option maxHeartbeats 1500000 in
theorem history_method :
    (history).members (.variable 0) = some (methodReading body) := by
  change ((history).points 0).map Reading.ofPoint = _
  have present : 0 < (state).written.length := by change 0 < 4; decide
  let selected := (history).locate (Trace.slotIndex 0 present)
  let tail : Fields host (afterMethod body) [] := .empty _
  let display : DisplayedFields tail (afterErase body) := .empty _
  let reference : FieldSuffix (host := host) selected.1 selected.2.1 (afterMethod body) _ (afterErase body) :=
    ⟨⟨extendedScope, _, extendedErase, extended.compiled.locals, methodSource, formation body,
      method_derives body, methodStep body, method_field_accepted body⟩, _, tail, display, rfl, rfl, HEq.rfl⟩
  have checked := FieldSuffix.decodedPoint_known (methodCode body) extended.compiled.locals tail display
    (method_field_accepted body) (evaluated_selected (methodCode body) extended.compiled.locals _ (method_code_selected body))
  have selectedPoint := (history).points_of_decodedPoint 0 present (source := sourceCode) rfl (reference := reference) rfl rfl rfl checked
  let read := fun (value : Option (Point (host := host) (afterErase body) 0)) => value.map Reading.ofPoint
  exact congrArg read selectedPoint

private abbrev firstErase := fieldErase (universeDisplay initial start)
private def earlierAnnotation : CheckedCode host firstErase (.variable 0) := CheckedCode.ofUniverse start
private def sortLocals : Locals host firstErase := (Locals.empty (host := host) (over := start)).bindUniverse

private def earlierPointField :=
  SignatureKaposiKovacsDisplayedDerivedMember.canonicalStep earlierAnnotation sortLocals

private theorem earlier_point_accepted :
    compileField noOtherCodes noCodeIdentities sortLocals (Recipe.ofDerives (.decode earlierAnnotation.checked)) =
      some earlierPointField :=
  SignatureKaposiKovacsDisplayedDerivedMember.compileField_expected earlierAnnotation noOtherCodes noCodeIdentities sortLocals rfl

set_option maxHeartbeats 1500000 in
theorem history_point :
    (history).members (.variable 2) = some (laterPoint body) := by
  change ((history).points 2).map Reading.ofPoint = _
  have present : 2 < (state).written.length := by change 2 < 4; decide
  let tail : Fields host previous [SignatureKaposiKovacsDisplayedPathProduct.Example.source, methodSource] :=
    .extend fieldType checkedRecipe.recipe.derives (.extend (formation body) (method_derives body) (.empty _))
  let display : DisplayedFields tail erase := .extend field.family (.extend (methodFamily body) (.empty _))
  let reference : FieldSuffix (host := host) noOtherCodes noCodeIdentities (afterMethod body) _ (afterErase body) :=
    ⟨⟨initial.bind .universeType, _, firstErase, sortLocals, .decode (.variable 0), .decoded earlierAnnotation.code,
      .decode earlierAnnotation.checked, earlierPointField, earlier_point_accepted⟩, _, tail, display, rfl, rfl, HEq.rfl⟩
  have checked := FieldSuffix.decodedPoint_known earlierAnnotation sortLocals tail display earlier_point_accepted
    (evaluated_selected earlierAnnotation sortLocals noOtherCodes rfl)
  have selectedPoint := (history).points_of_decodedPoint 2 present (source := .variable 0) rfl (reference := reference) rfl rfl rfl checked
  let read := fun (value : Option (Point (host := host) (afterErase body) 2)) => value.map Reading.ofPoint
  exact congrArg read selectedPoint

theorem read_code_slot {current : Scope.{0}} {P : SignatureIdentityCompiler.Context.{0}} {over : Map P current.total}
    (roots : Roots host over) (codes : Codes host over) (members : Members host over) (betas : MemberBetas host over)
    (calls : MemberJs host over) (codeRules : CodeRules host over)
    {slot : Nat} {code : CheckedCode host over (.variable slot)}
    (found : codes (.variable slot) = some code) :
    readCodeWith roots codes members betas (.variable slot) calls codeRules = some code := by
  change ((((codes (.variable slot)).map Readback.code).orElse (fun _ => (members (.variable slot)).map Readback.member)).orElse
    (fun _ => (roots slot).map Readback.stage)).bind Readback.asCode = _
  rw [found]
  rfl

theorem read_member_slot {current : Scope.{0}} {P : SignatureIdentityCompiler.Context.{0}} {over : Map P current.total}
    (roots : Roots host over) (codes : Codes host over) (members : Members host over) (betas : MemberBetas host over)
    (calls : MemberJs host over) (codeRules : CodeRules host over)
    {slot : Nat} {member : Reading host over (.variable slot)}
    (code : codes (.variable slot) = none) (found : members (.variable slot) = some member) :
    readMemberWith roots codes members betas (.variable slot) calls codeRules = some member := by
  change ((((codes (.variable slot)).map Readback.code).orElse (fun _ => (members (.variable slot)).map Readback.member)).orElse
    (fun _ => (roots slot).map Readback.stage)).bind Readback.asMember = _
  rw [code, found]
  rfl

private theorem compound_base_none {current : Scope.{0}} {P : SignatureIdentityCompiler.Context.{0}} {over : Map P current.total}
    (roots : Roots host over) (codes : Codes host over) (members : Members host over)
    (domain : CheckedCode host over (.variable 3)) (point : Reading host over (.variable 2))
    (method : Reading host over (.variable 0))
    (typeRead : readCodeWith roots codes members noMemberBetas (.variable 3) = some domain)
    (pointRead : readMemberWith roots codes members noMemberBetas (.variable 2) = some point)
    (methodRead : readMemberWith roots codes members noMemberBetas (.variable 0) = some method)
    (noCode : codes laterBetaSource = none) (noMember : members laterBetaSource = none) :
    readMember roots codes members laterBetaSource = none := by
  unfold readCodeWith at typeRead
  unfold readMemberWith at pointRead methodRead
  unfold readMember evaluate
  rw [laterBetaSource, evaluateWith]
  simp only [Option.bind_eq_bind, typeRead, Option.bind_some, pointRead, methodRead]
  change (((codes laterBetaSource).map Readback.code).orElse (fun _ => (members laterBetaSource).map Readback.member)).bind _ = none
  rw [noCode, noMember]
  rfl

/-- The motive used by the default reader is the declaration's
recorded body, associated to the actual lexical method slot. -/
theorem history_motive_recorded (present : 0 < (state).written.length) :
    (history).motiveAt (Trace.slotIndex 0 present) = some (methodMotive body) := rfl

set_option maxHeartbeats 1500000 in
theorem history_motive_rechecks :
    (history).recheckedMotiveAt (laterDomain body) (laterLift body) 0 1 = recheckLaterMotive body := by
  have present : 0 < (state).written.length := by change 0 < 4; decide
  have found := (history).recheckedMotiveAt_of_entry (laterDomain body) (laterLift body)
    (methodIndex := 0) (slot := 1) present (history_motive_recorded body present)
  let reference := ((history).locate (Trace.slotIndex 0 present)).2.2
  have shifted : (methodMotive body).AtShift (typeSource := .variable 3) (pointSource := .variable 2)
      (reference.rest.length + 1) 1 := ⟨rfl, rfl, rfl⟩
  have exactPoint : (methodMotive body).Compatible (laterDomain body) (laterLift body)
      reference.motiveNativePrefix reference.motiveDisplayedPrefix :=
    ⟨method_opening_type body, method_opening_predicate body, method_opening_point body, method_opening_payload body⟩
  exact found.trans (reference.recheckMotive_replays (methodMotive body) (laterDomain body) (laterLift body) 1 shifted exactPoint)

set_option maxHeartbeats 1500000 in
theorem history_beta_replays {result : Reading host (afterErase body) laterBetaSource}
    (found : betaDisplayed body = some result) :
    (history).memberExpression laterBetaSource = some result := by
  let roots : Roots host (current := afterMethod body) (afterErase body) := (history).roots
  let codes : Codes host (scope := afterMethod body) (afterErase body) := (history).atomCodes
  let members : Members host (current := afterMethod body) (afterErase body) := (history).members
  let betas : MemberBetas host (scope := afterMethod body) (afterErase body) := (history).proofMotiveReads
  let calls : MemberJs host (scope := afterMethod body) (afterErase body) := (history).proofMotiveCalls
  let rules : CodeRules host (scope := afterMethod body) (afterErase body) := (history).codeMotiveRules
  have code : codes (.variable 3) = some (laterDomain body) := history_domain body
  have old : members (.variable 2) = some (laterPoint body) := history_point body
  have fresh : members (.variable 0) = some (methodReading body) := history_method body
  have base := compound_base_none roots codes members (laterDomain body) (laterPoint body) (methodReading body)
    (read_code_slot roots codes members noMemberBetas noMemberJs noCodeRules code)
    (read_member_slot roots codes members noMemberBetas noMemberJs noCodeRules rfl old)
    (read_member_slot roots codes members noMemberBetas noMemberJs noCodeRules rfl fresh) rfl rfl
  have pointLift : tryLiftAtCompatible (laterDomain body) (laterPoint body) = some (laterLift body) := by
    unfold tryLiftAtCompatible
    rw [later_lift_reads body]
    rfl
  have calculated : readProofBetaWith (laterDomain body) (laterLift body) (slot := 1) (methodReading body)
      ((history).recheckedMotiveAt (laterDomain body) (laterLift body) 0 1) = some result := by
    rw [history_motive_rechecks body]
    exact found
  exact (history).memberExpression_ofProofMotive (slot := 1) base
    (read_code_slot roots codes members betas calls rules code)
    (read_member_slot roots codes members betas calls rules rfl old)
    (read_member_slot roots codes members betas calls rules rfl fresh)
    ((history).proofMotiveReads_ofRecorded (laterDomain body) (laterPoint body) (methodReading body) pointLift calculated)

/-- The default History reader uses the installed annotation, point,
and method, reopens the recorded compound motive, and reproduces the
actual native β. No caller-supplied member or β reader is used. -/
theorem actual_history_beta :
    ∃ result : Reading host (afterErase actualOpenedCode) laterBetaSource,
      (withMethod actualOpenedCode).accepted.memberExpression laterBetaSource = some result ∧
        RawTerm.elaborate host (afterMethod actualOpenedCode) laterBetaSource = some result.lexical := by
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp (beta_displayed_accepts actualOpenedCode)
  exact ⟨result, history_beta_replays actualOpenedCode found, beta_displayed_native actualOpenedCode found⟩

/-- Starting at the accepted three-field signature, the default
compiler installs the method and the default reader checks beta in
the resulting signature. -/
theorem automatic_method_and_beta (fallback : OtherCodes host) :
    ∃ result : Reading host (afterErase actualOpenedCode) laterBetaSource,
      extended.advanceRecursive fallback methodSource = some (withMethod actualOpenedCode) ∧
      (withMethod actualOpenedCode).accepted.memberExpression laterBetaSource = some result ∧
      RawTerm.elaborate host (afterMethod actualOpenedCode) laterBetaSource = some result.lexical := by
  obtain ⟨result, readback, native⟩ := actual_history_beta
  exact ⟨result, automatic_method_install fallback, readback, native⟩

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductHistoryExample
