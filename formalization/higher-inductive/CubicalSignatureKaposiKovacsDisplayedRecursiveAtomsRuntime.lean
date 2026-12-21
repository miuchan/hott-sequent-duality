import CubicalSignatureKaposiKovacsDisplayedRecursiveArgumentRuntime
import CubicalSignatureKaposiKovacsDisplayedRecursiveAtoms
import CubicalSignatureKaposiKovacsDisplayedRecursiveIdentity
import CubicalSignatureKaposiKovacsDisplayedRecursiveJArguments
import CubicalSignatureKaposiKovacsDisplayedBetaReadingDerived
import CubicalSignatureKaposiKovacsDisplayedCompoundJCursor

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveAtoms

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedCodePathField (DeclaredPath)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Roots Members Stage CodeStage tryLiftAt)
open SignatureKaposiKovacsDisplayedSmallIdentity (memberIdentityChecked)
open SignatureKaposiKovacsDisplayedRecursiveJ (ConstantCall readReflexive readLiftedCall)
open SignatureKaposiKovacsDisplayedCompoundJHistory (Selected fromStage)
open SignatureKaposiKovacsDisplayedCompoundJ (openedDomainCode motiveSource)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {E : Context.{u}} {over : Map E scope.total}

abbrev Codes (host : Host.{u}) {scope : Scope.{u}} {E : Context.{u}} (over : Map E scope.total) :=
  (source : RawTerm) → Option (CheckedCode host over source)

def readMemberJ (codes : Codes host over) {rawCode rawPoint rawMethod : RawTerm}
    (domain : CheckedCode host over rawCode) (point : Reading host over rawPoint)
    (method : Reading host over rawMethod) (motive endpoint proof : RawTerm) :
    (Unit → Option (Reading host over endpoint)) → (Unit → Option (Reading host over proof)) →
    Option (Reading host over (.memberJ rawCode rawPoint motive rawMethod endpoint proof)) := by
  classical
  intro endpointRead proofRead
  exact match motive with
  | .variable (slot+2) => do
    let result ← codes (.variable slot)
    let start ← tryLiftAt domain point
    let reflexivityCase ← tryLiftAt result method
    let reflexive := if same : endpoint = rawPoint ∧ proof = .memberRefl rawCode rawPoint then
      same.1.symm ▸ same.2.symm ▸ readReflexive domain start result reflexivityCase else none
    reflexive.orElse fun _ => do
      let reached ← endpointRead ()
      let path ← proofRead ()
      return (← readLiftedCall domain start result reflexivityCase reached path).reading
  | _ => none

private theorem readJ_reflexive (codes : Codes host over) {rawCode rawPoint rawMethod : RawTerm} {slot : Nat}
    {domain : CheckedCode host over rawCode} {point : Reading host over rawPoint}
    {method : Reading host over rawMethod} {result : CheckedCode host over (.variable slot)}
    {start : SignatureKaposiKovacsDisplayedSmallIdentity.LiftedMember over domain.code domain.witness host rawPoint}
    {reflexivityCase : SignatureKaposiKovacsDisplayedSmallIdentity.LiftedMember over result.code result.witness host rawMethod}
    {value : Reading host over (.memberJ rawCode rawPoint (.variable (slot+2)) rawMethod rawPoint (.memberRefl rawCode rawPoint))}
    (endpoint : Unit → Option (Reading host over rawPoint))
    (proof : Unit → Option (Reading host over (.memberRefl rawCode rawPoint)))
    (resultRead : codes (.variable slot) = some result)
    (startRead : tryLiftAt domain point = some start) (methodRead : tryLiftAt result method = some reflexivityCase)
    (elimination : readReflexive domain start result reflexivityCase = some value) :
    readMemberJ codes domain point method (.variable (slot+2)) rawPoint (.memberRefl rawCode rawPoint) endpoint proof =
      some value := by
  simp only [readMemberJ, Option.bind_eq_bind, resultRead, Option.bind_some, startRead, methodRead]
  have exactSource : True ∧ True := ⟨trivial, trivial⟩
  rw [dite_eq_left exactSource]
  rw [elimination]
  rfl

def readMemberBeta (roots : Roots host over) (codes : Codes host over) {rawCode rawPoint rawMethod : RawTerm}
    (domain : CheckedCode host over rawCode) (point : Reading host over rawPoint)
    (method : Reading host over rawMethod) (motive : RawTerm) :
    Option (Reading host over (.memberBeta rawCode rawPoint motive rawMethod)) :=
  match motive with
  | .variable (slot+2) => do
    let result ← codes (.variable slot)
    let start ← tryLiftAt domain point
    let reflexivityCase ← tryLiftAt result method
    return SignatureKaposiKovacsDisplayedBetaReading.ConstantMember.reading domain start result reflexivityCase
      (SignatureKaposiKovacsDisplayedDerivedJ.native domain start result reflexivityCase)
  | .positiveApply (.variable (slot+2)) (.variable 1) => do
    let .code stage ← roots slot | none
    let chosen ← fromStage domain stage
    let start ← tryLiftAt domain point
    let code := openedDomainCode domain start
    match host.identity.decide code code with
    | .isTrue reflexive => chosen.readBetaAt start method reflexive
    | .isFalse _ => none
  | _ => none

def readCodeBeta {rawPoint rawMethod : RawTerm} (point : CheckedCode host over rawPoint)
    (method : Reading host over rawMethod) (motive : RawTerm) :
    Option (Reading host over (.codeBeta rawPoint motive rawMethod)) :=
  match motive with
  | .variable 1 => do
    let reflexivityCase ← tryLiftAt point method
    return SignatureKaposiKovacsDisplayedBetaReading.VaryingCode.reading point reflexivityCase
      (SignatureKaposiKovacsDisplayedVaryingJ.native point reflexivityCase)
  | _ => none

inductive Readback (host : Host.{u}) {scope : Scope.{u}} {E : Context.{u}} (over : Map E scope.total)
    (source : RawTerm) where
  | stage (stage : Stage host over source)
  | code (code : CheckedCode host over source)
  | member (member : Reading host over source)

namespace Readback

variable {source : RawTerm}

def asCode : Readback host over source → Option (CheckedCode host over source)
  | .code selected => some selected
  | .stage selected => selected.finishCode
  | .member _ => none

def asMember : Readback host over source → Option (Reading host over source)
  | .member selected => some selected
  | .stage selected => selected.finishMember
  | .code _ => none

def asStage : Readback host over source → Option (Stage host over source)
  | .stage selected => some selected
  | .code _ | .member _ => none

def asCodePath : Readback host over source → Option (DeclaredPath (host := host) (over := over) source)
  | .stage selected => selected.finishCodePath
  | .code _ | .member _ => none

end Readback

variable (roots : Roots host over) (codes : Codes host over) (members : Members host over)

private def available (source : RawTerm) : Option (Readback host over source) :=
  ((codes source).map .code).orElse fun _ => (members source).map .member

/-- Additional native member-beta fragments receive the already
checked proper children. Built-in readers retain priority. -/
abbrev MemberBetas (host : Host.{u}) {scope : Scope.{u}} {E : Context.{u}} (over : Map E scope.total) :=
  ∀ {type written method : RawTerm}, CheckedCode host over type → Reading host over written →
    Reading host over method → (motive : RawTerm) →
    Option (Reading host over (.memberBeta type written motive method))

def noMemberBetas : MemberBetas host over := fun {_ _ _} _ _ _ _ => none

/-- Additional member eliminators can read the endpoint and proof from
the same recursive call after the built-in eliminator declines. -/
abbrev MemberJs (host : Host.{u}) {scope : Scope.{u}} {E : Context.{u}} (over : Map E scope.total) :=
  ∀ {type written method endpoint proof : RawTerm}, CheckedCode host over type → Reading host over written →
    Reading host over method → (motive : RawTerm) →
    (Unit → Option (Reading host over endpoint)) → (Unit → Option (Reading host over proof)) →
    Option (Reading host over (.memberJ type written motive method endpoint proof))

def noMemberJs : MemberJs host over := fun {_ _ _ _ _} _ _ _ _ _ _ => none

abbrev CodeBetas (host : Host.{u}) {scope : Scope.{u}} {E : Context.{u}} (over : Map E scope.total) :=
  ∀ {written method : RawTerm}, CheckedCode host over written → Reading host over method → (motive : RawTerm) →
    Option (Reading host over (.codeBeta written motive method))

abbrev CodeJs (host : Host.{u}) {scope : Scope.{u}} {E : Context.{u}} (over : Map E scope.total) :=
  ∀ {written method endpoint : RawTerm}, CheckedCode host over written → Reading host over method →
    CheckedCode host over endpoint → (motive proof : RawTerm) →
    (Unit → Option (DeclaredPath (host := host) (over := over) proof)) →
    Option (Reading host over (.codeJ written motive method endpoint proof))

abbrev CodePaths (host : Host.{u}) {scope : Scope.{u}} {E : Context.{u}} (over : Map E scope.total) :=
  (source : RawTerm) → Option (DeclaredPath (host := host) (over := over) source)

abbrev SmallApplications (host : Host.{u}) {scope : Scope.{u}} {E : Context.{u}} (over : Map E scope.total) :=
  ∀ {function : RawTerm}, Reading host over function → (token : Nat) →
    Option (Reading host over (.infinitaryApply function token))

/-- Scoped hooks for checked universe identities and external small products. -/
structure CodeRules (host : Host.{u}) {scope : Scope.{u}} {E : Context.{u}} (over : Map E scope.total) where
  beta : CodeBetas host over
  elim : CodeJs host over
  paths : CodePaths host over := fun _ => none
  product : (token : Nat) → (body : RawTerm) →
    Option (CheckedCode host over (.infinitaryProduct token body)) := fun _ _ => none
  smallApply : SmallApplications host over := fun {_} _ _ => none

def noCodeRules : CodeRules host over :=
  { beta := fun {_ _} _ _ _ => none, elim := fun {_ _ _} _ _ _ _ _ _ => none }

/-- Read applications and the two native member identity rules over
their actual written children. A selected domain and each selected
member retain independent source checks and displayed projections. -/
def evaluateWith (betas : MemberBetas host over) :
    (source : RawTerm) → (calls : MemberJs host over := noMemberJs) →
      (codeRules : CodeRules host over := noCodeRules) → Option (Readback host over source)
  | .variable slot, _, _ => (available codes members (.variable slot)).orElse
      fun _ => (roots slot).map .stage
  | .externalApply function token, calls, codeRules =>
    (do
      let fn ← (evaluateWith betas function calls codeRules).bind Readback.asStage
      return Readback.stage (← fn.external token)).orElse
      fun _ => available codes members (.externalApply function token)
  | .positiveApply function operand, calls, codeRules =>
    (do
      let fn ← (evaluateWith betas function calls codeRules).bind Readback.asStage
      let point ← (evaluateWith betas operand calls codeRules).bind Readback.asMember
      return Readback.stage (← fn.positive point)).orElse
      fun _ => available codes members (.positiveApply function operand)
  | .memberIdentity type left right, calls, codeRules =>
    (do
      let domain ← (evaluateWith betas type calls codeRules).bind Readback.asCode
      let first ← (evaluateWith betas left calls codeRules).bind Readback.asMember
      let next ← (evaluateWith betas right calls codeRules).bind Readback.asMember
      let start ← tryLiftAt domain first
      let endPoint ← tryLiftAt domain next
      return Readback.code (memberIdentityChecked domain start endPoint)).orElse
      fun _ => available codes members (.memberIdentity type left right)
  | .memberRefl type written, calls, codeRules =>
    (do
      let domain ← (evaluateWith betas type calls codeRules).bind Readback.asCode
      let member ← (evaluateWith betas written calls codeRules).bind Readback.asMember
      let selected ← tryLiftAt domain member
      return Readback.member (reflexive domain selected)).orElse
      fun _ => available codes members (.memberRefl type written)
  | .memberJ type written motive method endpoint proof, calls, codeRules =>
    (do
      let domain ← (evaluateWith betas type calls codeRules).bind Readback.asCode
      let point ← (evaluateWith betas written calls codeRules).bind Readback.asMember
      let reflexivityCase ← (evaluateWith betas method calls codeRules).bind Readback.asMember
      let readEndpoint := fun (_ : Unit) => (evaluateWith betas endpoint calls codeRules).bind Readback.asMember
      let readProof := fun (_ : Unit) => (evaluateWith betas proof calls codeRules).bind Readback.asMember
      return Readback.member (← (readMemberJ codes domain point reflexivityCase motive endpoint proof readEndpoint readProof).orElse
        fun _ => calls domain point reflexivityCase motive readEndpoint readProof)).orElse
      fun _ => available codes members (.memberJ type written motive method endpoint proof)
  | .memberBeta type written motive method, calls, codeRules =>
    (do
      let domain ← (evaluateWith betas type calls codeRules).bind Readback.asCode
      let point ← (evaluateWith betas written calls codeRules).bind Readback.asMember
      let reflexivityCase ← (evaluateWith betas method calls codeRules).bind Readback.asMember
      return Readback.member (← (readMemberBeta roots codes domain point reflexivityCase motive).orElse
        fun _ => betas domain point reflexivityCase motive)).orElse
      fun _ => available codes members (.memberBeta type written motive method)
  | .codeBeta written motive method, calls, codeRules =>
    (do
      let point ← (evaluateWith betas written calls codeRules).bind Readback.asCode
      let reflexivityCase ← (evaluateWith betas method calls codeRules).bind Readback.asMember
      return Readback.member (← (readCodeBeta point reflexivityCase motive).orElse
        fun _ => codeRules.beta point reflexivityCase motive)).orElse
      fun _ => available codes members (.codeBeta written motive method)
  | .codeJ written motive method endpoint proof, calls, codeRules =>
    (do
      let point ← (evaluateWith betas written calls codeRules).bind Readback.asCode
      let reflexivityCase ← (evaluateWith betas method calls codeRules).bind Readback.asMember
      let reached ← (evaluateWith betas endpoint calls codeRules).bind Readback.asCode
      let readProof := fun (_ : Unit) =>
        ((evaluateWith betas proof calls codeRules).bind Readback.asCodePath).orElse fun _ => codeRules.paths proof
      return Readback.member (← codeRules.elim point reflexivityCase reached motive proof readProof)).orElse
      fun _ => available codes members (.codeJ written motive method endpoint proof)
  | .infinitaryProduct token body, _, codeRules =>
    ((codeRules.product token body).map Readback.code).orElse
      fun _ => available codes members (.infinitaryProduct token body)
  | .infinitaryApply function token, calls, codeRules =>
    (do
      let selected ← (evaluateWith betas function calls codeRules).bind Readback.asMember
      return Readback.member (← codeRules.smallApply selected token)).orElse
      fun _ => available codes members (.infinitaryApply function token)
  | source, _, _ => available codes members source
termination_by structural source _ _ => source

def evaluate (source : RawTerm) : Option (Readback host over source) :=
  evaluateWith roots codes members noMemberBetas source

def readCodeWith (betas : MemberBetas host over) (source : RawTerm) (calls : MemberJs host over := noMemberJs)
    (codeRules : CodeRules host over := noCodeRules) :
    Option (CheckedCode host over source) :=
  (evaluateWith roots codes members betas source calls codeRules).bind Readback.asCode

def readMemberWith (betas : MemberBetas host over) (source : RawTerm) (calls : MemberJs host over := noMemberJs)
    (codeRules : CodeRules host over := noCodeRules) :
    Option (Reading host over source) :=
  (evaluateWith roots codes members betas source calls codeRules).bind Readback.asMember

def readCodePathWith (betas : MemberBetas host over) (source : RawTerm) (calls : MemberJs host over := noMemberJs)
    (codeRules : CodeRules host over := noCodeRules) :
    Option (DeclaredPath (host := host) (over := over) source) :=
  ((evaluateWith roots codes members betas source calls codeRules).bind Readback.asCodePath).orElse fun _ => codeRules.paths source

def readCode (source : RawTerm) : Option (CheckedCode host over source) :=
  (evaluate roots codes members source).bind Readback.asCode

def readMember (source : RawTerm) : Option (Reading host over source) :=
  (evaluate roots codes members source).bind Readback.asMember

theorem code_source {source : RawTerm} {code : CheckedCode host over source}
    (_read : readCode roots codes members source = some code) :
    RawTerm.code host scope source = some code.code :=
  code.checked

theorem member_source {source : RawTerm} {member : Reading host over source}
    (_read : readMember roots codes members source = some member) :
    RawTerm.elaborate host scope source = some member.lexical :=
  member.checked

theorem evaluate_reflexive_with (betas : MemberBetas host over) (calls : MemberJs host over)
    (codeRules : CodeRules host over) {type written : RawTerm} {domain : CheckedCode host over type}
    {member : Reading host over written}
    {selected : SignatureKaposiKovacsDisplayedSmallIdentity.LiftedMember over domain.code domain.witness host written}
    (typeRead : readCodeWith roots codes members betas type calls codeRules = some domain)
    (pointRead : readMemberWith roots codes members betas written calls codeRules = some member)
    (lifted : tryLiftAt domain member = some selected) :
    evaluateWith roots codes members betas (.memberRefl type written) calls codeRules = some (.member (reflexive domain selected)) := by
  unfold readCodeWith at typeRead
  unfold readMemberWith at pointRead
  simp only [evaluateWith, Option.bind_eq_bind, typeRead, Option.bind_some, pointRead, lifted, Option.pure_def, Option.orElse_some]

theorem evaluate_reflexive {type written : RawTerm} {domain : CheckedCode host over type}
    {member : Reading host over written}
    {selected : SignatureKaposiKovacsDisplayedSmallIdentity.LiftedMember over domain.code domain.witness host written}
    (typeRead : readCode roots codes members type = some domain)
    (pointRead : readMember roots codes members written = some member)
    (lifted : tryLiftAt domain member = some selected) :
    evaluate roots codes members (.memberRefl type written) = some (.member (reflexive domain selected)) :=
  evaluate_reflexive_with roots codes members noMemberBetas noMemberJs noCodeRules typeRead pointRead lifted

theorem evaluate_identity {type left right : RawTerm} {domain : CheckedCode host over type}
    {first : Reading host over left} {next : Reading host over right}
    {start : SignatureKaposiKovacsDisplayedSmallIdentity.LiftedMember over domain.code domain.witness host left}
    {endPoint : SignatureKaposiKovacsDisplayedSmallIdentity.LiftedMember over domain.code domain.witness host right}
    (typeRead : readCode roots codes members type = some domain)
    (firstRead : readMember roots codes members left = some first)
    (nextRead : readMember roots codes members right = some next)
    (firstLift : tryLiftAt domain first = some start)
    (nextLift : tryLiftAt domain next = some endPoint) :
    evaluate roots codes members (.memberIdentity type left right) =
      some (.code (memberIdentityChecked domain start endPoint)) := by
  unfold readCode evaluate at typeRead
  unfold readMember evaluate at firstRead nextRead
  simp only [evaluate, evaluateWith, Option.bind_eq_bind, typeRead, Option.bind_some, firstRead, nextRead, firstLift, nextLift,
    Option.pure_def, Option.orElse_some]

theorem evaluate_member_j_reflexive {type written method : RawTerm} {slot : Nat}
    {domain : CheckedCode host over type} {point : Reading host over written}
    {methodValue : Reading host over method} {result : CheckedCode host over (.variable slot)}
    {start : SignatureKaposiKovacsDisplayedSmallIdentity.LiftedMember over domain.code domain.witness host written}
    {reflexivityCase : SignatureKaposiKovacsDisplayedSmallIdentity.LiftedMember over result.code result.witness host method}
    {value : Reading host over (.memberJ type written (.variable (slot+2)) method written (.memberRefl type written))}
    (typeRead : readCode roots codes members type = some domain)
    (pointRead : readMember roots codes members written = some point)
    (methodValueRead : readMember roots codes members method = some methodValue)
    (resultRead : codes (.variable slot) = some result)
    (startRead : tryLiftAt domain point = some start) (methodRead : tryLiftAt result methodValue = some reflexivityCase)
    (elimination : readReflexive domain start result reflexivityCase = some value) :
    evaluate roots codes members (.memberJ type written (.variable (slot+2)) method written (.memberRefl type written)) =
      some (.member value) := by
  unfold readCode evaluate at typeRead
  unfold readMember evaluate at pointRead methodValueRead
  simp only [evaluate, evaluateWith, Option.bind_eq_bind, typeRead, Option.bind_some, pointRead, methodValueRead,
    readJ_reflexive codes _ _ resultRead startRead methodRead elimination, Option.pure_def, Option.orElse_some]

theorem evaluate_member_beta {type written method : RawTerm} {slot : Nat}
    {domain : CheckedCode host over type} {point : Reading host over written}
    {methodValue : Reading host over method} {result : CheckedCode host over (.variable slot)}
    {start : SignatureKaposiKovacsDisplayedSmallIdentity.LiftedMember over domain.code domain.witness host written}
    {reflexivityCase : SignatureKaposiKovacsDisplayedSmallIdentity.LiftedMember over result.code result.witness host method}
    (typeRead : readCode roots codes members type = some domain)
    (pointRead : readMember roots codes members written = some point)
    (methodValueRead : readMember roots codes members method = some methodValue)
    (resultRead : codes (.variable slot) = some result)
    (startRead : tryLiftAt domain point = some start) (methodRead : tryLiftAt result methodValue = some reflexivityCase) :
    evaluate roots codes members (.memberBeta type written (.variable (slot+2)) method) =
      some (.member (SignatureKaposiKovacsDisplayedBetaReading.ConstantMember.reading domain start result reflexivityCase
        (SignatureKaposiKovacsDisplayedDerivedJ.native domain start result reflexivityCase))) := by
  unfold readCode evaluate at typeRead
  unfold readMember evaluate at pointRead methodValueRead
  simp only [evaluate, evaluateWith, Option.bind_eq_bind, typeRead, Option.bind_some, pointRead, methodValueRead,
    readMemberBeta, resultRead, startRead, methodRead, Option.pure_def, Option.orElse_some]

/-- At a compound endpoint motive, both the function head and the
method are the actual accepted readings used by the native branch. -/
theorem evaluate_member_beta_compound (betas : MemberBetas host over)
    {type written method : RawTerm} {slot : Nat}
    {domain : CheckedCode host over type} {point : Reading host over written}
    {methodValue : Reading host over method} {stage : CodeStage host over (.variable slot)}
    {chosen : Selected (slot := slot) domain}
    {start : SignatureKaposiKovacsDisplayedSmallIdentity.LiftedMember over domain.code domain.witness host written}
    {value : Reading host over (.memberBeta type written (motiveSource slot) method)}
    (typeRead : readCodeWith roots codes members betas type = some domain)
    (pointRead : readMemberWith roots codes members betas written = some point)
    (methodValueRead : readMemberWith roots codes members betas method = some methodValue)
    (functionRead : roots slot = some (.code stage)) (headRead : fromStage domain stage = some chosen)
    (startRead : tryLiftAt domain point = some start)
    (admitted : host.identity.converts (openedDomainCode domain start) (openedDomainCode domain start))
    (computed : chosen.readBetaAt start methodValue admitted = some value) :
    evaluateWith roots codes members betas (.memberBeta type written (motiveSource slot) method) =
      some (.member value) := by
  have branch : readMemberBeta roots codes domain point methodValue (motiveSource slot) = some value := by
    simp only [readMemberBeta, motiveSource, Option.bind_eq_bind, functionRead, Option.bind_some, headRead, startRead]
    cases host.identity.decide (openedDomainCode domain start) (openedDomainCode domain start) with
    | isTrue _ => exact computed
    | isFalse denied => exact (denied admitted).elim
  unfold readCodeWith at typeRead
  unfold readMemberWith at pointRead methodValueRead
  simp only [evaluateWith, Option.bind_eq_bind, typeRead, Option.bind_some, pointRead, methodValueRead,
    branch, Option.orElse_some, Option.pure_def]

/-- A selected beta hook supplies the result when the built-in
reader declines these checked operands. -/
theorem evaluate_member_beta_hook (betas : MemberBetas host over)
    {calls : MemberJs host over} {codeRules : CodeRules host over}
    {type written method motive : RawTerm}
    {domain : CheckedCode host over type} {point : Reading host over written}
    {methodValue : Reading host over method}
    {value : Reading host over (.memberBeta type written motive method)}
    (typeRead : readCodeWith roots codes members betas type calls codeRules = some domain)
    (pointRead : readMemberWith roots codes members betas written calls codeRules = some point)
    (methodRead : readMemberWith roots codes members betas method calls codeRules = some methodValue)
    (builtIn : readMemberBeta roots codes domain point methodValue motive = none)
    (computed : betas domain point methodValue motive = some value) :
    evaluateWith roots codes members betas (.memberBeta type written motive method) calls codeRules = some (.member value) := by
  unfold readCodeWith at typeRead
  unfold readMemberWith at pointRead methodRead
  simp only [evaluateWith, Option.bind_eq_bind, typeRead, Option.bind_some, pointRead, methodRead,
    builtIn, Option.orElse_none, computed, Option.pure_def]
  rfl

/-- A selected eliminator hook receives the actual complete endpoint
and proof readings from the same recursive evaluator. -/
theorem evaluate_member_j_hook (betas : MemberBetas host over) (calls : MemberJs host over)
    {codeRules : CodeRules host over} {type written method motive endpoint proof : RawTerm}
    {domain : CheckedCode host over type} {point : Reading host over written}
    {methodValue : Reading host over method}
    {endpointValue : Reading host over endpoint} {proofValue : Reading host over proof}
    {value : Reading host over (.memberJ type written motive method endpoint proof)}
    (typeRead : readCodeWith roots codes members betas type calls codeRules = some domain)
    (pointRead : readMemberWith roots codes members betas written calls codeRules = some point)
    (methodRead : readMemberWith roots codes members betas method calls codeRules = some methodValue)
    (endpointRead : readMemberWith roots codes members betas endpoint calls codeRules = some endpointValue)
    (proofRead : readMemberWith roots codes members betas proof calls codeRules = some proofValue)
    (builtIn : readMemberJ codes domain point methodValue motive endpoint proof
      (fun _ => some endpointValue) (fun _ => some proofValue) = none)
    (computed : calls domain point methodValue motive
      (fun _ => some endpointValue) (fun _ => some proofValue) = some value) :
    evaluateWith roots codes members betas (.memberJ type written motive method endpoint proof) calls codeRules = some (.member value) := by
  unfold readCodeWith at typeRead
  unfold readMemberWith at pointRead methodRead endpointRead proofRead
  simp only [evaluateWith, Option.bind_eq_bind, typeRead, Option.bind_some, pointRead, methodRead,
    endpointRead, proofRead, builtIn, Option.orElse_none, computed, Option.pure_def]
  rfl

/-- A proof-dependent beta hook runs after both ordinary readers
decline this separate motive shape. -/
theorem evaluate_member_beta_proof_hook (betas : MemberBetas host over)
    {calls : MemberJs host over}
    {type written method : RawTerm} {slot : Nat}
    {domain : CheckedCode host over type} {point : Reading host over written}
    {methodValue : Reading host over method}
    {value : Reading host over (.memberBeta type written (.positiveApply (motiveSource slot) (.variable 0)) method)}
    (typeRead : readCodeWith roots codes members betas type calls = some domain)
    (pointRead : readMemberWith roots codes members betas written calls = some point)
    (methodValueRead : readMemberWith roots codes members betas method calls = some methodValue)
    (computed : betas domain point methodValue (.positiveApply (motiveSource slot) (.variable 0)) = some value) :
    evaluateWith roots codes members betas
      (.memberBeta type written (.positiveApply (motiveSource slot) (.variable 0)) method) calls =
        some (.member value) :=
  evaluate_member_beta_hook roots codes members betas typeRead pointRead methodValueRead rfl computed

/-- The proof-dependent eliminator receives both proper argument
readings from the same recursive evaluator. -/
theorem evaluate_member_j_proof_hook (betas : MemberBetas host over) (calls : MemberJs host over)
    {type written method endpoint proof : RawTerm} {slot : Nat}
    {domain : CheckedCode host over type} {point : Reading host over written}
    {methodValue : Reading host over method} {endpointValue : Reading host over endpoint} {proofValue : Reading host over proof}
    {value : Reading host over (.memberJ type written (.positiveApply (motiveSource slot) (.variable 0)) method endpoint proof)}
    (typeRead : readCodeWith roots codes members betas type calls = some domain)
    (pointRead : readMemberWith roots codes members betas written calls = some point)
    (methodRead : readMemberWith roots codes members betas method calls = some methodValue)
    (endpointRead : readMemberWith roots codes members betas endpoint calls = some endpointValue)
    (proofRead : readMemberWith roots codes members betas proof calls = some proofValue)
    (computed : calls domain point methodValue (.positiveApply (motiveSource slot) (.variable 0))
      (fun _ => some endpointValue) (fun _ => some proofValue) = some value) :
    evaluateWith roots codes members betas
      (.memberJ type written (.positiveApply (motiveSource slot) (.variable 0)) method endpoint proof) calls =
        some (.member value) :=
  evaluate_member_j_hook roots codes members betas calls typeRead pointRead methodRead endpointRead proofRead rfl computed

theorem evaluate_code_beta_hook (betas : MemberBetas host over) (calls : MemberJs host over)
    (codeRules : CodeRules host over) {written method motive : RawTerm}
    {point : CheckedCode host over written} {methodValue : Reading host over method}
    {value : Reading host over (.codeBeta written motive method)}
    (pointRead : readCodeWith roots codes members betas written calls codeRules = some point)
    (methodRead : readMemberWith roots codes members betas method calls codeRules = some methodValue)
    (builtIn : readCodeBeta point methodValue motive = none)
    (computed : codeRules.beta point methodValue motive = some value) :
    evaluateWith roots codes members betas (.codeBeta written motive method) calls codeRules = some (.member value) := by
  unfold readCodeWith at pointRead
  unfold readMemberWith at methodRead
  simp only [evaluateWith, Option.bind_eq_bind, pointRead, Option.bind_some, methodRead,
    builtIn, Option.orElse_none, computed, Option.pure_def]
  rfl

theorem evaluate_code_j_hook (betas : MemberBetas host over) (calls : MemberJs host over)
    (codeRules : CodeRules host over) {written method motive endpoint proof : RawTerm}
    {point : CheckedCode host over written} {methodValue : Reading host over method}
    {endpointValue : CheckedCode host over endpoint}
    {value : Reading host over (.codeJ written motive method endpoint proof)}
    (pointRead : readCodeWith roots codes members betas written calls codeRules = some point)
    (methodRead : readMemberWith roots codes members betas method calls codeRules = some methodValue)
    (endpointRead : readCodeWith roots codes members betas endpoint calls codeRules = some endpointValue)
    (computed : codeRules.elim point methodValue endpointValue motive proof
      (fun _ => readCodePathWith roots codes members betas proof calls codeRules) = some value) :
    evaluateWith roots codes members betas (.codeJ written motive method endpoint proof) calls codeRules = some (.member value) := by
  unfold readCodeWith at pointRead endpointRead
  unfold readMemberWith at methodRead
  unfold readCodePathWith at computed
  simp only [evaluateWith, Option.bind_eq_bind, pointRead, Option.bind_some, methodRead, endpointRead, computed, Option.pure_def]
  rfl

/-- A successful external product hook contributes its actual checked code before the fallback. -/
theorem evaluate_infinitary_product_hook (betas : MemberBetas host over) (calls : MemberJs host over)
    (codeRules : CodeRules host over) {token : Nat} {body : RawTerm}
    {value : CheckedCode host over (.infinitaryProduct token body)}
    (found : codeRules.product token body = some value) :
    evaluateWith roots codes members betas (.infinitaryProduct token body) calls codeRules = some (.code value) := by
  simp only [evaluateWith, found, Option.map_some, Option.orElse_some]

/-- A small application uses the structurally evaluated function and its scoped product witness. -/
theorem evaluate_infinitary_apply_hook (betas : MemberBetas host over) (calls : MemberJs host over)
    (codeRules : CodeRules host over) {function : RawTerm} {token : Nat}
    {selected : Reading host over function} {value : Reading host over (.infinitaryApply function token)}
    (fn : readMemberWith roots codes members betas function calls codeRules = some selected)
    (found : codeRules.smallApply selected token = some value) :
    evaluateWith roots codes members betas (.infinitaryApply function token) calls codeRules = some (.member value) := by
  unfold readMemberWith at fn
  simp only [evaluateWith, Option.bind_eq_bind, fn, Option.bind_some, found, Option.pure_def, Option.orElse_some]

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveAtoms
