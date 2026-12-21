import CubicalSignatureKaposiKovacsDisplayedComputedApplicationCongruence
import CubicalSignatureKaposiKovacsDisplayedProductMotiveRecheck

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Readback CodeRules evaluate_code_j_hook evaluate_member_j_hook evaluate_infinitary_product_hook readMemberJ)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (PathInput openedScope openedErase)
open SignatureKaposiKovacsDisplayedExternal (retain)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (compile)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (readReflexivePath)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening)
open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAtCompatible)

universe u

noncomputable section

private def recoveredAt (host : Host.{u}) (depth : Nat) : ScopeReader host :=
  fun reader written => evaluateRecovered depth reader written

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  (reader : Reader host over)

private abbrev recoveredMember (depth : Nat) (source : RawTerm) :=
  (evaluateRecovered depth reader source).bind Readback.asMember

private abbrev fallbackRead (source : RawTerm) : Option (Readback host over source) :=
  ((reader.codes source).map Readback.code).orElse fun _ => (reader.members source).map Readback.member

private def recoveryCut (depth : Nat) {function : RawTerm} (selected : Reading host over function) (token : Nat) :
    Option (Reading host over (.infinitaryApply function token)) :=
  (reader.readInfinitaryApplication selected token).orElse fun _ =>
    let source := RawTerm.infinitaryApply function token
    if (reader.codes source).isSome || (reader.members source).isSome then none
    else reader.readComputedWithReveal (recoveredAt host depth) selected token

/-- The function is read at the current depth. A computed cut uses
the preceding depth for its own rereads. -/
theorem evaluateRecovered_apply_succ (depth : Nat) (function : RawTerm) (token : Nat) :
    evaluateRecovered (depth+1) reader (.infinitaryApply function token) =
      ((recoveredMember reader (depth+1) function).bind (fun selected =>
        (recoveryCut reader depth selected token).bind fun value => some (Readback.member value))).orElse
          fun _ => fallbackRead reader (.infinitaryApply function token) :=
  rfl

private abbrev recoveredCode (depth : Nat) (source : RawTerm) :=
  (evaluateRecovered depth reader source).bind Readback.asCode

private abbrev recoveredPath (depth : Nat) (source : RawTerm) :=
  ((evaluateRecovered depth reader source).bind Readback.asCodePath).orElse fun _ => reader.paths source

private def recoveredBody (host : Host.{u}) (depth : Nat) : BodyReader host :=
  fun reader written => recoveredCode reader depth written

private def recoveredRules (depth : Nat) : CodeRules host over :=
  { universeRules reader (recoveredBody host depth) with smallApply := recoveryCut reader depth }

/-- The recovered product rule uses the selected checked codomain
read at the preceding depth in the actual external opening. -/
theorem evaluateRecovered_infinitaryProduct_succ (depth : Nat)
    {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {body : RawTerm}
    (external : host.external.type scope.base token = some domain)
    {selected : CheckedCode host (scope := scope.underExternal domain) (retain scope domain over).value body}
    (bodyRead : (evaluateRecovered depth (reader.openExternal domain) body).bind Readback.asCode = some selected) :
    evaluateRecovered (depth+1) reader (.infinitaryProduct token body) = some (.code (compile over external selected)) := by
  have found : (recoveredRules reader depth).product token body = some (compile over external selected) :=
    (infinitaryProduct_iff reader (recoveredBody host depth) external _).mpr ⟨selected, bodyRead, rfl⟩
  exact evaluate_infinitary_product_hook reader.roots reader.codes reader.members
    (memberBetas reader (recoveredBody host depth)) (memberCalls reader (recoveredBody host depth))
    (recoveredRules reader depth) found

/-- Recover the actual code J from its checked operands and opened
motive. The proof path uses the same budget as the ordinary operands. -/
theorem evaluateRecovered_codeJ_succ (depth : Nat) {source motive method endpoint proof : RawTerm}
    {domain : CheckedCode host over source} {methodValue : Reading host over method}
    {reached : CheckedCode host over endpoint}
    {body : CheckedCode host (scope := openedScope domain) (openedErase domain) motive}
    {input : PathInput domain reached proof} {value : Reading host over (.codeJ source motive method endpoint proof)}
    (startRead : (evaluateRecovered (depth+1) reader source).bind Readback.asCode = some domain)
    (methodRead : (evaluateRecovered (depth+1) reader method).bind Readback.asMember = some methodValue)
    (endpointRead : (evaluateRecovered (depth+1) reader endpoint).bind Readback.asCode = some reached)
    (bodyRead : (evaluateRecovered depth (reader.openCode domain) motive).bind Readback.asCode = some body)
    (pathRead : (readReflexivePath domain reached proof).orElse (fun _ =>
      (((evaluateRecovered (depth+1) reader proof).bind Readback.asCodePath).orElse
        (fun _ => reader.paths proof)).bind (fun path => path.checkInput domain reached)) = some input)
    (computed : SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ domain body methodValue reached input = some value) :
    evaluateRecovered (depth+1) reader (.codeJ source motive method endpoint proof) = some (.member value) := by
  have result : (recoveredRules reader depth).elim domain methodValue reached motive proof
      (fun _ => recoveredPath reader (depth+1) proof) = some value := by
    change ((recoveredCode (reader.openCode domain) depth motive).bind fun body =>
      ((readReflexivePath domain reached proof).orElse (fun _ =>
        (recoveredPath reader (depth+1) proof).bind (fun path => path.checkInput domain reached))).bind
        fun input => SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ domain body methodValue reached input) = some value
    change recoveredCode (reader.openCode domain) depth motive = some body at bodyRead
    change ((readReflexivePath domain reached proof).orElse (fun _ =>
      (recoveredPath reader (depth+1) proof).bind (fun path => path.checkInput domain reached))) = some input at pathRead
    rw [bodyRead, Option.bind_some, pathRead, Option.bind_some, computed]
  exact evaluate_code_j_hook reader.roots reader.codes reader.members
    (memberBetas reader (recoveredBody host depth)) (memberCalls reader (recoveredBody host depth))
    (recoveredRules reader depth) startRead methodRead endpointRead result

private theorem memberCalls_replays (readBody : BodyReader host)
    {type point motive method endpoint proof : RawTerm}
    {domain : CheckedCode host over type} {start : Reading host over point} {methodValue : Reading host over method}
    {reached : Reading host over endpoint} {path : Reading host over proof}
    {lifted : LiftedMember over domain.code domain.witness host point}
    {body : CheckedCode host (scope := opened domain lifted) (eraseOpening domain lifted) motive}
    {value : Reading host over (.memberJ type point motive method endpoint proof)}
    (liftedAt : tryLiftAtCompatible domain start = some lifted)
    (bodyRead : readBody (reader.openMember domain lifted) motive = some body)
    (computed : SignatureKaposiKovacsDisplayedGeneralMotive.readJ domain lifted body methodValue reached path = some value) :
    memberCalls reader readBody domain start methodValue motive (fun _ => some reached) (fun _ => some path) =
      some value := by
  unfold memberCalls
  simp only [Option.bind_eq_bind, liftedAt, Option.bind_some, bodyRead, computed]

/-- The recovered member eliminator consumes the checked motive at the
    preceding depth after opening the actual lifted point. -/
theorem evaluateRecovered_memberJ_succ (depth : Nat) {type point motive method endpoint proof : RawTerm}
    {domain : CheckedCode host over type} {start : Reading host over point} {methodValue : Reading host over method}
    {reached : Reading host over endpoint} {path : Reading host over proof}
    {lifted : LiftedMember over domain.code domain.witness host point}
    {body : CheckedCode host (scope := opened domain lifted) (eraseOpening domain lifted) motive}
    {value : Reading host over (.memberJ type point motive method endpoint proof)}
    (typeRead : (evaluateRecovered (depth+1) reader type).bind Readback.asCode = some domain)
    (pointRead : (evaluateRecovered (depth+1) reader point).bind Readback.asMember = some start)
    (methodRead : (evaluateRecovered (depth+1) reader method).bind Readback.asMember = some methodValue)
    (endpointRead : (evaluateRecovered (depth+1) reader endpoint).bind Readback.asMember = some reached)
    (proofRead : (evaluateRecovered (depth+1) reader proof).bind Readback.asMember = some path)
    (liftedAt : tryLiftAtCompatible domain start = some lifted)
    (bodyRead : (evaluateRecovered depth (reader.openMember domain lifted) motive).bind Readback.asCode = some body)
    (builtinDeclines : readMemberJ reader.codes domain start methodValue motive endpoint proof
      (fun _ => some reached) (fun _ => some path) = none)
    (computed : SignatureKaposiKovacsDisplayedGeneralMotive.readJ domain lifted body methodValue reached path = some value) :
    evaluateRecovered (depth+1) reader (.memberJ type point motive method endpoint proof) = some (.member value) := by
  exact evaluate_member_j_hook reader.roots reader.codes reader.members
    (memberBetas reader (recoveredBody host depth)) (memberCalls reader (recoveredBody host depth))
    (codeRules := recoveredRules reader depth) typeRead pointRead methodRead endpointRead proofRead builtinDeclines
    (memberCalls_replays reader (recoveredBody host depth) liftedAt bodyRead computed)

/-- The standard scoped evaluator uses the same checked branch, with the
    ordinary operand reads and motive reader at their respective depths. -/
theorem readMember_memberJ_succ (depth : Nat) {type point motive method endpoint proof : RawTerm}
    {domain : CheckedCode host over type} {start : Reading host over point} {methodValue : Reading host over method}
    {reached : Reading host over endpoint} {path : Reading host over proof}
    {lifted : LiftedMember over domain.code domain.witness host point}
    {body : CheckedCode host (scope := opened domain lifted) (eraseOpening domain lifted) motive}
    {value : Reading host over (.memberJ type point motive method endpoint proof)}
    (typeRead : readCode (depth+1) reader type = some domain)
    (pointRead : readMember (depth+1) reader point = some start)
    (methodRead : readMember (depth+1) reader method = some methodValue)
    (endpointRead : readMember (depth+1) reader endpoint = some reached)
    (proofRead : readMember (depth+1) reader proof = some path)
    (liftedAt : tryLiftAtCompatible domain start = some lifted)
    (bodyRead : readCode depth (reader.openMember domain lifted) motive = some body)
    (builtinDeclines : readMemberJ reader.codes domain start methodValue motive endpoint proof
      (fun _ => some reached) (fun _ => some path) = none)
    (computed : SignatureKaposiKovacsDisplayedGeneralMotive.readJ domain lifted body methodValue reached path = some value) :
    readMember (depth+1) reader (.memberJ type point motive method endpoint proof) = some value := by
  let bodyAt : BodyReader host := fun opened written => readCode depth opened written
  exact congrArg (fun outcome => outcome.bind Readback.asMember)
    (evaluate_member_j_hook reader.roots reader.codes reader.members (memberBetas reader bodyAt)
      (memberCalls reader bodyAt) (codeRules := scopedRules reader bodyAt)
      typeRead pointRead methodRead endpointRead proofRead builtinDeclines
      (memberCalls_replays reader bodyAt liftedAt bodyRead computed))

private theorem evaluateRecovered_infinitaryApply_ofComputed (depth : Nat) {function : RawTerm} {token : Nat}
    {selected : Reading host over function} {value : Reading host over (.infinitaryApply function token)}
    (functionRead : (evaluateRecovered (depth+1) reader function).bind Readback.asMember = some selected)
    (missing : reader.readInfinitaryApplication selected token = none)
    (storedCode : reader.codes (.infinitaryApply function token) = none)
    (storedMember : reader.members (.infinitaryApply function token) = none)
    (found : reader.readComputedWithReveal (recoveredAt host depth) selected token = some value) :
    evaluateRecovered (depth+1) reader (.infinitaryApply function token) = some (.member value) := by
  have exactCut : recoveryCut reader depth selected token = some value := by
    simp [recoveryCut, missing, storedCode, storedMember, found]
  change recoveredMember reader (depth+1) function = some selected at functionRead
  rw [evaluateRecovered_apply_succ, functionRead, Option.bind_some, exactCut, Option.bind_some, Option.orElse_some]

/-- A successful computed cut supplies the actual recovered member
after the ordinary and stored readers decline the same application. -/
theorem evaluateRecovered_infinitaryApply_computed (depth : Nat) {function : RawTerm} {token : Nat}
    {selected : Reading host over function} {value : Reading host over (.infinitaryApply function token)}
    (functionRead : (evaluateRecovered (depth+1) reader function).bind Readback.asMember = some selected)
    (missing : reader.readInfinitaryApplication selected token = none)
    (storedCode : reader.codes (.infinitaryApply function token) = none)
    (storedMember : reader.members (.infinitaryApply function token) = none)
    (found : reader.readComputedApplication
      (fun opened written => evaluateRecovered depth opened written) selected token = some value) :
    evaluateRecovered (depth+1) reader (.infinitaryApply function token) = some (.member value) :=
  evaluateRecovered_infinitaryApply_ofComputed reader depth functionRead missing storedCode storedMember (by
    change reader.readComputedApplication (recoveredAt host depth) selected token = some value at found
    simp only [Reader.readComputedWithReveal, found, Option.orElse_some])

/-- Within a recovered codomain, the same evaluator preserves an accepted
cut through another revealed codomain after the earlier readers decline. -/
theorem evaluateRecovered_infinitaryApply_revealed (depth : Nat) {function : RawTerm} {token : Nat}
    {selected : Reading host over function} {value : Reading host over (.infinitaryApply function token)}
    (functionRead : (evaluateRecovered (depth+1) reader function).bind Readback.asMember = some selected)
    (missing : reader.readInfinitaryApplication selected token = none)
    (storedCode : reader.codes (.infinitaryApply function token) = none)
    (storedMember : reader.members (.infinitaryApply function token) = none)
    (computedMissing : reader.readComputedApplication
      (fun opened written => evaluateRecovered depth opened written) selected token = none)
    (found : reader.readRevealedApplication
      (fun opened written => evaluateRecovered depth opened written) selected token = some value) :
    evaluateRecovered (depth+1) reader (.infinitaryApply function token) = some (.member value) :=
  evaluateRecovered_infinitaryApply_ofComputed reader depth functionRead missing storedCode storedMember (by
    change reader.readComputedApplication (recoveredAt host depth) selected token = none at computedMissing
    change reader.readRevealedApplication (recoveredAt host depth) selected token = some value at found
    simp only [Reader.readComputedWithReveal, computedMissing, Option.orElse_none, found])

/-- Compare the computed reread only after the actual function is
selected and the earlier application and stored readings decline. -/
abbrev ComputedCutAgreement (low high : Nat) (function : RawTerm) (token : Nat) : Prop :=
  ∀ (selected : Reading host over function),
    recoveredMember reader (low+1) function = some selected →
    reader.readInfinitaryApplication selected token = none →
    reader.codes (.infinitaryApply function token) = none →
    reader.members (.infinitaryApply function token) = none →
    reader.readComputedWithReveal (recoveredAt host low) selected token =
      reader.readComputedWithReveal (recoveredAt host high) selected token

private theorem recoveryCut_congr {low high : Nat} {function : RawTerm} {token : Nat}
    {selected : Reading host over function} (functionRead : recoveredMember reader (low+1) function = some selected)
    (computed : ComputedCutAgreement reader low high function token) :
    recoveryCut reader low selected token = recoveryCut reader high selected token := by
  unfold recoveryCut
  cases ordinary : reader.readInfinitaryApplication selected token with
  | some _ => rfl
  | none =>
    simp only [Option.orElse_none]
    cases codes : reader.codes (.infinitaryApply function token) with
    | some _ => rfl
    | none =>
      cases members : reader.members (.infinitaryApply function token) with
      | some _ => rfl
      | none => exact computed selected functionRead ordinary codes members

theorem evaluateRecovered_apply_congr {low high : Nat} (function : RawTerm) (token : Nat)
    (functionSame : recoveredMember reader (low+1) function = recoveredMember reader (high+1) function)
    (computed : ComputedCutAgreement reader low high function token) :
    evaluateRecovered (low+1) reader (.infinitaryApply function token) =
      evaluateRecovered (high+1) reader (.infinitaryApply function token) := by
  rw [evaluateRecovered_apply_succ, evaluateRecovered_apply_succ, ← functionSame]
  cases found : recoveredMember reader (low+1) function with
  | none => rfl
  | some selected =>
    simp only [Option.bind_some]
    rw [recoveryCut_congr reader found computed]

/-- Apply the written tokens from left to right. -/
def applicationChain : RawTerm → List Nat → RawTerm
  | source, [] => source
  | source, token :: rest => applicationChain (.infinitaryApply source token) rest

theorem applicationChain_append (source : RawTerm) (first rest : List Nat) :
    applicationChain source (first ++ rest) = applicationChain (applicationChain source first) rest := by
  induction first generalizing source with
  | nil => rfl
  | cons token seen ih => exact ih (.infinitaryApply source token)

theorem applicationChain_size (source : RawTerm) (arguments : List Nat) :
    sizeOf source + arguments.length ≤ sizeOf (applicationChain source arguments) := by
  induction arguments generalizing source with
  | nil => simp [applicationChain]
  | cons token rest ih =>
    have bound := ih (.infinitaryApply source token)
    simp only [RawTerm.infinitaryApply.sizeOf_spec] at bound
    simp only [applicationChain, List.length_cons]
    omega

/-- The preceding recovered depth covers every function prefix of
the written cut when the enclosing call has a source-size budget. -/
theorem applicationChain_cut_budget (source : RawTerm) (before : List Nat) (token : Nat) (rest : List Nat)
    {depth : Nat} (enough : sizeOf (applicationChain source (before ++ token :: rest)) ≤ depth+1) :
    sizeOf (applicationChain source before) ≤ depth := by
  rw [applicationChain_append] at enough
  have lower := applicationChain_size (applicationChain source before) (token :: rest)
  simp only [List.length_cons] at lower
  omega

open SignatureKaposiKovacsDisplayedProductMotiveRecheck (Site)

def applicationChain_motive_site {source body : RawTerm} {product : Nat} (site : Site source product body)
    (arguments : List Nat) : Site (applicationChain source arguments) product body := by
  induction arguments generalizing source with
  | nil => exact site
  | cons token rest ih => exact ih (site.application token)

/-- At a cut above a written J product, the recovered budget covers
the recorded motive and its codomain, including the two openings. -/
theorem applicationChain_product_budget {source body : RawTerm} {product : Nat}
    (site : Site source product body) (before : List Nat) (token : Nat) (rest : List Nat) {depth : Nat}
    (enough : sizeOf (applicationChain source (before ++ token :: rest)) ≤ depth+1) :
    sizeOf (RawTerm.infinitaryProduct product body) < depth ∧ sizeOf body + 2 ≤ depth := by
  have prefixBound := applicationChain_cut_budget source before token rest enough
  have motiveBound := (applicationChain_motive_site site before).motive_size
  constructor
  · omega
  · simp only [RawTerm.infinitaryProduct.sizeOf_spec] at motiveBound
    omega

/-- Reading a local variable is independent of the opening budget. -/
theorem evaluateRecovered_variable_congr (low high slot : Nat) :
    evaluateRecovered low reader (.variable slot) = evaluateRecovered high reader (.variable slot) := by
  cases low <;> cases high <;> rfl

/-- Agreement at the selected root and each active computed cut
preserves every result of the repeated actual evaluator. -/
theorem evaluateRecovered_chain_congr {low high : Nat} (source : RawTerm) (arguments : List Nat)
    (rootSame : evaluateRecovered (low+1) reader source = evaluateRecovered (high+1) reader source)
    (onCut : ∀ first token rest, arguments = first ++ token :: rest →
      ComputedCutAgreement reader low high (applicationChain source first) token) :
    evaluateRecovered (low+1) reader (applicationChain source arguments) =
      evaluateRecovered (high+1) reader (applicationChain source arguments) := by
  induction arguments generalizing source with
  | nil => exact rootSame
  | cons token rest ih =>
    apply ih (.infinitaryApply source token)
    · exact evaluateRecovered_apply_congr reader source token
        (congrArg (fun result => result.bind Readback.asMember) rootSame) (onCut [] token rest rfl)
    · intro first next tail eq
      exact onCut (token :: first) next tail (congrArg (List.cons token) eq)

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation
