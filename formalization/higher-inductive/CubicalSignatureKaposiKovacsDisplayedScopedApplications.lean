import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation
import CubicalSignatureKaposiKovacsDeclarativeApplications

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Roots Members Stage)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Codes MemberBetas MemberJs CodeRules Readback evaluateWith)

universe u

section Application

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}

private theorem stage_of_preferred_read {source : RawTerm} {stage : Stage host over source}
    {advanced : Option (Readback host over source)} {codes : Codes host over} {members : Members host over}
    (found : (advanced.orElse fun _ =>
      ((codes source).map Readback.code).orElse fun _ => (members source).map Readback.member) = some (.stage stage)) :
    advanced = some (.stage stage) := by
  cases advanced with
  | none =>
    cases code : codes source <;> cases member : members source <;> simp [code, member] at found
  | some _ => exact found

private theorem stage_input {source : RawTerm} {stage : Stage host over source}
    {read : Option (Readback host over source)} (found : read.bind Readback.asStage = some stage) :
    read = some (.stage stage) := by
  cases read with
  | none => simp at found
  | some value =>
    cases value <;> simp [Readback.asStage] at found
    rw [found]

private theorem evaluateWith_positiveApply (roots : Roots host over) (codes : Codes host over)
    (members : Members host over) (betas : MemberBetas host over) (calls : MemberJs host over)
    (rules : CodeRules host over) {function argument : RawTerm}
    {fn : Stage host over function} {point : Reading host over argument}
    {result : Stage host over (.positiveApply function argument)}
    (functionRead : evaluateWith roots codes members betas function calls rules = some (.stage fn))
    (argumentRead : (evaluateWith roots codes members betas argument calls rules).bind Readback.asMember = some point)
    (stepped : fn.positive point = some result) :
    evaluateWith roots codes members betas (.positiveApply function argument) calls rules = some (.stage result) := by
  rw [evaluateWith]
  simp only [functionRead, Option.bind_some, Readback.asStage, Option.bind_eq_bind]
  rw [argumentRead, Option.bind_some, stepped]
  rfl

private theorem evaluateWith_externalApply (roots : Roots host over) (codes : Codes host over)
    (members : Members host over) (betas : MemberBetas host over) (calls : MemberJs host over)
    (rules : CodeRules host over) {function : RawTerm} {token : Nat}
    {fn : Stage host over function} {result : Stage host over (.externalApply function token)}
    (functionRead : evaluateWith roots codes members betas function calls rules = some (.stage fn))
    (stepped : fn.external token = some result) :
    evaluateWith roots codes members betas (.externalApply function token) calls rules = some (.stage result) := by
  rw [evaluateWith]
  simp only [functionRead, Option.bind_some, Readback.asStage, Option.bind_eq_bind]
  rw [stepped]
  rfl

private theorem evaluateWith_positiveApply_inv (roots : Roots host over) (codes : Codes host over)
    (members : Members host over) (betas : MemberBetas host over) (calls : MemberJs host over)
    (rules : CodeRules host over) {function argument : RawTerm} {result : Stage host over (.positiveApply function argument)}
    (found : evaluateWith roots codes members betas (.positiveApply function argument) calls rules = some (.stage result)) :
    ∃ (fn : Stage host over function) (point : Reading host over argument),
      evaluateWith roots codes members betas function calls rules = some (.stage fn) ∧
      (evaluateWith roots codes members betas argument calls rules).bind Readback.asMember = some point ∧
      fn.positive point = some result := by
  rw [evaluateWith] at found
  have advanced := stage_of_preferred_read found
  obtain ⟨fn, functionRead, continued⟩ := Option.bind_eq_some_iff.mp advanced
  obtain ⟨point, argumentRead, chosen⟩ := Option.bind_eq_some_iff.mp continued
  obtain ⟨next, stepped, finish⟩ := Option.bind_eq_some_iff.mp chosen
  cases finish
  exact ⟨fn, point, stage_input functionRead, argumentRead, stepped⟩

private theorem evaluateWith_externalApply_inv (roots : Roots host over) (codes : Codes host over)
    (members : Members host over) (betas : MemberBetas host over) (calls : MemberJs host over)
    (rules : CodeRules host over) {function : RawTerm} {token : Nat} {result : Stage host over (.externalApply function token)}
    (found : evaluateWith roots codes members betas (.externalApply function token) calls rules = some (.stage result)) :
    ∃ fn : Stage host over function,
      evaluateWith roots codes members betas function calls rules = some (.stage fn) ∧ fn.external token = some result := by
  rw [evaluateWith] at found
  have advanced := stage_of_preferred_read found
  obtain ⟨fn, functionRead, chosen⟩ := Option.bind_eq_some_iff.mp advanced
  obtain ⟨next, stepped, finish⟩ := Option.bind_eq_some_iff.mp chosen
  cases finish
  exact ⟨fn, stage_input functionRead, stepped⟩

variable (reader : Reader host over) (depth : Nat)

theorem evaluate_variable_stage (slot : Nat) {value : Stage host over (.variable slot)}
    (code : reader.codes (.variable slot) = none) (member : reader.members (.variable slot) = none)
    (found : reader.roots slot = some value) : evaluate depth reader (.variable slot) = some (.stage value) := by
  cases depth <;> change
    (((reader.codes (.variable slot)).map Readback.code).orElse
      (fun _ => (reader.members (.variable slot)).map Readback.member)).orElse
        (fun _ => (reader.roots slot).map Readback.stage) = _ <;>
    rw [code, member, found] <;> rfl

theorem evaluateRecovered_variable_stage (slot : Nat) {value : Stage host over (.variable slot)}
    (code : reader.codes (.variable slot) = none) (member : reader.members (.variable slot) = none)
    (found : reader.roots slot = some value) : evaluateRecovered depth reader (.variable slot) = some (.stage value) := by
  have ordinary : evaluate depth reader (.variable slot) = some (.stage value) :=
    evaluate_variable_stage reader depth slot code member found
  cases depth <;> exact ordinary

/-- The positive rule uses the actual ordinary argument read in the same
    scope and returns the entire advanced stage. -/
theorem evaluate_positiveApply {function argument : RawTerm}
    {fn : Stage host over function} {point : Reading host over argument}
    {result : Stage host over (.positiveApply function argument)}
    (functionRead : evaluate depth reader function = some (.stage fn))
    (argumentRead : readMember depth reader argument = some point)
    (stepped : fn.positive point = some result) :
    evaluate depth reader (.positiveApply function argument) = some (.stage result) := by
  cases depth <;> exact evaluateWith_positiveApply _ _ _ _ _ _ functionRead argumentRead stepped

/-- The same positive cut replays when reading the original codomain in
    a recovered application spine. -/
theorem evaluateRecovered_positiveApply {function argument : RawTerm}
    {fn : Stage host over function} {point : Reading host over argument}
    {result : Stage host over (.positiveApply function argument)}
    (functionRead : evaluateRecovered depth reader function = some (.stage fn))
    (argumentRead : (evaluateRecovered depth reader argument).bind Readback.asMember = some point)
    (stepped : fn.positive point = some result) :
    evaluateRecovered depth reader (.positiveApply function argument) = some (.stage result) := by
  cases depth <;> exact evaluateWith_positiveApply _ _ _ _ _ _ functionRead argumentRead stepped

theorem evaluate_externalApply {function : RawTerm} {token : Nat}
    {fn : Stage host over function} {result : Stage host over (.externalApply function token)}
    (functionRead : evaluate depth reader function = some (.stage fn))
    (stepped : fn.external token = some result) :
    evaluate depth reader (.externalApply function token) = some (.stage result) := by
  cases depth <;> exact evaluateWith_externalApply _ _ _ _ _ _ functionRead stepped

theorem evaluateRecovered_externalApply {function : RawTerm} {token : Nat}
    {fn : Stage host over function} {result : Stage host over (.externalApply function token)}
    (functionRead : evaluateRecovered depth reader function = some (.stage fn))
    (stepped : fn.external token = some result) :
    evaluateRecovered depth reader (.externalApply function token) = some (.stage result) := by
  cases depth <;> exact evaluateWith_externalApply _ _ _ _ _ _ functionRead stepped

/-- A stage returned by a positive application records the actual function
    stage, the recursive member argument, and the accepted displayed cut. -/
theorem evaluate_positiveApply_stage_iff {function argument : RawTerm}
    {result : Stage host over (.positiveApply function argument)} :
    evaluate depth reader (.positiveApply function argument) = some (.stage result) ↔
      ∃ (fn : Stage host over function) (point : Reading host over argument),
        evaluate depth reader function = some (.stage fn) ∧ readMember depth reader argument = some point ∧
        fn.positive point = some result := by
  constructor
  · intro found
    cases depth <;> exact evaluateWith_positiveApply_inv _ _ _ _ _ _ found
  · rintro ⟨fn, point, functionRead, argumentRead, stepped⟩
    exact evaluate_positiveApply reader depth functionRead argumentRead stepped

theorem evaluate_externalApply_stage_iff {function : RawTerm} {token : Nat}
    {result : Stage host over (.externalApply function token)} :
    evaluate depth reader (.externalApply function token) = some (.stage result) ↔
      ∃ fn : Stage host over function,
        evaluate depth reader function = some (.stage fn) ∧ fn.external token = some result := by
  constructor
  · intro found
    cases depth <;> exact evaluateWith_externalApply_inv _ _ _ _ _ _ found
  · rintro ⟨fn, functionRead, stepped⟩
    exact evaluate_externalApply reader depth functionRead stepped

theorem readCode_positiveApply {function argument : RawTerm}
    {fn : Stage host over function} {point : Reading host over argument}
    {result : Stage host over (.positiveApply function argument)}
    {code : CheckedCode host over (.positiveApply function argument)}
    (functionRead : evaluate depth reader function = some (.stage fn))
    (argumentRead : readMember depth reader argument = some point)
    (stepped : fn.positive point = some result) (finish : result.finishCode = some code) :
    readCode depth reader (.positiveApply function argument) = some code := by
  rw [readCode, evaluate_positiveApply reader depth functionRead argumentRead stepped]
  exact finish

theorem readRecoveredCode_positiveApply {function argument : RawTerm}
    {fn : Stage host over function} {point : Reading host over argument}
    {result : Stage host over (.positiveApply function argument)}
    {code : CheckedCode host over (.positiveApply function argument)}
    (functionRead : evaluateRecovered depth reader function = some (.stage fn))
    (argumentRead : (evaluateRecovered depth reader argument).bind Readback.asMember = some point)
    (stepped : fn.positive point = some result) (finish : result.finishCode = some code) :
    (evaluateRecovered depth reader (.positiveApply function argument)).bind Readback.asCode = some code := by
  rw [evaluateRecovered_positiveApply reader depth functionRead argumentRead stepped]
  exact finish

end Application

/-- Every complete scoped readback retains a native source reading. For a
    code the checked projection determines a native value, and a stage or
    member carries that value directly. -/
theorem readback_elaborates {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}}
    {over : Map P scope.total} {source : RawTerm} (value : Readback host over source) :
    ∃ native, RawTerm.elaborate host scope source = some native := by
  cases value with
  | stage staged =>
    cases staged with
    | code selected => exact ⟨_, selected.cursor.sourceRead⟩
    | decoded selected => exact ⟨_, selected.cursor.sourceRead⟩
    | member selected => exact ⟨_, selected.checked⟩
  | code selected =>
    obtain ⟨native, accepted, _⟩ := Option.bind_eq_some_iff.mp selected.checked
    exact ⟨native, accepted⟩
  | member selected => exact ⟨_, selected.checked⟩

open SignatureKaposiKovacsDeclarativeApplications (Supported Derives) in
/-- On the independent application fragment, a displayed readback thus
    presents a declaratively derived native value. -/
theorem readback_derives {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}}
    {over : Map P scope.total} {source : RawTerm} (value : Readback host over source)
    (supported : Supported source) : ∃ native, Derives host scope source native := by
  obtain ⟨native, accepted⟩ := readback_elaborates value
  exact ⟨native, supported.invert accepted⟩

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation
