import CubicalSignatureNativeCodeJSpineArguments
import CubicalSignatureKaposiKovacsScopedVariableReplay

namespace NatCubical.Glue.Sections.SignatureNativeLexicalApplicationSpines

open SignatureSurface (Synthesized Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeInstalledUniverseSpines (Operand apply parse parse_exact)
open SignatureNativeCodeJArgumentSpine (elaborate_apply evaluateSuffix)
open SignatureNativeCodeJSpineArguments (CheckedArgument CheckedArguments readOriginal)
open SignatureNativePrefixCodeJSource (codeJ_exact readCodeJ)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}}

def IsBound : Value scope.total → Prop
  | .bound _ _ _ => True
  | .core _ => False

private theorem positive_function {function argument result : Value scope.total}
    (accepted : Value.positiveApply host.identity function argument = some result) : IsBound function := by
  cases function with
  | core _ => cases accepted
  | bound _ _ _ => trivial

private theorem external_function {function result : Value scope.total} {token : Nat}
    (accepted : host.largeApply scope function token = some result) : IsBound function := by
  cases function with
  | core _ =>
    unfold Host.largeApply at accepted
    obtain ⟨⟨_, _⟩, _, tail⟩ := Option.bind_eq_some_iff.mp accepted
    cases tail
  | bound _ _ _ => trivial

private theorem deny_map {source : Option (Synthesized scope.total)} {result : Value scope.total}
    (accepted : source.map Value.core = some result) (bound : IsBound result) : False := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp accepted
  exact bound

private theorem deny_small_origin {function result : Value scope.total} {token : Nat}
    (accepted : host.smallApplyAtOrigin scope function token = some result) (bound : IsBound result) : False := by
  cases function with
  | core entry =>
    rw [host.smallApplyAtOrigin_core] at accepted
    cases accepted
  | bound type value over =>
    rcases type with ⟨_, form, change⟩
    cases form with
    | decoded code =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := (host.smallApplyAtOrigin_iff scope code change value over token result).mp accepted
      exact bound
    | _ =>
      unfold Host.smallApplyAtOrigin at accepted
      obtain ⟨⟨_, _⟩, _, tail⟩ := Option.bind_eq_some_iff.mp accepted
      cases tail

private theorem deny_small_current {function result : Value scope.total} {token : Nat}
    (accepted : host.smallApplyWithOrigin scope function token = some result) (bound : IsBound result) : False := by
  rcases (host.smallApplyWithOrigin_iff scope function token result).mp accepted with direct | fallback
  · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := (host.smallApply_iff scope function token result).mp direct
    exact bound
  · exact deny_small_origin fallback.2 bound

private theorem deny_small_computed {function result : Value scope.total} {token : Nat}
    {recover : Unit → Option (Host.ComputedProductHead scope)}
    (accepted : host.smallApplyComputed scope function token recover = some result) (bound : IsBound result) : False := by
  unfold Host.smallApplyComputed at accepted
  obtain ⟨⟨_, _⟩, _, tail⟩ := Option.bind_eq_some_iff.mp accepted
  cases function with
  | bound _ _ _ => cases tail
  | core value =>
    cases value with
    | code _ | codePath _ _ => cases tail
    | member _ _ =>
      obtain ⟨_, _, selected⟩ := Option.bind_eq_some_iff.mp tail
      split at selected
      · split at selected
        · cases Option.some.inj selected
          exact bound
        · cases selected
      · cases selected

/-- Every bound value comes from a literal variable or a positive/external spine above one. -/
theorem bound_head (source : RawTerm) {result : Value scope.total}
    (accepted : RawTerm.elaborate host scope source = some result) (bound : IsBound result) :
    ∃ address arguments, parse source = some (address, arguments) := by
  induction source generalizing result with
  | «variable» address => exact ⟨address, [], rfl⟩
  | positiveApply function argument recurse _ =>
    obtain ⟨_, _, read, _, applied⟩ := (RawTerm.positive_apply_iff host scope function argument result).mp accepted
    obtain ⟨address, arguments, parsed⟩ := recurse read (positive_function applied)
    exact ⟨address, arguments ++ [.positive argument], by simp only [parse, parsed, Option.map_some]⟩
  | externalApply function token recurse =>
    rw [RawTerm.elaborate] at accepted
    obtain ⟨_, read, applied⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨address, arguments, parsed⟩ := recurse read (external_function applied)
    exact ⟨address, arguments ++ [.external token], by simp only [parse, parsed, Option.map_some]⟩
  | memberIdentity code first last _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := (RawTerm.member_identity_iff host scope code first last result).mp accepted
    exact False.elim bound
  | infinitaryProduct token body _ =>
    obtain ⟨_, _, _, _, rfl⟩ := (RawTerm.infinitary_product_iff host scope token body result).mp accepted
    exact False.elim bound
  | memberRefl | memberJ | memberBeta =>
    rw [RawTerm.elaborate] at accepted
    obtain ⟨_, _, atPoint⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨_, _, atResult⟩ := Option.bind_eq_some_iff.mp atPoint
    exact False.elim (deny_map atResult bound)
  | codeRefl | codeJ | codeBeta =>
    rw [RawTerm.elaborate] at accepted
    obtain ⟨_, _, atResult⟩ := Option.bind_eq_some_iff.mp accepted
    exact False.elim (deny_map atResult bound)
  | infinitaryApply function token _ =>
    rw [RawTerm.elaborate] at accepted
    obtain ⟨fn, _, applied⟩ := Option.bind_eq_some_iff.mp accepted
    cases ordinary : host.smallApplyWithOrigin scope fn token with
    | none =>
      rw [ordinary, Option.orElse_none] at applied
      exact False.elim (deny_small_computed applied bound)
    | some value =>
      rw [ordinary, Option.orElse_some] at applied
      cases Option.some.inj applied
      exact False.elim (deny_small_current ordinary bound)

theorem positive_head {function argument : RawTerm} {result : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.positiveApply function argument) = some result) :
    ∃ address arguments, parse (.positiveApply function argument) = some (address, arguments) := by
  obtain ⟨_, _, read, _, applied⟩ := (RawTerm.positive_apply_iff host scope function argument result).mp accepted
  obtain ⟨address, arguments, parsed⟩ := bound_head function read (positive_function applied)
  exact ⟨address, arguments ++ [.positive argument], by simp only [parse, parsed, Option.map_some]⟩

theorem external_head {function : RawTerm} {token : Nat} {result : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.externalApply function token) = some result) :
    ∃ address arguments, parse (.externalApply function token) = some (address, arguments) := by
  rw [RawTerm.elaborate] at accepted
  obtain ⟨_, read, applied⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨address, arguments, parsed⟩ := bound_head function read (external_function applied)
  exact ⟨address, arguments ++ [.external token], by simp only [parse, parsed, Option.map_some]⟩

/-- Each cut retains the actual intermediate value and the exact
    original checker read in the unchanged lexical scope. -/
inductive Cuts (host : Host.{u}) (scope : Scope.{u}) : Value scope.total → List Operand → Value scope.total → Type (u+2) where
  | nil (value : Value scope.total) : Cuts host scope value [] value
  | positive {function argument next result : Value scope.total} {source : RawTerm} {rest : List Operand}
      (checked : RawTerm.elaborate host scope source = some argument)
      (applied : Value.positiveApply host.identity function argument = some next)
      (later : Cuts host scope next rest result) : Cuts host scope function (.positive source :: rest) result
  | external {function next result : Value scope.total} {token : Nat} {rest : List Operand}
      (applied : host.largeApply scope function token = some next)
      (later : Cuts host scope next rest result) : Cuts host scope function (.external token :: rest) result

namespace Cuts

variable {function result : Value scope.total} {arguments : List Operand}

theorem replays (trace : Cuts host scope function arguments result) :
    evaluateSuffix host scope (some function) arguments = some result := by
  induction trace with
  | nil _ => rfl
  | @positive fn arg next _ source rest read cut _ later =>
    change evaluateSuffix host scope ((RawTerm.elaborate host scope source).bind (Value.positiveApply host.identity fn)) rest = _
    rw [read, Option.bind_some, cut]
    exact later
  | @external fn next _ token rest cut _ later =>
    change evaluateSuffix host scope (host.largeApply scope fn token) rest = _
    rw [cut]
    exact later

theorem head_bound (trace : Cuts host scope function arguments result) (nonempty : arguments ≠ []) : IsBound function := by
  cases trace with
  | nil _ => exact False.elim (nonempty rfl)
  | positive _ applied _ => exact positive_function applied
  | external applied _ => exact external_function applied

private theorem checked_argument {source : RawTerm} {value : Value scope.total}
    (accepted : RawTerm.elaborate host scope source = some value) :
    (CheckedArgument.read (readCodeJ host scope) (.positive source)).isSome := by
  cases source with
  | codeJ _ _ _ _ _ =>
    obtain ⟨found, atKernel, _⟩ := codeJ_exact.mp accepted
    simp only [CheckedArgument.read, atKernel, Option.map_some, Option.isSome_some]
  | _ => rfl

theorem checked_plan (trace : Cuts host scope function arguments result) :
    (CheckedArguments.read (readCodeJ host scope) arguments).isSome := by
  induction trace with
  | nil _ => rfl
  | positive read cut later recurse =>
    obtain ⟨first, atFirst⟩ := Option.isSome_iff_exists.mp (checked_argument read)
    obtain ⟨rest, atRest⟩ := Option.isSome_iff_exists.mp recurse
    simp only [CheckedArguments.read, atFirst, atRest, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]
  | external cut later recurse =>
    obtain ⟨rest, atRest⟩ := Option.isSome_iff_exists.mp recurse
    simp only [CheckedArguments.read, CheckedArgument.read, atRest, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.isSome_some]

end Cuts

private theorem suffix_trace (arguments : List Operand) {before : Option (Value scope.total)} {result : Value scope.total}
    (accepted : evaluateSuffix host scope before arguments = some result) :
    ∃ initial, before = some initial ∧ Nonempty (Cuts host scope initial arguments result) := by
  induction arguments generalizing before with
  | nil => exact ⟨result, accepted, ⟨.nil result⟩⟩
  | cons next rest recurse =>
    cases next with
    | positive source =>
      change evaluateSuffix host scope (before.bind fun function =>
        (RawTerm.elaborate host scope source).bind (Value.positiveApply host.identity function)) rest = some result at accepted
      obtain ⟨_, applied, ⟨later⟩⟩ := recurse accepted
      obtain ⟨function, lookup, arg⟩ := Option.bind_eq_some_iff.mp applied
      obtain ⟨_, read, cut⟩ := Option.bind_eq_some_iff.mp arg
      exact ⟨function, lookup, ⟨.positive read cut later⟩⟩
    | external token =>
      change evaluateSuffix host scope (before.bind fun function => host.largeApply scope function token) rest = some result at accepted
      obtain ⟨_, applied, ⟨later⟩⟩ := recurse accepted
      obtain ⟨function, lookup, cut⟩ := Option.bind_eq_some_iff.mp applied
      exact ⟨function, lookup, ⟨.external cut later⟩⟩

/-- The trace starts at the literal slot in the original scope. -/
structure Trace (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) (result : Value scope.total) where
  address : Nat
  arguments : List Operand
  parsed : parse source = some (address, arguments)
  function : Value scope.total
  lookup : scope.locals[address]? = some function
  cuts : Cuts host scope function arguments result

namespace Trace

variable {source : RawTerm} {result : Value scope.total} (trace : Trace host scope source result)

theorem reconstruct : source = apply (.variable trace.address) trace.arguments := (parse_exact trace.parsed).symm

include trace in
theorem checks : RawTerm.elaborate host scope source = some result := by
  calc
    RawTerm.elaborate host scope source = RawTerm.elaborate host scope (apply (.variable trace.address) trace.arguments) :=
      congrArg (RawTerm.elaborate host scope) trace.reconstruct
    _ = evaluateSuffix host scope scope.locals[trace.address]? trace.arguments :=
      elaborate_apply host scope (.variable trace.address) trace.arguments
    _ = some result := by
      rw [trace.lookup]
      exact trace.cuts.replays

include trace in
/-- Every literal J argument in a successful lexical spine has an
    actual kernel result available to the ordinary checked spine reader. -/
theorem readOriginal_available : (readOriginal host scope source).isSome := by
  unfold readOriginal SignatureNativeCodeJSpineArguments.read
  rw [Option.attach_eq_some _ ⟨(trace.address, trace.arguments), trace.parsed⟩, Option.bind_some, Option.isSome_map]
  exact trace.cuts.checked_plan

end Trace

theorem trace_of_elaboration {source : RawTerm} {result : Value scope.total}
    {address : Nat} {arguments : List Operand} (parsed : parse source = some (address, arguments))
    (accepted : RawTerm.elaborate host scope source = some result) : Nonempty (Trace host scope source result) := by
  have evaluated := (elaborate_apply host scope (.variable address) arguments).symm.trans
    ((congrArg (RawTerm.elaborate host scope) (parse_exact parsed)).trans accepted)
  obtain ⟨function, lookup, ⟨cuts⟩⟩ := suffix_trace arguments evaluated
  exact ⟨⟨address, arguments, parsed, function, lookup, cuts⟩⟩

theorem positive_trace {function argument : RawTerm} {result : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.positiveApply function argument) = some result) :
    Nonempty (Trace host scope (.positiveApply function argument) result) := by
  obtain ⟨_, _, parsed⟩ := positive_head accepted
  exact trace_of_elaboration parsed accepted

theorem external_trace {function : RawTerm} {token : Nat} {result : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.externalApply function token) = some result) :
    Nonempty (Trace host scope (.externalApply function token) result) := by
  obtain ⟨_, _, parsed⟩ := external_head accepted
  exact trace_of_elaboration parsed accepted

theorem positive_code_trace {function argument : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (accepted : RawTerm.code host scope (.positiveApply function argument) = some code) :
    ∃ result, Nonempty (Trace host scope (.positiveApply function argument) result) ∧ result.eraseCore = some (.code code) := by
  obtain ⟨result, checked, erased⟩ := Option.bind_eq_some_iff.mp (code_iff_erase.mp accepted)
  exact ⟨result, positive_trace checked, erased⟩

theorem external_code_trace {function : RawTerm} {token : Nat} {code : Term scope.total russellUniverse.{u}}
    (accepted : RawTerm.code host scope (.externalApply function token) = some code) :
    ∃ result, Nonempty (Trace host scope (.externalApply function token) result) ∧ result.eraseCore = some (.code code) := by
  obtain ⟨result, checked, erased⟩ := Option.bind_eq_some_iff.mp (code_iff_erase.mp accepted)
  exact ⟨result, external_trace checked, erased⟩

end
end NatCubical.Glue.Sections.SignatureNativeLexicalApplicationSpines
