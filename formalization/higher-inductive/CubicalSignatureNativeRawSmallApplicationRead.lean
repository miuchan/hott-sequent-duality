import CubicalSignatureKaposiKovacsDeclarativeInfinitaryCuts
import CubicalSignatureNativePrefixCheckedEndpointBoundaries

namespace NatCubical.Glue.Sections.SignatureNativeRawSmallApplicationRead

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureExternalProducts (Argument)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDeclarativeInfinitaryCuts (Cut infinitaryApply_exact)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead CutChart)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {function : RawTerm} {token : Nat}

/-- The actual ordered small external application retains its external
    token and exact native current, bound or recovered cut. -/
structure Selected (host : Host.{u}) (scope : Scope.{u}) (function : RawTerm) (token : Nat) where
  functionValue : Value scope.total
  functionAt : RawTerm.elaborate host scope function = some functionValue
  external : Fibrant.{u+1,u} scope.base
  argument : Argument external
  argumentAt : host.external.term scope.base token = some ⟨external, argument⟩
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  cut : Cut host scope (RawTerm.readComputedProduct host scope function) functionValue token (.core (.member code member))

namespace Selected

abbrev value (selected : Selected host scope function token) : Value scope.total :=
  .core (.member selected.code selected.member)

theorem checked (selected : Selected host scope function token) :
    RawTerm.elaborate host scope (.infinitaryApply function token) = some selected.value :=
  (infinitaryApply_exact host scope function token selected.value).mpr ⟨_, selected.functionAt, selected.cut⟩

end Selected

private def orderedCut (host : Host.{u}) (scope : Scope.{u}) (function : RawTerm) (value : Value scope.total) (token : Nat) :
    Option (Value scope.total) :=
  (host.smallApplyWithOrigin scope value token).orElse
    (fun _ => host.smallApplyComputed scope value token (fun _ => RawTerm.readComputedProduct host scope function))

/-- The executable choice is the original native ordering, with the
    exact evidence recovered from its successful ordinary read. -/
def read (host : Host.{u}) (scope : Scope.{u}) (function : RawTerm) (token : Nat) :
    Option (Selected host scope function token) :=
  (RawTerm.elaborate host scope function).attach.bind fun fn =>
    (host.external.term scope.base token).attach.bind fun external =>
      (orderedCut host scope function fn.val token).attach.bind fun result =>
        match result with
        | ⟨.core (.member code member), selected⟩ =>
          some ⟨fn.val, fn.property, external.val.1, external.val.2, external.property, code, member, Cut.exact.mpr selected⟩
        | _ => none

private theorem cut_payload {value result : Value scope.total}
    (cut : Cut host scope (RawTerm.readComputedProduct host scope function) value token result) :
    ∃ (domain : Fibrant.{u+1,u} scope.base) (argument : Argument domain) (code : Map scope.total russellUniverse.{u})
      (member : MemberAt code), host.external.term scope.base token = some ⟨domain, argument⟩ ∧ result = .core (.member code member) := by
  cases cut with
  | current checked => cases checked with | checked tokenAt _ _ _ => exact ⟨_, _, _, _, tokenAt, rfl⟩
  | bound _ checked => cases checked with | checked tokenAt _ _ => exact ⟨_, _, _, _, tokenAt, rfl⟩
  | computed _ _ _ checked => cases checked with | checked _ tokenAt _ _ => exact ⟨_, _, _, _, tokenAt, rfl⟩

/-- Every ordinary native success returns the exact member and original
    cut from this reader, including when either fallback was used. -/
theorem read_complete {result : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.infinitaryApply function token) = some result) :
    ∃ selected, read host scope function token = some selected ∧ selected.value = result := by
  obtain ⟨functionValue, functionAt, cut⟩ := (infinitaryApply_exact host scope function token result).mp accepted
  obtain ⟨domain, argument, code, member, argumentAt, rfl⟩ := cut_payload cut
  have orderedAt : orderedCut host scope function functionValue token = some (.core (.member code member)) :=
    Cut.exact.mp cut
  unfold read
  rw [Option.attach_eq_some _ ⟨functionValue, functionAt⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨⟨domain, argument⟩, argumentAt⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨_, orderedAt⟩]
  exact ⟨_, rfl, rfl⟩

/-- A small external application is a member expression. Its
    universe code is the code *of* the result, never a code read. -/
theorem code_declines : RawTerm.code host scope (.infinitaryApply function token) = none := by
  cases raw : RawTerm.elaborate host scope (.infinitaryApply function token) with
  | none =>
    change ((RawTerm.elaborate host scope (.infinitaryApply function token)).bind Host.asCode) = _
    rw [raw]
    rfl
  | some value =>
    obtain ⟨selected, _, rfl⟩ := read_complete raw
    change ((RawTerm.elaborate host scope (.infinitaryApply function token)).bind Host.asCode) = _
    rw [raw]
    rfl

section Interpretation

variable {B : Context.{u}} {P : Prefix B} {site : Site P.paths scope}
    {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
    (selected : Selected host scope function token) {bodySource : RawTerm}
    (body : ValueRead motion host (site.externalBinder selected.external) bodySource)

abbrev substitution : Substitution site (site.externalBinder selected.external) :=
  Substitution.external site selected.argument

/-- A represented body can be specialized at the actual selected small
    argument. The sole semantic compatibility is equality of whole
    lexical observations with the checked ordered cut. -/
def interpret (observed : observeMember selected.member = (substitution (site := site) selected).lexical.thenMap
      (observeMember body.member)) : ValueRead motion host site (.infinitaryApply function token) :=
  (⟨selected.code, selected.member, rfl, observed⟩ : CutChart (substitution (site := site) selected) body selected.value).read
    (substitution (site := site) selected) body selected.checked

/-- Test the whole decoded observation of a represented opened body at
    the chosen token, and compile the actual checked cut on success. -/
def checkBody : Option (ValueRead motion host site (.infinitaryApply function token)) := by
  classical
  exact if observed : observeMember selected.member = (substitution (site := site) selected).lexical.thenMap
      (observeMember body.member) then some (interpret selected body observed) else none

theorem checkBody_replays (observed : observeMember selected.member = (substitution (site := site) selected).lexical.thenMap
    (observeMember body.member)) : checkBody selected body = some (interpret selected body observed) := by
  unfold checkBody
  rw [dite_eq_left observed]

theorem checkBody_exact {result : ValueRead motion host site (.infinitaryApply function token)}
    (accepted : checkBody selected body = some result) : result.lexical = selected.value ∧ result.member ≍ selected.member := by
  classical
  by_cases observed : observeMember selected.member = (substitution (site := site) selected).lexical.thenMap
      (observeMember body.member)
  · rw [checkBody_replays selected body observed] at accepted
    cases Option.some.inj accepted
    exact ⟨rfl, HEq.rfl⟩
  · unfold checkBody at accepted
    rw [dite_eq_right observed] at accepted
    cases accepted

end Interpretation

section Frontend

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D}
  (motion : Motions entry) (host : Host.{u})

/-- Term leaves are already represented at their actual lexical site.
    The small-product callback supplies only the retained body syntax. -/
structure MemberBodies where
  leaf : ∀ {scope : Scope.{u}} (site : Site P.paths scope) (written : RawTerm), Option (ValueRead motion host site written)
  body : ∀ {scope : Scope.{u}} (_site : Site P.paths scope) {function : RawTerm} {token : Nat},
    Selected host scope function token → Option RawTerm

/-- Follow a retained opened small body at its actual written token.
    Ordinary argument selection and the complete observation equality
    are checked at every recursive application. -/
def readValue (bodies : MemberBodies motion host) : Nat → {scope : Scope.{u}} → (site : Site P.paths scope) →
    (written : RawTerm) → Option (ValueRead motion host site written)
  | 0, _, site, written => bodies.leaf site written
  | depth + 1, scope, site, .infinitaryApply function token =>
    (read host scope function token).bind fun selected =>
      (bodies.body site selected).bind fun body =>
        (readValue bodies depth (site.externalBinder selected.external) body).bind (checkBody selected)
  | _ + 1, _, site, written => bodies.leaf site written
termination_by structural depth _ _ _ => depth

theorem readValue_replays (bodies : MemberBodies motion host) (depth : Nat) {scope : Scope.{u}} (site : Site P.paths scope)
    {function : RawTerm} {token : Nat} {selected : Selected host scope function token}
    (chosen : read host scope function token = some selected) {body : RawTerm} (written : bodies.body site selected = some body)
    {bodyRead : ValueRead motion host (site.externalBinder selected.external) body}
    (found : readValue motion host bodies depth (site.externalBinder selected.external) body = some bodyRead)
    (observed : observeMember selected.member = (substitution (site := site) selected).lexical.thenMap (observeMember bodyRead.member)) :
    readValue motion host bodies (depth + 1) site (.infinitaryApply function token) =
      some (interpret selected bodyRead observed) := by
  rw [readValue]
  simp only [chosen, written, found, Option.bind_some, checkBody_replays selected bodyRead observed]

end Frontend

end
end NatCubical.Glue.Sections.SignatureNativeRawSmallApplicationRead
