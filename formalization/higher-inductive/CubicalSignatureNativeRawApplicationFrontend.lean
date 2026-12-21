import CubicalSignatureNativeRawExternalCodeApplication
import CubicalSignatureNativeRawMemberIdentity

namespace NatCubical.Glue.Sections.SignatureNativeRawApplicationFrontend

open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixPositiveCodeProducers (opened)
open SignatureNativeRawCodeFrontend (Read CodeSlots elaborateWithMotions positiveApplication positiveApplication_replays)
open SignatureNativeRawExternalCodeApplication (Selection readSelection)
open SignatureNativePrefixPositiveCodeProducers (Producer)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsExternalParameterReplay (ExternalCode)
open SignatureIdentityCompiler (Context)
open SignatureNativeRawMemberIdentity (SectionRead readFrom)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- A positive argument must have its represented native reading at the
    written domain. The generic body is only source syntax. -/
structure PositiveBody (host : Host.{u}) (site : Site P.paths scope) (argument : RawTerm) where
  writtenDomain : RawTerm
  domain : CodeRead host site writtenDomain
  operand : Member host site argument
  atIndex : ∀ X, operand.index.map X = domain.index.map X
  body : RawTerm

/-- The written programs retained for actual universe-valued producers.
    Domain tests, code comparisons and cuts are performed by the reader. -/
structure Bodies (host : Host.{u}) (P : Prefix B) where
  external : ∀ {scope : Scope.{u}} (_site : Site P.paths scope) {function : RawTerm} {token : Nat},
    Selection host scope function token → Option RawTerm
  positive : ∀ {scope : Scope.{u}} (site : Site P.paths scope) (_function argument : RawTerm),
    Option (PositiveBody host site argument)
  member : ∀ {scope : Scope.{u}} {site : Site P.paths scope} {domain : RawTerm} (code : Read host site domain)
    (source : RawTerm), Option (SectionRead code.tree.evaluate (code.tree.motions code.leaves) source) :=
    fun {_ _ _} _ _ => none

def Bodies.empty (host : Host.{u}) (P : Prefix B) : Bodies host P where
  external {_} _ {_ _} _ := none
  positive _ _ _ := none

/-- Recursively interpret written product bodies and checked positive
    and external applications. The bound limits reopening a retained
    body; the initial reader still handles the full variable/product
    fragment after the reopening bound is used up. -/
def readCode (bodies : Bodies host P) : Nat → {scope : Scope.{u}} → {site : Site P.paths scope} →
    (slots : CodeSlots host site) → (written : RawTerm) → Option (Read host site written)
  | 0, _, _, slots, written => elaborateWithMotions slots written
  | depth + 1, scope, site, slots, .infinitaryProduct token body =>
    (host.external.type scope.base token).attach.bind fun domain =>
      (readCode bodies depth (slots.external domain.val) body).map (Read.product domain.property)
  | depth + 1, scope, site, slots, .externalApply function token => by
    classical
    exact (readSelection host scope function token).bind fun selected =>
      (bodies.external site selected).bind fun body =>
        (readCode bodies depth (slots.external selected.external) body).bind fun code =>
          if named : code.tree.evaluate.code.name = selected.genericCode.name then some (selected.interpret code named)
          else none
  | depth + 1, _, site, slots, .positiveApply function argument =>
    (bodies.positive site function argument).bind fun retained =>
      (readCode bodies depth (slots.positive retained.domain.code retained.domain.index retained.domain.agrees) retained.body).bind
        fun body => positiveApplication retained.domain retained.operand retained.atIndex body function
  | depth + 1, _, _, slots, .memberIdentity domain first last =>
    (readCode bodies depth slots domain).bind fun code =>
      match bodies.member code first, bodies.member code last with
      | some left, some right => readFrom code.tree.evaluate (code.tree.motions code.leaves) left right
      | _, _ => none
  | _ + 1, _, _, slots, written => elaborateWithMotions slots written
termination_by structural depth _ _ _ _ => depth

theorem checked {bodies : Bodies host P} {depth : Nat} {slots : CodeSlots host site}
    {written : RawTerm} {read : Read host site written} (_selected : readCode bodies depth slots written = some read) :
    RawTerm.code host scope written = some read.tree.evaluate.code :=
  read.tree.checked

/-- Any reopening bound agrees with the original raw frontend on
    the complete lexical/external-product fragment. -/
theorem readCode_basic (bodies : Bodies host P) {written : RawTerm} (basic : ExternalCode written) :
    ∀ depth {scope : Scope.{u}} {site : Site P.paths scope} (slots : CodeSlots host site),
      readCode bodies depth slots written = elaborateWithMotions slots written := by
  induction basic with
  | var slot =>
    intro depth scope site slots
    cases depth <;> rfl
  | @product body token basic original =>
    intro depth scope site slots
    cases depth with
    | zero => rfl
    | succ depth =>
      rw [readCode, elaborateWithMotions]
      apply congrArg ((host.external.type scope.base token).attach.bind)
      funext selected
      exact congrArg (Option.map (Read.product selected.property)) (original depth (slots.external selected.val))

theorem external_replays (bodies : Bodies host P) (depth : Nat) (slots : CodeSlots host site)
    {function : RawTerm} {token : Nat} {selected : Selection host scope function token}
    (cut : readSelection host scope function token = some selected) {body : RawTerm}
    (written : bodies.external site selected = some body) {code : Read host (site.externalBinder selected.external) body}
    (found : readCode bodies depth (slots.external selected.external) body = some code)
    (named : code.tree.evaluate.code.name = selected.genericCode.name) :
    readCode bodies (depth + 1) slots (.externalApply function token) = some (selected.interpret code named) := by
  rw [readCode]
  simp only [cut, written, found, Option.bind_some, dite_eq_left named]

theorem positive_replays (bodies : Bodies host P) (depth : Nat) (slots : CodeSlots host site)
    {function argument : RawTerm} {retained : PositiveBody host site argument}
    (written : bodies.positive site function argument = some retained)
    {code : Read host (opened retained.domain) retained.body}
    (found : readCode bodies depth (slots.positive retained.domain.code retained.domain.index retained.domain.agrees) retained.body = some code)
    (producer : Producer host scope function) (aligns : producer.change.thenMap producer.domain.name = retained.domain.code.name)
    {member : MemberAt retained.domain.code.name} (picked : host.atMember retained.domain.code retained.operand.lexical = some member)
    (named : code.tree.evaluate.code.name = (producer.genericCode retained.domain.code aligns).name) :
    ∃ output, readCode bodies (depth + 1) slots (.positiveApply function argument) = some output ∧
      RawTerm.code host scope (.positiveApply function argument) = some output.tree.evaluate.code := by
  rw [readCode]
  simp only [written, found, Option.bind_some]
  exact positiveApplication_replays retained.domain retained.operand retained.atIndex code producer aligns picked named

theorem identity_replays (bodies : Bodies host P) (depth : Nat) (slots : CodeSlots host site)
    {domain first last : RawTerm} {code : Read host site domain} (found : readCode bodies depth slots domain = some code)
    {left : SectionRead code.tree.evaluate (code.tree.motions code.leaves) first}
    {right : SectionRead code.tree.evaluate (code.tree.motions code.leaves) last}
    (checksLeft : bodies.member code first = some left) (checksRight : bodies.member code last = some right) :
    readCode bodies (depth + 1) slots (.memberIdentity domain first last) =
      readFrom code.tree.evaluate (code.tree.motions code.leaves) left right := by
  rw [readCode]
  simp only [found, Option.bind_some, checksLeft, checksRight]

end
end NatCubical.Glue.Sections.SignatureNativeRawApplicationFrontend
