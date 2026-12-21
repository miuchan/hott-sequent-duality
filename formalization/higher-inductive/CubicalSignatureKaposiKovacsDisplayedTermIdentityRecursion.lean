import CubicalSignatureKaposiKovacsDisplayedTermIdentity
import CubicalSignatureKaposiKovacsDisplayedEndpointAdjustment

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTermIdentityRecursion

open SignatureKaposiKovacsSyntax
open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open SignatureKaposiKovacsDisplayedTermIdentity
open SignatureKaposiKovacsDisplayedRules (Endpoints displayedIdentity overLine memberDisplay memberProof)
open BoundSides (CubeSub)

universe u

section CodeCompiler

variable (host : SignatureKaposiKovacsSyntax.Host.{u}) (scope : Scope.{u})

/-- An actual native code subterm and a predicate over the decoded
code, as read in the current lexical context. -/
structure CodeRead (written : RawTerm) where
  code : Term scope.total russellUniverse.{u}
  found : RawTerm.code host scope written = some code
  predicate : Fibrant.{u+1,u+1} (Russell.decodeFibrant code.name).family.total

variable {host scope} {rawCode : RawTerm} (source : CodeRead host scope rawCode)

structure MemberRead (written : RawTerm) where
  member : MemberAt source.code.name
  found : (RawTerm.elaborate host scope written).bind (host.atMember source.code) = some member
  lift : Map scope.total source.predicate.family.total
  projects : lift.thenMap source.predicate.family.projection = member.term.name

namespace MemberRead

variable {source} {written : RawTerm} (point : MemberRead source written)

def start : Start (.members source.code.name point.member.term.name point.member.atParameter) :=
  ⟨source.predicate, point.lift, fun parameter => congrArg (fun name => name.apply parameter) point.projects⟩

end MemberRead

variable {rawFirst rawNext : RawTerm} (first : MemberRead source rawFirst) (next : MemberRead source rawNext)

def meaning : MemberIdentity scope.total := Binding.memberMeaning first.member next.member

def displayedEnds : Endpoints (meaning source first next).line source.predicate where
  lift
    | false => first.lift
    | true => next.lift
  projects side parameter := by
    cases side
    · exact congrArg (fun name => name.apply parameter) first.projects
    · exact congrArg (fun name => name.apply parameter) next.projects

/-- Construct the displayed identity code from the actual chosen
code-formation operand and both independently checked lifted terms. -/
noncomputable def memberIdentity : CodeRead host scope (.memberIdentity rawCode rawFirst rawNext) := by
  let actual := meaning source first next
  let code := Term.named actual.code
  have found : RawTerm.elaborate host scope (.memberIdentity rawCode rawFirst rawNext) = some (.core (.code code)) :=
    (RawTerm.member_identity_iff host scope _ _ _ _).mpr
      ⟨source.code, source.found, first.member, next.member, first.found, next.found, rfl⟩
  refine ⟨code, ?_, ?_⟩
  · exact Option.bind_eq_some_iff.mpr ⟨.core (.code code), found, rfl⟩
  · exact cast (congrArg (fun family : Fibrant.{u+1,u} scope.total => Fibrant.{u+1,u+1} family.family.total)
      actual.code_decodes.symm) (memberDisplay actual source.predicate (displayedEnds source first next))

/-- Already available displayed values are provided by their native
readings in the actual scope; compound member identities are handled
by the constructor of this module. -/
structure Leaves (host : SignatureKaposiKovacsSyntax.Host.{u}) (scope : Scope.{u}) where
  code : ∀ written, Option (CodeRead host scope written)
  member : ∀ {rawCode}, (code : CodeRead host scope rawCode) →
    (written : RawTerm) → Option (MemberRead code written)

variable (leaves : Leaves host scope)

/-- Source recursion for member identity formation. The annotated
domain is itself a recursively read code. Subterm members are checked
at that very code. Other code rules enter via their witnessed readers. -/
noncomputable def readCode : (written : RawTerm) → Option (CodeRead host scope written)
  | .memberIdentity rawCode rawFirst rawNext => do
    let source ← readCode rawCode
    let first ← leaves.member source rawFirst
    let next ← leaves.member source rawNext
    return memberIdentity source first next
  | other => leaves.code other

theorem readCode_memberIdentity_iff {writtenCode writtenFirst writtenNext : RawTerm}
    (found : CodeRead host scope (.memberIdentity writtenCode writtenFirst writtenNext)) :
    readCode leaves (.memberIdentity writtenCode writtenFirst writtenNext) = some found ↔
      ∃ (code : CodeRead host scope writtenCode), readCode leaves writtenCode = some code ∧
        ∃ (first : MemberRead code writtenFirst), leaves.member code writtenFirst = some first ∧
          ∃ (next : MemberRead code writtenNext), leaves.member code writtenNext = some next ∧
            found = memberIdentity code first next := by
  rw [readCode]
  constructor
  · intro accepted
    obtain ⟨code, codeAt, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨first, firstAt, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨next, nextAt, same⟩ := Option.bind_eq_some_iff.mp tail
    exact ⟨code, codeAt, first, firstAt, next, nextAt, (Option.some.inj same).symm⟩
  · rintro ⟨code, codeAt, first, firstAt, next, nextAt, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨code, codeAt, Option.bind_eq_some_iff.mpr
      ⟨first, firstAt, Option.bind_eq_some_iff.mpr ⟨next, nextAt, rfl⟩⟩⟩

/-- Run the same actual source recursion at the opened lexical motive.
Its displayed predicate is pulled back to the lifted based reading.
Readers over the full displayed context can instead use the more
general `underMotiveReader` in the parent module. -/
noncomputable def readMotive {binder : Binder scope.total} (start : Start binder) (written : RawTerm)
    (inner : Leaves host (scope.underMotive binder)) :
    Option (MotiveSubterm (host := host) (scope := scope) start written) :=
  (readCode inner written).map fun body =>
    ⟨body.code, body.found, body.predicate.reindex
      ((Russell.decodeFibrant body.code.name).family.projection.pullbackForget start.erase)⟩

end CodeCompiler

section Reflexivity

variable {Ξ : Context.{u}} {binder : Binder Ξ} (start : Start binder)

abbrev reflexiveLine := binder.identityLine binder.pointed.point binder.pointed.atPoint

def reflexiveEnds : Endpoints (reflexiveLine (binder := binder)) start.family where
  lift _ := start.point
  projects side parameter := by
    cases side <;> exact start.projects parameter

/-- The displayed reflexivity witness is a weakening of the actual
displayed point. Its projection is the native reflexivity cube. -/
def reflWitness : Map Ξ (displayedIdentity (reflexiveLine (binder := binder)) start.family (reflexiveEnds start)).family.total where
  apply parameter :=
    ⟨binder.identityReflexivity.apply parameter, {
      value := start.family.family.total.restrict (start.point.apply parameter) CubeSub.weaken
      atLine := (start.family.family.projection.natural _ _).symm.trans
        (congrArg (fun entry => binder.pointed.total.restrict entry CubeSub.weaken) (start.projects parameter))
      endpoint := fun side => restrict_weaken_close start.family.family.total _ side }⟩
  natural parameter sub := Sigma.ext (binder.identityReflexivity.natural parameter sub)
    (PathLine.Member.heq_value (binder.identityReflexivity.natural parameter sub)
      ((restrict_weaken_lift start.family.family.total (start.point.apply parameter) sub).trans
        (congrArg (fun value => start.family.family.total.restrict value CubeSub.weaken)
          (start.point.natural parameter sub))))

theorem reflWitness_projects :
    (reflWitness start).thenMap
      (displayedIdentity (reflexiveLine (binder := binder)) start.family (reflexiveEnds start)).family.projection =
      binder.identityReflexivity := rfl

theorem reflWitness_change {Δ : Context.{u}} (map : Map Δ Ξ) :
    (map.thenMap (reflWitness start)).thenMap
      (displayedIdentity (reflexiveLine (binder := binder)) start.family (reflexiveEnds start)).family.projection =
      map.thenMap binder.identityReflexivity := rfl

end Reflexivity

section NativeReflexivity

variable {host : SignatureKaposiKovacsSyntax.Host.{u}} {scope : Scope.{u}} {rawType rawPoint : RawTerm}
  (code : CodeRead host scope rawType) (point : MemberRead code rawPoint)

abbrev memberReflIdentity : MemberIdentity scope.total :=
  MemberIdentity.reflexive code.code.name point.member.term.name point.member.atParameter

/-- The exact small proof returned by native reflexivity. -/
def nativeMemberRefl : MemberAt (memberReflIdentity code point).code :=
  let identity := memberReflIdentity code point
  cast (congrArg SectionAt identity.code_decodes.symm)
    ⟨Term.named (MemberIdentity.refl code.code.name point.member.term.name point.member.atParameter), fun _ => rfl⟩

theorem nativeMemberRefl_reads :
    RawTerm.elaborate host scope (.memberRefl rawType rawPoint) =
      some (.core (.member (memberReflIdentity code point).code (nativeMemberRefl code point))) := by
  rw [RawTerm.elaborate]
  exact Option.bind_eq_some_iff.mpr
    ⟨code.code, code.found, Option.bind_eq_some_iff.mpr ⟨point.member, point.found, rfl⟩⟩

theorem nativeMemberRefl_line :
    memberProof (memberReflIdentity code point) (nativeMemberRefl code point) =
      (memberReflIdentity code point).binder.identityReflexivity := by
  let identity := memberReflIdentity code point
  let basic : SectionAt identity.family :=
    ⟨Term.named (MemberIdentity.refl code.code.name point.member.term.name point.member.atParameter), fun _ => rfl⟩
  have decoded : cast (congrArg SectionAt identity.code_decodes) (nativeMemberRefl code point) = basic := by
    change cast (congrArg SectionAt identity.code_decodes) (cast (congrArg SectionAt identity.code_decodes.symm) basic) = basic
    exact cast_cast _ _ _
  unfold memberProof
  rw [decoded]
  apply Map.equal_of_apply_eq
  intro d parameter
  let original := identity.binder.identityReflexivity.apply parameter
  exact Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.encode_decode (family := identity.ambient) original.2))

/-- A displayed value for the native member reflexivity, whose complete
algebraic projection is the original checked small proof. -/
theorem displayedMemberRefl_reads :
    (reflWitness point.start).thenMap
      (displayedIdentity (memberReflIdentity code point).line code.predicate (reflexiveEnds point.start)).family.projection =
      memberProof (memberReflIdentity code point) (nativeMemberRefl code point) :=
  (reflWitness_projects point.start).trans (nativeMemberRefl_line code point).symm

theorem displayedMemberRefl_change {Δ : Context.{u}} (map : Map Δ scope.total) :
    (map.thenMap (reflWitness point.start)).thenMap
      (displayedIdentity (memberReflIdentity code point).line code.predicate (reflexiveEnds point.start)).family.projection =
      map.thenMap (memberProof (memberReflIdentity code point) (nativeMemberRefl code point)) :=
  congrArg (fun value => map.thenMap value) (displayedMemberRefl_reads code point)

variable {written : RawTerm} (source : CodeRead host scope written)
  (start : Start (.codes source.code.name))

def nativeCodeRefl : LargePathAt (CodeIdentity.reflexive source.code.name) :=
  ⟨Term.named (CodeIdentity.refl source.code.name), fun _ => rfl⟩

theorem nativeCodeRefl_reads :
    RawTerm.elaborate host scope (.codeRefl written) =
      some (.core (.codePath (CodeIdentity.reflexive source.code.name) (nativeCodeRefl source))) := by
  rw [RawTerm.elaborate]
  exact Option.bind_eq_some_iff.mpr ⟨source.code, source.found, rfl⟩

theorem displayedCodeRefl_reads :
    (reflWitness start).thenMap
      (displayedIdentity (CodeIdentity.reflexive source.code.name).line start.family (reflexiveEnds start)).family.projection =
      (nativeCodeRefl source).term.name :=
  reflWitness_projects start

open SignatureKaposiKovacsDisplayedEndpointAdjustment (SectionEnds)

variable (sigma : SignatureKaposiKovacsDisplayedRules.Section code.predicate)
  (ends : Endpoints (memberReflIdentity code point).line code.predicate)
  (boundary : SectionEnds (memberReflIdentity code point).line code.predicate ends sigma)

/-- The native small reflexivity proof has a canonical coherence
over the adjusted section image, even at path-related endpoint
sections. The whole underlying native proof is retained. -/
def nativeReflSection :
    Map scope.total boundary.coherence.family.total :=
  (memberProof (memberReflIdentity code point) (nativeMemberRefl code point)).thenMap boundary.coherentImage

theorem nativeReflSection_projects :
    ((nativeReflSection code point sigma ends boundary).thenMap boundary.coherence.family.projection).thenMap
      (displayedIdentity (memberReflIdentity code point).line code.predicate ends).family.projection =
    memberProof (memberReflIdentity code point) (nativeMemberRefl code point) := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact boundary.coherentImage_over
    ((memberProof (memberReflIdentity code point) (nativeMemberRefl code point)).apply entry)

end NativeReflexivity

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTermIdentityRecursion
