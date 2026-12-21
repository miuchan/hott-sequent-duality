import CubicalSignatureNativeRawReflexivity
import CubicalSignatureNativeAcceptedExpressionGuards

namespace NatCubical.Glue.Sections.SignatureNativeIteratedReflexivity

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDeclarativeFormations (memberRefl_exact)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember evaluatedTotal evaluated members members_at proofLine)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixArityLimits (constantMorphism)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativePrefixCheckedEndpointBoundaries (Target cover)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativePrefixRuleCompilation (guardInclusion)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {host : Host.{u}}

/-- A represented original code and point, with no separate interpretation
    of their newly formed identity or reflexivity proof. -/
structure Frame (host : Host.{u}) (site : Site P.paths scope) (domain point : RawTerm) where
  code : Meaning host site domain
  motion : Motions code.endpoint
  pointRead : SectionRead code motion point

namespace Frame

variable {domain point : RawTerm} (current : Frame host site domain point)

abbrev Center := {center : SelectedMember current.code current.motion point // current.pointRead.select = some center}

def findCenter : Option current.Center := current.pointRead.select.attach

theorem selected_from_success {outcome : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.memberRefl domain point) = some outcome) : current.findCenter.isSome := by
  obtain ⟨chosenCode, member, codeAt, memberAt, _⟩ := (memberRefl_exact host scope).mp accepted
  have sameCode := Option.some.inj (codeAt.symm.trans current.code.checked)
  subst chosenCode
  rw [current.pointRead.value.checked] at memberAt
  have passes : (host.atMember current.code.code current.pointRead.value.lexical).isSome :=
    Option.isSome_of_eq_some memberAt
  rw [findCenter, Option.isSome_attach]
  exact current.pointRead.select_exact.mpr passes

/-- The selected center retains the very same whole native map as the
    original represented point. The host only checks its type. -/
theorem center_native (center : current.Center) : center.val.value = current.pointRead.value.native := by
  obtain ⟨chosen, _, same⟩ := Option.map_eq_some_iff.mp center.property
  rw [← same]

abbrev atCenter (center : current.Center) := SignatureNativeRawReflexivity.output current.code current.motion center.val

abbrev atProof (center : current.Center) := SignatureNativeRawReflexivity.interpreted current.code current.motion center.val

def next (center : current.Center) : Frame host site (.memberIdentity domain point point) (.memberRefl domain point) :=
  ⟨(current.atCenter center).tree.evaluate, (current.atCenter center).tree.motions (current.atCenter center).leaves,
    current.atProof center⟩

/-- Check the original point conversion and compute the actual native
    identity family and full reflexivity section. -/
def advance : Option (Frame host site (.memberIdentity domain point point) (.memberRefl domain point)) :=
  current.findCenter.map current.next

theorem advance_exact {outcome : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.memberRefl domain point) = some outcome) :
    ∃ center : current.Center, current.advance = some (current.next center) ∧
      (current.next center).pointRead.value.lexical = outcome := by
  obtain ⟨center, found⟩ := Option.isSome_iff_exists.mp (current.selected_from_success accepted)
  refine ⟨center, ?_, Option.some.inj ((current.next center).pointRead.value.checked.symm.trans accepted)⟩
  unfold advance
  rw [found]
  rfl

theorem next_member_code (center : current.Center) :
    (current.next center).pointRead.value.code = (current.next center).code.code.name := rfl

theorem next_select (center : current.Center)
    (converts : host.identity.converts (current.next center).code.code.name (current.next center).code.code.name) :
    (current.next center).findCenter.isSome := by
  let next := current.next center
  have found : (host.atMember next.code.code next.pointRead.value.lexical).isSome := by
    unfold Host.atMember
    rw [next.pointRead.value.erased]
    change (host.identity.member next.pointRead.value.member : Option (SignatureSurface.MemberAt next.code.code.name)).isSome
    let value : SignatureSurface.MemberAt next.code.code.name := current.next_member_code center ▸ next.pointRead.value.member
    exact Option.isSome_of_eq_some ((host.identity.member_eq_some _ value).mpr
      ⟨(current.next_member_code center).symm ▸ converts, rfl⟩)
  rw [findCenter, Option.isSome_attach]
  exact next.pointRead.select_exact.mpr found

/-- The whole next-dimensional native cube is the weakening of the
    already interpreted point on every model and exterior dimension. -/
theorem whole (center : current.Center) (X : P.models.Obj) :
    ((SignatureNativeRawReflexivity.evaluatedSection current.code current.motion center.val).map X).thenMap
      (proofLine (evaluated current.code current.motion) (Morphism.id site.input)
        (members current.code current.motion center.val center.val)
        (members_at current.code current.motion center.val center.val) X) =
      (current.pointRead.value.native.thenMap (constantMorphism (evaluatedTotal current.code current.motion))).map X :=
  (SignatureNativeRawReflexivity.evaluated_line current.code current.motion center.val X).trans
    (congrArg (fun map => (map.thenMap (constantMorphism (evaluatedTotal current.code current.motion))).map X)
      (current.center_native center))

def target : Target current.code.endpoint host site domain where
  code := current.code.code
  checked := current.code.checked
  index := Morphism.id site.input
  names X := ((congrArg Fibrant.classify (current.code.decodes X)).trans (Russell.classify_decodeFibrant _)).symm

variable (center : current.Center)
  (reflexive : host.identity.converts (current.next center).code.code.name (current.next center).code.code.name)
  (guards : List (Guard scope.base))

private abbrev admitted : host.identity.converts (current.next center).pointRead.value.code (current.next center).code.code.name :=
  (current.next_member_code center).symm ▸ reflexive

/-- Install the original iterated member at its written guard, with the
    identity code that the original checker actually forms. -/
abbrev guarded := SignatureNativeAcceptedExpressionGuards.compiled (current.next center).target
  (current.next center).pointRead.value (current.next center).pointRead.sectionAt (current.admitted center reflexive) guards

theorem guarded_reads (i : Fin (current.guarded center reflexive guards).checked.length) :
    let compiled := current.guarded center reflexive guards
    (enter site.parameter (cover compiled.checked) i).thenMap compiled.native.boundary =
      (guardInclusion site.input site.parameter (compiled.checked.get i).face).thenMap (current.next center).pointRead.value.native :=
  SignatureNativeAcceptedExpressionGuards.reads_value (current.next center).target (current.next center).pointRead.value
    (current.next center).pointRead.sectionAt (current.admitted center reflexive) guards i

theorem guarded_original (i : Fin (current.guarded center reflexive guards).checked.length) :
    let compiled := current.guarded center reflexive guards
    (compiled.checked.get i).face = guards.get (SignatureNativeAcceptedExpressionGuards.originalLabel
      (current.next center).target (current.next center).pointRead.value (current.next center).pointRead.sectionAt
      (current.admitted center reflexive) guards i) ∧
    (compiled.checked.get i).written = .memberRefl domain point :=
  SignatureNativeAcceptedExpressionGuards.original (current.next center).target (current.next center).pointRead.value
    (current.next center).pointRead.sectionAt (current.admitted center reflexive) guards i

end Frame

/-- The original spelling at the next level adds the native member
    identity and native reflexivity constructors to the current terms. -/
def syntaxAfter (domain point : RawTerm) : Nat → RawTerm × RawTerm
  | 0 => (domain, point)
  | depth + 1 =>
    let (type, member) := syntaxAfter domain point depth
    (.memberIdentity type member member, .memberRefl type member)

variable {domain point : RawTerm} (original : Frame host site domain point)

def compile : (depth : Nat) → Option (Frame host site (syntaxAfter domain point depth).1 (syntaxAfter domain point depth).2)
  | 0 => some original
  | depth + 1 => (compile depth).bind Frame.advance

/-- Success of the original outermost checker call recovers all the
    native frames at finite depth, with the exact original result. -/
theorem compile_exact (depth : Nat) {outcome : Value scope.total}
    (accepted : RawTerm.elaborate host scope (syntaxAfter domain point depth).2 = some outcome) :
    ∃ final, compile original depth = some final ∧ final.pointRead.value.lexical = outcome := by
  induction depth generalizing outcome with
  | zero =>
    exact ⟨original, rfl, Option.some.inj (original.pointRead.value.checked.symm.trans accepted)⟩
  | succ depth smaller =>
    obtain ⟨_, _, _, pointAt, _⟩ := (memberRefl_exact host scope).mp accepted
    obtain ⟨_, acceptedPoint, _⟩ := Option.bind_eq_some_iff.mp pointAt
    obtain ⟨current, reached, _⟩ := smaller acceptedPoint
    obtain ⟨center, next, same⟩ := current.advance_exact accepted
    exact ⟨current.next center, by rw [compile, reached]; exact next, same⟩

/-- Read each successive whole native line from original checker success,
    with the preceding result retained as its genuine point. -/
theorem compile_next (depth : Nat) {outcome : Value scope.total}
    (accepted : RawTerm.elaborate host scope (syntaxAfter domain point (depth + 1)).2 = some outcome) :
    ∃ (current : Frame host site (syntaxAfter domain point depth).1 (syntaxAfter domain point depth).2)
      (center : current.Center), compile original depth = some current ∧
        compile original (depth + 1) = some (current.next center) ∧
        (current.next center).pointRead.value.lexical = outcome := by
  obtain ⟨_, _, _, pointAt, _⟩ := (memberRefl_exact host scope).mp accepted
  obtain ⟨_, acceptedPoint, _⟩ := Option.bind_eq_some_iff.mp pointAt
  obtain ⟨current, reached, _⟩ := compile_exact original depth acceptedPoint
  obtain ⟨center, next, same⟩ := current.advance_exact accepted
  exact ⟨current, center, reached, by rw [compile, reached]; exact next, same⟩

/-- An initial checked point and reflexivity of the host's conversion
    on codes give original checked members at all finite depths. -/
theorem compile_all (initial : original.findCenter.isSome)
    (reflexive : ∀ code : Map scope.total russellUniverse.{u}, host.identity.converts code code) (depth : Nat) :
    ∃ final, compile original depth = some final ∧ final.findCenter.isSome := by
  induction depth with
  | zero => exact ⟨original, rfl, initial⟩
  | succ depth earlier =>
    obtain ⟨current, reached, typed⟩ := earlier
    obtain ⟨center, found⟩ := Option.isSome_iff_exists.mp typed
    have installed : current.advance = some (current.next center) := by rw [Frame.advance, found]; rfl
    exact ⟨current.next center, by rw [compile, reached]; exact installed, current.next_select center (reflexive _)⟩

end
end NatCubical.Glue.Sections.SignatureNativeIteratedReflexivity
