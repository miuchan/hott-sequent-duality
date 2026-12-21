import CubicalSignatureNativeSupportedCodeJResolution
import CubicalSignatureNativePrefixMemberIdentityPullbacks
import CubicalSignatureNativeCommonArgumentSpine
import CubicalSignatureNativeRawReflexivity

namespace NatCubical.Glue.Sections.SignatureNativeSupportedIdentityMotive

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt)
open SignatureSurface.Binding (memberMeaning)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeSupportedBasedCodeMotive (Site)
open SignatureNativeSupportedCodeJResolution (Body)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixEndpointTotals (total projection)
open SignatureNativePrefixArityLimits (constantMorphism lift)
open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixMemberIdentitySemantics (line proofLine presentation)
open SignatureNativePrefixMemberIdentityPullbacks (endpointPullback)
open SignatureNativePrefixIdentityInputs (identityArity prescribed observed)
open SignatureNativePrefixRelativeIdentityRequests (into)
open SignatureNativeCommonArgumentSpine (LocalPayload rechartLocal rechartLocal_observes rechartLocal_section)
open SignatureLexicalReflexivityRecheck (memberIdentity memberReflexivity member_cube)
open SignatureLexicalChartReindex (observeMember)
open SignatureKaposiKovacsDisplayedPathOverChange
  (ambientMap ambient_value_at ambient_universal classify_decoded reindex_fibrant encoded_reindex_coordinates)

universe u

noncomputable section
set_option maxHeartbeats 1500000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P scope}
  {domain first last source : RawTerm} (code : Body host site domain)

private abbrev evaluatedTotal := total code.endpoint code.motion
private abbrev evaluatedProjection := projection code.endpoint code.motion

/-- Both lexical selection and a strict, fully observed native section
are retained for an endpoint of the written identity. -/
structure SelectedMember (source : RawTerm) where
  inferred : Value scope.total
  checked : RawTerm.elaborate host scope source = some inferred
  member : MemberAt code.code.name
  selected : host.atMember code.code inferred = some member
  value : Morphism site.input (evaluatedTotal code)
  sectionAt : value.thenMap (evaluatedProjection code) = Morphism.id site.input
  observes : ∀ X, (value.map X).thenMap (Russell.classifyTotal (code.endpoint.family X)).value =
    (site.chart X).thenMap (observeMember member)

/-- The usual strict rechart check supplies the original section and
its exact observation in the requested supported body. -/
def ofRecharted (argument : LocalPayload site.input) {inferred : Value scope.total}
    (checked : RawTerm.elaborate host scope source = some inferred) {member : MemberAt code.code.name}
    (selected : host.atMember code.code inferred = some member) {value : Morphism site.input (evaluatedTotal code)}
    (found : rechartLocal argument code.endpoint code.motion = some value)
    (observes : ∀ X, (argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value =
      (site.chart X).thenMap (observeMember member)) : SelectedMember code source :=
  ⟨inferred, checked, member, selected, value, rechartLocal_section argument found,
    fun X => (rechartLocal_observes argument found X).trans (observes X)⟩

/-- Select a written endpoint at its actual supported motive site. The
checker verifies both lexical conversion and the whole native section. -/
def selectLocal (argument : LocalPayload site.input) (source : RawTerm) : Option (SelectedMember code source) := by
  classical
  exact (RawTerm.elaborate host scope source).attach.bind fun inferred =>
    (host.atMember code.code inferred.val).attach.bind fun member =>
      (rechartLocal argument code.endpoint code.motion).attach.bind fun value =>
        if agrees : ∀ X, (argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value =
            (site.chart X).thenMap (observeMember member.val) then
          some (ofRecharted code argument inferred.property member.property value.property agrees)
        else none

theorem selectLocal_replays (argument : LocalPayload site.input) {inferred : Value scope.total}
    (checked : RawTerm.elaborate host scope source = some inferred) {member : MemberAt code.code.name}
    (selected : host.atMember code.code inferred = some member) {value : Morphism site.input (evaluatedTotal code)}
    (found : rechartLocal argument code.endpoint code.motion = some value)
    (observes : ∀ X, (argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value =
      (site.chart X).thenMap (observeMember member)) :
    selectLocal code argument source = some (ofRecharted code argument checked selected found observes) := by
  classical
  simp only [selectLocal, Option.attach_eq_some _ ⟨inferred, checked⟩, Option.bind_some,
    Option.attach_eq_some _ ⟨member, selected⟩, Option.attach_eq_some _ ⟨value, found⟩, dite_eq_left observes]

private abbrev originalFamily := Russell.decodeFibrant code.code.name

private theorem originalReindex (X : P.models.Obj) :
    (originalFamily code).reindex (site.chart X) = code.endpoint.family X :=
  (Russell.decodeFibrant_reindex _ _).trans ((congrArg Russell.decodeFibrant (code.names X).symm).trans (Russell.decodeFibrant_classify _))

private abbrev lexicalProjection (X : P.models.Obj) :=
  ambientMap (originalFamily code) (code.endpoint.family X) (site.chart X) (originalReindex code X)

private theorem reads (chosen : SelectedMember code source) (X : P.models.Obj) :
    (chosen.value.map X).thenMap (lexicalProjection code X).value = (site.chart X).thenMap chosen.member.term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  apply ambient_value_at (originalFamily code) (code.endpoint.family X) (site.chart X) (originalReindex code X)
  · exact (congrArg (site.chart X).apply (congrArg (fun map => (map.map X).apply point) chosen.sectionAt)).trans
      (chosen.member.atParameter ((site.chart X).apply point)).symm
  · rw [classify_decoded]
    exact congrArg (fun map => map.apply point) (chosen.observes X)

private def evaluated : Presentation (evaluatedProjection code) where
  family := code.endpoint.family
  read _ := ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩
  over _ := rfl

variable (a : SelectedMember code first) (b : SelectedMember code last)

private def ends : Bool → Morphism site.input (evaluatedTotal code)
  | false => a.value
  | true => b.value

private theorem typed (side : Bool) : (ends code a b side).thenMap (evaluatedProjection code) = Morphism.id site.input := by
  cases side
  · exact a.sectionAt
  · exact b.sectionAt

private abbrev index := Morphism.id site.input

private abbrev displayed := presentation (evaluated code) index (ends code a b) (typed code a b)

private abbrev original : MemberIdentity scope.total := memberMeaning a.member b.member

private abbrev sourceCode : Term scope.total russellUniverse.{u} := Term.named (original code a b).code

private theorem checked : RawTerm.code host scope (.memberIdentity domain first last) = some (sourceCode code a b) := by
  unfold RawTerm.code
  rw [RawTerm.elaborate, a.checked, b.checked]
  rw [show (RawTerm.elaborate host scope domain).bind Host.asCode = some code.code from code.checked]
  simp only [Option.bind_eq_bind, Option.bind_some, a.selected, b.selected, Option.pure_def]
  rfl

private theorem end_reads (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) (side : Bool) :
    (lexicalProjection code X).value.apply
      (((line (evaluated code) index (ends code a b) (typed code a b) X).endpoint side).apply point) =
      ((original code a b).line.endpoint side).apply ((site.chart X).apply point) := by
  cases side
  · exact congrArg (fun map => map.apply point) (reads code a X)
  · exact congrArg (fun map => map.apply point) (reads code b X)

theorem identity_family (X : P.models.Obj) :
    ((displayed code a b).endpoint.family X) = Russell.decodeFibrant ((site.chart X).thenMap (sourceCode code a b).name) := by
  let identity := original code a b
  have lexical := reindex_fibrant (originalFamily code) (code.endpoint.family X) identity.line
    (line (evaluated code) index (ends code a b) (typed code a b) X) (site.chart X) (site.chart X) (originalReindex code X)
    (fun point => ((site.chart X).natural point CubeSub.weaken).symm) (end_reads code a b X)
  exact lexical.symm.trans ((congrArg (fun fibrant => fibrant.reindex (site.chart X)) identity.code_decodes).symm.trans
    (Russell.decodeFibrant_reindex _ _))

/-- Interpret the original written identity by its actual compact
relative path family, on a caller with regular matching support. -/
def identity : Body host site (.memberIdentity domain first last) where
  code := sourceCode code a b
  checked := checked code a b
  endpoint := (displayed code a b).endpoint
  motion := (displayed code a b).motions
  names X := (congrArg Fibrant.classify (identity_family code a b X)).trans (Russell.classify_decodeFibrant _)
  matching f g fib := endpointPullback (evaluated code) index (ends code a b) (typed code a b)
    (P.pullback f g fib).1.cone (site.supported f g fib) (code.matching f g fib) (site.supported f g fib)

section Reflexivity

variable (center : SelectedMember code source)

private abbrev stationary := center.value.thenMap (constantMorphism (evaluatedTotal code))

private def reflexiveInput : Morphism site.input (identityArity (evaluatedProjection code) index (ends code center center)) :=
  lift (prescribed index (ends code center center)) (observed (evaluatedProjection code)) (Morphism.id site.input)
    (stationary code center) fun X => by
      apply Map.equal_of_apply_eq
      intro d point
      funext coordinate
      cases coordinate with
      | endpoint side =>
        cases side <;> exact (restrict_weaken_close _ ((center.value.map X).apply point) _).symm
      | index =>
        exact (((evaluatedProjection code).map X).natural ((center.value.map X).apply point) CubeSub.weaken).trans
          (congrArg (fun map : Morphism site.input site.input =>
            (site.input.space X).restrict ((map.map X).apply point) CubeSub.weaken) center.sectionAt) |>.symm

private abbrev request := (reflexiveInput code center).thenMap (into (evaluatedProjection code) index
  (ends code center center) (typed code center center))

def reflexivityValue : Morphism site.input
    (total (identity code center center).endpoint (identity code center center).motion) :=
  (request code center).thenMap (displayed code center center).pack

theorem reflexivity_index : (reflexivityValue code center).thenMap
    (projection (identity code center center).endpoint (identity code center center).motion) = Morphism.id site.input := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun map => map.apply (((request code center).map X).apply point))
    ((displayed code center center).backward_over X)

/-- The full reflexive path is the constant path at the actual selected
point on every cube of this supported site. -/
theorem reflexivity_line (X : P.models.Obj) : ((reflexivityValue code center).map X).thenMap
    (proofLine (evaluated code) index (ends code center center) (typed code center center) X) = (stationary code center).map X := by
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (SignatureNativePrefixRelativeIdentityRequests.whole (evaluatedProjection code) index (ends code center center)
    (typed code center center) |>.map X |>.apply)
      (((displayed code center center).read X).forward_backward (((request code center).map X).apply point))

abbrev reflexivityMember : MemberAt (identity code center center).code.name := memberReflexivity code.code.name center.member

abbrev reflexivityLexical : Value scope.total := .core (.member (identity code center center).code.name (reflexivityMember code center))

theorem reflexivity_checked :
    RawTerm.elaborate host scope (.memberRefl domain source) = some (reflexivityLexical code center) :=
  (SignatureKaposiKovacsDeclarativeFormations.memberRefl_exact host scope).mpr
    ⟨code.code, center.member, code.checked, Option.bind_eq_some_iff.mpr ⟨center.inferred, center.checked, center.selected⟩, rfl⟩

private def readRetag {K : Context.{u}} {first last : Fibrant.{u+1,u} K} (same : first = last) :
    Map first.family.total last.family.total := same ▸ Map.identityMap first.family.total

private theorem realized_retag {K L : Context.{u}} {first last : Fibrant.{u+1,u} K} {target : Fibrant.{u+1,u} L}
    (same : first = last) (change : Map L K) (base : first.reindex change = target) (chosen : last.reindex change = target) :
    ((first.family.realizedMap change (congrArg Fibrant.family base)).value).thenMap (readRetag same) =
      (last.family.realizedMap change (congrArg Fibrant.family chosen)).value := by
  cases same
  rfl

private abbrev proofDecoder := Russell.decodeFibrant (identity code center center).code.name

private theorem proofReindex (X : P.models.Obj) :
    (proofDecoder code center).reindex (site.chart X) = (identity code center center).endpoint.family X :=
  (Russell.decodeFibrant_reindex _ _).trans (identity_family code center center X).symm

private abbrev proofProjection (X : P.models.Obj) :=
  ambientMap (proofDecoder code center) ((identity code center center).endpoint.family X) (site.chart X) (proofReindex code center X)

private theorem projected_whole (X : P.models.Obj) {d : Nat}
    (native : ((identity code center center).endpoint.family X).family.total.At d) :
    ((original code center center).proofDecode.apply ((proofProjection code center X).value.apply native)).2.value =
      (lexicalProjection code X).value.apply ((proofLine (evaluated code) index (ends code center center) (typed code center center) X).apply native) := by
  let original := original code center center
  let atSite := site.chart X
  let family := code.endpoint.family X
  let line := line (evaluated code) index (ends code center center) (typed code center center) X
  let ambientEq : original.ambient.reindex atSite = family := originalReindex code X
  have full {n : Nat} (parameter : (site.input.space X).At n) :
      atSite.apply (line.line parameter) = original.line.line (atSite.apply parameter) :=
    (atSite.natural parameter CubeSub.weaken).symm
  have signed {n : Nat} (parameter : (site.input.space X).At n) (side : Bool) :
      (ambientMap original.ambient family atSite ambientEq).value.apply ((line.endpoint side).apply parameter) =
        (original.line.endpoint side).apply (atSite.apply parameter) :=
    end_reads code center center X parameter side
  let large := reindex_fibrant original.ambient family original.line line atSite atSite ambientEq full signed
  have bridge := realized_retag original.code_decodes atSite (proofReindex code center X) large
  have projected := encoded_reindex_coordinates original.ambient family original.line line atSite atSite ambientEq full signed native
  have left := congrArg (fun map => ((SmallDisplayedPaths.encodeMap original.ambient original.line).apply (map.apply native)).2.value) bridge
  exact left.trans projected

theorem reflexivity_observes (X : P.models.Obj) :
    ((reflexivityValue code center).map X).thenMap (Russell.classifyTotal ((identity code center center).endpoint.family X)).value =
      (site.chart X).thenMap (observeMember (reflexivityMember code center)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let member := reflexivityMember code center
  let lexical := original code center center
  let native := ((reflexivityValue code center).map X).apply point
  let showLexical := proofProjection code center X
  let chart := site.chart X
  let showCenter := (lexicalProjection code X).value
  have located : ((identity code center center).endpoint.family X).family.projection.apply native = point :=
    congrArg (fun map => (map.map X).apply point) (reflexivity_index code center)
  have same : showLexical.value.apply native = member.term.name.apply (chart.apply point) := by
    apply lexical.proof_decode_injective
    · exact (showLexical.over native).trans ((congrArg chart.apply located).trans (member.atParameter _).symm)
    · exact (projected_whole code center X native).trans
        ((congrArg showCenter.apply (congrArg (fun map => map.apply point) (reflexivity_line code center X))).trans
          ((showCenter.natural ((center.value.map X).apply point) CubeSub.weaken).symm.trans
            ((congrArg (fun value => (originalFamily code).family.total.restrict value CubeSub.weaken)
              (congrArg (fun map => map.apply point) (reads code center X))).trans
                (member_cube code.code.name center.member (chart.apply point)).symm)))
  have classifies := (congrArg showLexical.value.thenMap (classify_decoded lexical.code)).symm.trans
    (ambient_universal (proofDecoder code center) ((identity code center center).endpoint.family X) chart (proofReindex code center X))
  exact (congrArg (fun map => map.apply native) classifies).symm.trans
    (congrArg (Russell.decoded.reindexFamilyMap lexical.code).value.apply same)

/-- The literal reflexivity proof can be supplied as a strict member
operand on the supported arity. Its lexical check is `reflexivity_checked`. -/
def reflexivity : LocalPayload site.input :=
  ⟨(identity code center center).endpoint, (identity code center center).motion, reflexivityValue code center,
    reflexivity_index code center⟩

end Reflexivity

end
end NatCubical.Glue.Sections.SignatureNativeSupportedIdentityMotive
