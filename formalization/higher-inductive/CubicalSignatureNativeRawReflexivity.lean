import CubicalSignatureNativeRawMemberIdentity
import CubicalSignatureNativeCodeLineGeometry
import CubicalSignatureLexicalReflexivityRecheck
import CubicalSignatureKaposiKovacsDeclarativeFormations
import CubicalSignatureKaposiKovacsDisplayedConstantMotiveBetaChart

namespace NatCubical.Glue.Sections.SignatureNativeRawReflexivity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context CodeIdentity MemberIdentity)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixArityLimits (pathShape constantMorphism lift)
open SignatureNativePrefixMemberIdentitySemantics
  (SelectedMember evaluatedProjection evaluatedTotal evaluated meaning members members_at evaluatedIdentity presentation
    proofLine meaning_endpoint lexicalProjection lexicalProofProjection originalIdentity evaluatedIdentity_family)
open SignatureNativePrefixMemberIdentityPathNames (lexicalMotions)
open SignatureNativePrefixIdentityInputs (identityArity prescribed observed)
open SignatureNativePrefixRelativeIdentityRequests (into)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativeRawMemberIdentity (SectionRead read)
open SignatureNativeCodeLineGeometry (Realized changeIdentity)
open SignatureLexicalReflexivityRecheck (memberIdentity memberReflexivity codeReflexivity member_cube code_cube)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureKaposiKovacsDisplayedPathOverChange (ambientMap reindex_fibrant encoded_reindex_coordinates ambient_universal classify_decoded)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
  {host : Host.{u}} {domain point : RawTerm} (code : Meaning host site domain) (motion : Motions code.endpoint)
  (center : SelectedMember code motion point)

private abbrev over := evaluatedProjection code motion
private abbrev index := Morphism.id site.input
private abbrev ends := members code motion center center
private abbrev typed := members_at code motion center center
private abbrev stationary := center.value.thenMap (constantMorphism (evaluatedTotal code motion))

/-- The actual reflexive request is the constant whole path at the
    selected point. Its two endpoints and result index are computed. -/
def input : Morphism site.input (identityArity (over code motion) index (ends code motion center)) :=
  lift (prescribed index (ends code motion center)) (observed (over code motion)) (Morphism.id site.input)
    (stationary code motion center) fun X => by
      apply Map.equal_of_apply_eq
      intro d point
      funext coordinate
      cases coordinate with
      | endpoint side =>
        cases side <;> exact (restrict_weaken_close _ ((center.value.map X).apply point) _).symm
      | index =>
        exact (((over code motion).map X).natural ((center.value.map X).apply point) CubeSub.weaken).trans
          (congrArg (fun map : Morphism site.input site.input =>
            (site.input.space X).restrict ((map.map X).apply point) CubeSub.weaken) center.sectionAt) |>.symm

private abbrev display := presentation (evaluated code motion) index (ends code motion center) (typed code motion center)

private abbrev request := (input code motion center).thenMap (into (over code motion) index (ends code motion center) (typed code motion center))

def evaluatedSection : Morphism site.input (total (evaluatedIdentity code motion center center) (lexicalMotions code motion center center)) :=
  (request code motion center).thenMap (display code motion center).pack

theorem evaluated_index : (evaluatedSection code motion center).thenMap
    (projection (evaluatedIdentity code motion center center) (lexicalMotions code motion center center)) = Morphism.id site.input := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun map => map.apply (((request code motion center).map X).apply point))
    ((display code motion center).backward_over X)

/-- The compact native proof reads exactly the weakened whole point
    on each generalized cube, not just at its two endpoints. -/
theorem evaluated_line (X : P.models.Obj) : ((evaluatedSection code motion center).map X).thenMap
    (proofLine (evaluated code motion) index (ends code motion center) (typed code motion center) X) =
    (stationary code motion center).map X := by
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (SignatureNativePrefixRelativeIdentityRequests.whole (over code motion) index (ends code motion center)
    (typed code motion center) |>.map X |>.apply)
      (((display code motion center).read X).forward_backward (((request code motion center).map X).apply point))

private def transportSection {first last : Endpoint site.input} (same : first = last) (motion : Motions first)
    (term : Morphism site.input (total first motion)) : Morphism site.input (total last (same ▸ motion)) := by
  cases same
  exact term

theorem transportSection_index {first last : Endpoint site.input} (same : first = last) (motion : Motions first)
    (term : Morphism site.input (total first motion)) :
    (transportSection same motion term).thenMap (projection last (same ▸ motion)) = term.thenMap (projection first motion) := by
  cases same
  rfl

abbrev output := read code motion center center

def sectionValue : Morphism site.input (total (output code motion center).tree.evaluate.endpoint
    ((output code motion center).tree.motions (output code motion center).leaves)) :=
  transportSection (meaning_endpoint code motion center center).symm (lexicalMotions code motion center center)
    (evaluatedSection code motion center)

abbrev lexical := memberReflexivity code.code.name center.member

abbrev outcome : Value scope.total := .core (.member (memberIdentity code.code.name center.member).code (lexical code motion center))

/-- The original checker returns the native lexical reflexivity member
    at the actual converted operand selected above. -/
theorem checked : RawTerm.elaborate host scope (.memberRefl domain point) = some (outcome code motion center) :=
  (SignatureKaposiKovacsDeclarativeFormations.memberRefl_exact host scope).mpr
    ⟨code.code, center.member, code.checked, Option.bind_eq_some_iff.mpr ⟨center.inferred, center.checked, center.selected⟩, rfl⟩

private def readRetag {K : Context.{u}} {first last : Fibrant.{u+1,u} K} (same : first = last) :
    Map first.family.total last.family.total := same ▸ Map.identityMap first.family.total

private theorem realized_retag {K L : Context.{u}} {first last : Fibrant.{u+1,u} K} {target : Fibrant.{u+1,u} L}
    (same : first = last) (change : Map L K) (source : first.reindex change = target) (chosen : last.reindex change = target) :
    ((first.family.realizedMap change (congrArg Fibrant.family source)).value).thenMap (readRetag same) =
      (last.family.realizedMap change (congrArg Fibrant.family chosen)).value := by
  cases same
  rfl

private abbrev lexicalIdentity := originalIdentity code motion center center

private abbrev nativeLine (X : P.models.Obj) := SignatureNativePrefixMemberIdentitySemantics.line (evaluated code motion) index
  (ends code motion center) (typed code motion center) X

/-- Decoding a native identity proof at the original lexical chart
    compares the entire path, including the newest dimension. -/
theorem projected_whole (X : P.models.Obj) {d : Nat} (native : (evaluatedIdentity code motion center center |>.family X).family.total.At d) :
    ((lexicalIdentity code motion center).proofDecode.apply
      ((lexicalProofProjection code motion center center X).value.apply native)).2.value =
    (lexicalProjection code X).value.apply
      ((proofLine (evaluated code motion) index (ends code motion center) (typed code motion center) X).apply native) := by
  let original := lexicalIdentity code motion center
  let atSite := site.chart X
  let next := code.endpoint.family X
  let line := nativeLine code motion center X
  let ambientEq : original.ambient.reindex atSite = next := Russell.decodeFibrant_reindex _ _
  have full {n : Nat} (parameter : (site.input.space X).At n) :
      atSite.apply (line.line parameter) = original.line.line (atSite.apply parameter) :=
    (atSite.natural parameter CubeSub.weaken).symm
  have signed {n : Nat} (parameter : (site.input.space X).At n) (side : Bool) :
      (ambientMap original.ambient next atSite ambientEq).value.apply ((line.endpoint side).apply parameter) =
        (original.line.endpoint side).apply (atSite.apply parameter) := by
    cases side <;> exact congrArg (fun map => map.apply parameter) (center.reads X)
  let family := SmallDisplayedPaths.fibrant original.ambient original.line
  let exactFamily := reindex_fibrant original.ambient next original.line line atSite atSite ambientEq full signed
  have bridge := realized_retag original.code_decodes atSite
    ((Russell.decodeFibrant_reindex _ _).trans (evaluatedIdentity_family code motion center center X).symm) exactFamily
  have projected := encoded_reindex_coordinates original.ambient next original.line line atSite atSite ambientEq full signed native
  have left := congrArg (fun map => ((SmallDisplayedPaths.encodeMap original.ambient original.line).apply (map.apply native)).2.value) bridge
  exact left.trans projected

private theorem evaluated_observation (X : P.models.Obj) :
    (site.chart X).thenMap (observeMember (lexical code motion center)) =
      ((evaluatedSection code motion center).map X).thenMap
        (Russell.classifyTotal ((evaluatedIdentity code motion center center).family X)).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let member := lexical code motion center
  let original := lexicalIdentity code motion center
  let native := ((evaluatedSection code motion center).map X).apply point
  let showLexical := lexicalProofProjection code motion center center X
  let chart := site.chart X
  let showCenter := (lexicalProjection code X).value
  have located : ((evaluatedIdentity code motion center center).family X).family.projection.apply native = point :=
    congrArg (fun map => (map.map X).apply point) (evaluated_index code motion center)
  have same : showLexical.value.apply native = member.term.name.apply (chart.apply point) := by
    apply original.proof_decode_injective
    · exact (showLexical.over native).trans ((congrArg chart.apply located).trans (member.atParameter _).symm)
    · exact (projected_whole code motion center X native).trans
        ((congrArg showCenter.apply (congrArg (fun map => map.apply point) (evaluated_line code motion center X))).trans
          ((showCenter.natural ((center.value.map X).apply point) CubeSub.weaken).symm.trans
            ((congrArg (fun value => (Russell.decodeFibrant code.code.name).family.total.restrict value CubeSub.weaken)
              (congrArg (fun map : Map (site.input.space X) (Russell.decodeFibrant code.code.name).family.total => map.apply point)
                (center.reads X))).trans
                (member_cube code.code.name center.member (chart.apply point)).symm)))
  have sameFamily : (Russell.decodeFibrant original.code).reindex chart =
      (evaluatedIdentity code motion center center).family X :=
    (Russell.decodeFibrant_reindex _ _).trans (evaluatedIdentity_family code motion center center X).symm
  have classifies := (congrArg showLexical.value.thenMap (classify_decoded original.code)).symm.trans
    (ambient_universal (Russell.decodeFibrant original.code) ((evaluatedIdentity code motion center center).family X) chart sameFamily)
  exact (congrArg (Russell.decoded.reindexFamilyMap original.code).value.apply same.symm).trans
    (congrArg (fun map => map.apply native) classifies)

private theorem transportSection_observation {first last : Endpoint site.input} (same : first = last)
    (motion : Motions first) (term : Morphism site.input (total first motion)) (X : P.models.Obj) :
    ((transportSection same motion term).map X).thenMap (Russell.classifyTotal (last.family X)).value =
      (term.map X).thenMap (Russell.classifyTotal (first.family X)).value := by
  cases same
  rfl

theorem observes (X : P.models.Obj) : (site.chart X).thenMap (observeMember (lexical code motion center)) =
    ((sectionValue code motion center).map X).thenMap
      (Russell.classifyTotal ((output code motion center).tree.evaluate.endpoint.family X)).value :=
  (evaluated_observation code motion center X).trans
    (transportSection_observation (meaning_endpoint code motion center center).symm (lexicalMotions code motion center center)
      (evaluatedSection code motion center) X).symm

/-- Tie the canonical native reflexivity section to the exact original
    checked member using its whole decoded observation. -/
def interpreted : SectionRead (output code motion center).tree.evaluate
    ((output code motion center).tree.motions (output code motion center).leaves) (.memberRefl domain point) where
  value := ⟨outcome code motion center, checked code motion center, (memberIdentity code.code.name center.member).code,
    lexical code motion center, rfl, sectionValue code motion center, observes code motion center⟩
  sectionAt := (transportSection_index (meaning_endpoint code motion center center).symm (lexicalMotions code motion center center)
    (evaluatedSection code motion center)).trans (evaluated_index code motion center)

section Code

/-- Universe reflexivity returns a code path under the original checker,
    whose whole lexical cube is the constant path at the selected code. -/
theorem code_checked : RawTerm.elaborate host scope (.codeRefl domain) =
    some (.core (.codePath (CodeIdentity.reflexive code.code.name) (codeReflexivity code.code))) :=
  (SignatureKaposiKovacsDeclarativeFormations.codeRefl_exact host scope).mpr ⟨code.code, code.checked, rfl⟩

def codeCylinder (X : P.models.Obj) : Realized (changeIdentity (CodeIdentity.reflexive code.code.name) (site.chart X)) where
  family := (code.endpoint.family X).reindex (SignatureAlgebraMapCubes.forget (site.input.space X) 1)
  atEnd side := by
    have point : (SignatureNativeCodeLinePullbacks.endpointMap (site.input.space X) side).thenMap
        (SignatureAlgebraMapCubes.forget (site.input.space X) 1) = Map.identityMap _ := rfl
    rw [Fibrant.reindex_compose, point, Fibrant.reindex_identity]
    cases side <;> rfl

/-- The actual constant native display reads the same entire universe
    line as the original lexical reflexivity proof. -/
theorem codeCylinder_whole (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (codeCylinder code X).line.value point =
      (SignatureLexical.largeLine (CodeIdentity.reflexive code.code.name) (codeReflexivity code.code)).value
        ((site.chart X).apply point) := by
  rw [code_cube]
  have fiber := SignatureNativeCodeLineGeometry.classify_reindex (code.endpoint.family X)
    (SignatureAlgebraMapCubes.forget (site.input.space X) 1)
  exact (congrArg (fun line => (SignatureNativeCodeLinePullbacks.readLine line).value point) fiber).trans
    (((code.endpoint.family X).classify.natural point CubeSub.weaken).symm.trans
      (congrArg (fun value => russellUniverse.restrict value CubeSub.weaken)
        (congrArg (fun name => name.apply point) (Russell.classify_decodeFibrant ((site.chart X).thenMap code.code.name)))))

end Code

end
end NatCubical.Glue.Sections.SignatureNativeRawReflexivity
