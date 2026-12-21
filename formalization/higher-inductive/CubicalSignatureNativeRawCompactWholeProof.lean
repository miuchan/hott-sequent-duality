import CubicalSignatureNativeRawMemberProof

namespace NatCubical.Glue.Sections.SignatureNativeRawCompactWholeProof

open SignatureIdentityCompiler (Context)
open BoundSides (CubeSub)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism pathMorphism constantMorphism lift)
open SignatureNativePrefixMemberIdentitySemantics
  (SelectedMember evaluatedProjection evaluatedTotal evaluated members members_at evaluatedIdentity presentation proofLine
    originalIdentity lexicalProjection lexicalProofProjection evaluatedIdentity_family)
open SignatureNativePrefixMemberIdentityPathNames (lexicalMotions)
open SignatureNativePrefixIdentityInputs (identityArity prescribed observed)
open SignatureNativePrefixRelativeIdentityRequests (into whole)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeRawMemberProof (decode_lexical)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)

universe u

noncomputable section
set_option maxHeartbeats 1900000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first last : RawTerm} (code : Meaning host site domain) (motion : Motions code.endpoint)
  (lower : SelectedMember code motion first) (upper : SelectedMember code motion last)
  (line : Morphism site.input (pathShape (evaluatedTotal code motion)))
  (ends : ∀ side, line.thenMap (endpointMorphism (evaluatedTotal code motion) side) = members code motion lower upper side)
  (base : line.thenMap (pathMorphism (evaluatedProjection code motion)) = constantMorphism site.input)

private abbrev over := evaluatedProjection code motion
private abbrev index := Morphism.id site.input
private abbrev faces := members code motion lower upper
private abbrev facesAt := members_at code motion lower upper

private def input : Morphism site.input (identityArity (over code motion) index (faces code motion lower upper)) :=
  lift (prescribed index (faces code motion lower upper)) (observed (over code motion)) (Morphism.id site.input) line fun X => by
    apply Map.equal_of_apply_eq
    intro d probe
    funext coordinate
    cases coordinate with
    | endpoint side => exact (congrArg (fun map => (map.map X).apply probe) (ends side)).symm
    | index => exact (congrArg (fun map => (map.map X).apply probe) base).symm

private abbrev display := presentation (evaluated code motion) index (faces code motion lower upper) (facesAt code motion lower upper)

private abbrev request := (input code motion lower upper line ends base).thenMap
  (into (over code motion) index (faces code motion lower upper) (facesAt code motion lower upper))

/-- Store an arbitrary full relative path as a compact native section
    at its selected endpoints. This operation preserves both axes. -/
def sectionValue : Morphism site.input
    (total (evaluatedIdentity code motion lower upper) (lexicalMotions code motion lower upper)) :=
  (request code motion lower upper line ends base).thenMap (display code motion lower upper).pack

theorem section_index : (sectionValue code motion lower upper line ends base).thenMap
    (projection (evaluatedIdentity code motion lower upper) (lexicalMotions code motion lower upper)) =
    Morphism.id site.input := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d probe
  exact congrArg (fun map => map.apply (((request code motion lower upper line ends base).map X).apply probe))
    ((display code motion lower upper).backward_over X)

/-- The original uncompressed path is recovered at every native model. -/
theorem section_line (X : P.models.Obj) :
    ((sectionValue code motion lower upper line ends base).map X).thenMap
      (proofLine (evaluated code motion) index (faces code motion lower upper) (facesAt code motion lower upper) X) = line.map X := by
  apply Map.equal_of_apply_eq
  intro d probe
  exact congrArg ((whole (over code motion) index (faces code motion lower upper) (facesAt code motion lower upper)).map X).apply
    (((display code motion lower upper).read X).forward_backward (((request code motion lower upper line ends base).map X).apply probe))

variable {source : RawTerm} (lexical : SignatureSurface.MemberAt (originalIdentity code motion lower upper).code)
  (checked : RawTerm.elaborate host scope source = some (.core (.member (originalIdentity code motion lower upper).code lexical)))
  (reads : ∀ (X : P.models.Obj) {d : Nat} (probe : (site.input.space X).At d),
    (lexicalProjection code X).value.apply ((line.map X).apply probe) =
      ((originalIdentity code motion lower upper).proofDecode.apply (lexical.term.name.apply ((site.chart X).apply probe))).2.value)

include reads in
/-- Agreement of the full decoded path identifies the compact native
    section with the original lexical proof at every generalized probe. -/
theorem section_observes (X : P.models.Obj) : (site.chart X).thenMap (observeMember lexical) =
    ((sectionValue code motion lower upper line ends base).map X).thenMap
      (Russell.classifyTotal ((evaluatedIdentity code motion lower upper).family X)).value := by
  apply Map.equal_of_apply_eq
  intro d probe
  let value := ((sectionValue code motion lower upper line ends base).map X).apply probe
  let identity := originalIdentity code motion lower upper
  let project := lexicalProofProjection code motion lower upper X
  let target := lexical.term.name.apply ((site.chart X).apply probe)
  have located := congrArg (fun move => (move.map X).apply probe) (section_index code motion lower upper line ends base)
  have same : project.value.apply value = target := by
    apply identity.proof_decode_injective
    · exact (project.over value).trans ((congrArg (site.chart X).apply located).trans (lexical.atParameter _).symm)
    · exact (decode_lexical code motion lower upper X value).trans
        ((congrArg (lexicalProjection code X).value.apply
          (congrArg (fun map => map.apply probe) (section_line code motion lower upper line ends base X))).trans
          (reads X probe))
  have family := (Russell.decodeFibrant_reindex _ _).trans (evaluatedIdentity_family code motion lower upper X).symm
  have universal := (congrArg project.value.thenMap (classify_decoded identity.code)).symm.trans
    (ambient_universal (Russell.decodeFibrant identity.code) ((evaluatedIdentity code motion lower upper).family X) (site.chart X) family)
  exact (congrArg (Russell.decoded.reindexFamilyMap identity.code).value.apply same.symm).trans
    (congrArg (fun map => map.apply value) universal)

def readProof : ValueRead (lexicalMotions code motion lower upper) host site source :=
  ⟨.core (.member (originalIdentity code motion lower upper).code lexical), checked,
    (originalIdentity code motion lower upper).code, lexical, rfl, sectionValue code motion lower upper line ends base,
    section_observes code motion lower upper line ends base lexical reads⟩

variable (universal : ∀ (X : P.models.Obj) {d : Nat} (probe : (site.input.space X).At d),
    (Russell.classifyTotal (code.endpoint.family X)).value.apply ((line.map X).apply probe) =
      (Russell.decoded.reindexFamilyMap code.code.name).value.apply
        (((originalIdentity code motion lower upper).proofDecode.apply (lexical.term.name.apply ((site.chart X).apply probe))).2.value))

include base universal in
/-- Comparing universal decoded cubes suffices to compare the whole
    named proofs, since the earlier parameter is already fixed. -/
theorem named_read (X : P.models.Obj) {d : Nat} (probe : (site.input.space X).At d) :
    (lexicalProjection code X).value.apply ((line.map X).apply probe) =
      ((originalIdentity code motion lower upper).proofDecode.apply (lexical.term.name.apply ((site.chart X).apply probe))).2.value := by
  let projected := lexicalProjection code X
  let named := ((line.map X).apply probe)
  let decoded := (originalIdentity code motion lower upper).proofDecode.apply (lexical.term.name.apply ((site.chart X).apply probe))
  apply (Russell.decoded.reindexLift code.code.name).ext
  · have forLine := congrArg (fun map => (map.map X).apply probe) base
    have sourceBase : (code.endpoint.family X).family.projection.apply named = (site.input.space X).restrict probe CubeSub.weaken :=
      forLine
    have targetBase : decoded.1 = (site.chart X).apply probe :=
      ((originalIdentity code motion lower upper).proof_decode_parameter _).trans (lexical.atParameter _)
    exact (projected.over named).trans ((congrArg (site.chart X).apply sourceBase).trans
      (((site.chart X).natural probe CubeSub.weaken).symm.trans
        ((congrArg (fun parameter => scope.total.restrict parameter CubeSub.weaken) targetBase).symm.trans decoded.2.atLine.symm)))
  · have classify : projected.value.thenMap (Russell.decoded.reindexFamilyMap code.code.name).value =
        (Russell.classifyTotal (code.endpoint.family X)).value :=
      (congrArg projected.value.thenMap (classify_decoded code.code.name).symm).trans
        (ambient_universal (Russell.decodeFibrant code.code.name) (code.endpoint.family X) (site.chart X)
          (Russell.decodeFibrant_reindex _ _))
    exact (congrArg (fun map => map.apply named) classify).trans (universal X probe)

end
end NatCubical.Glue.Sections.SignatureNativeRawCompactWholeProof
