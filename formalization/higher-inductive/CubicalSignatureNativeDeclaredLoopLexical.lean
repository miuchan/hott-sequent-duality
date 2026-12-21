import CubicalSignatureNativeDeclaredLoopRead
import CubicalSignatureNativeRawMemberProof
import CubicalSignatureNativeTorusLoopProjection

namespace NatCubical.Glue.Sections.SignatureNativeDeclaredLoopLexical

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativePrefixGuardedEndpoints (Model)
open SignatureNativePrefixMemberIdentitySemantics
  (SelectedMember meaning meaning_endpoint evaluatedIdentity originalIdentity evaluatedProofLine lexicalProjection lexicalProofProjection)
open SignatureNativePrefixMemberIdentityPathNames (meaningPaths)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureNativeDeclaredLoopRead (whole)
open SignatureNativeRawMemberProof (decode_lexical)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {host : Host.{u}} {site : Site P.paths scope}
  {written point : RawTerm} (code : Meaning host site written) (motion : Motions code.endpoint)
  (atPoint : SelectedMember code motion point) {naming : Naming code.endpoint motion}
  {boundary : Boundary (meaning code motion atPoint atPoint) (meaningPaths code motion atPoint atPoint naming).1}
  (X : Model boundary.rule)

private abbrev formedCode := meaning code motion atPoint atPoint
private abbrev evaluated := evaluatedIdentity code motion atPoint atPoint
private abbrev identity := originalIdentity code motion atPoint atPoint

private theorem chosen_identity :
    (evaluated code motion atPoint).family X.old = (formedCode code motion atPoint).endpoint.family X.old :=
  congrArg (fun entry : Endpoint site.input => entry.family X.old) (meaning_endpoint code motion atPoint atPoint).symm

private abbrev choose := X.value.thenMap (readSame (chosen_identity code motion atPoint X))

private theorem retag_projection {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (readSame same).thenMap F.family.projection = G.family.projection := by
  cases same
  rfl

private theorem retag_classify {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (readSame same).thenMap (Russell.classifyTotal F).value = (Russell.classifyTotal G).value := by
  cases same
  rfl

/-- The actual installed operation interpreted in the original lexical
    proof decoder of its checked identity code. -/
def name :=
  (choose code motion atPoint X).thenMap (lexicalProofProjection code motion atPoint atPoint X.old).value

theorem name_over {d : Nat} (entry : (site.input.space X.old).At d) :
    ((name code motion atPoint X).apply entry).1 = (site.chart X.old).apply entry :=
  ((lexicalProofProjection code motion atPoint atPoint X.old).over _).trans
    (congrArg (site.chart X.old).apply
      ((congrArg (fun map => map.apply (X.value.apply entry)) (retag_projection (chosen_identity code motion atPoint X))).trans
        (congrArg (fun map => map.apply entry) X.over)))

/-- The lexical proof reads the whole native declared path. -/
theorem name_whole {d : Nat} (entry : (site.input.space X.old).At d) :
    ((identity code motion atPoint).proofDecode.apply ((name code motion atPoint X).apply entry)).2.value =
      (lexicalProjection code X.old).value.apply ((whole code motion atPoint X).apply entry) :=
  decode_lexical code motion atPoint atPoint X.old ((choose code motion atPoint X).apply entry)

theorem name_payload :
    (name code motion atPoint X).thenMap (Russell.decoded.reindexFamilyMap (identity code motion atPoint).code).value =
      X.value.thenMap (Russell.classifyTotal ((formedCode code motion atPoint).endpoint.family X.old)).value := by
  let old := Russell.decodeFibrant (identity code motion atPoint).code
  let next := (evaluated code motion atPoint).family X.old
  let chart := site.chart X.old
  let lift := lexicalProofProjection code motion atPoint atPoint X.old
  have exactFamily : old.reindex chart = next :=
    (Russell.decodeFibrant_reindex _ _).trans
      (SignatureNativePrefixMemberIdentitySemantics.evaluatedIdentity_family code motion atPoint atPoint X.old).symm
  have compare : lift.value.thenMap (Russell.classifyTotal old).value = (Russell.classifyTotal next).value :=
    ambient_universal old next chart exactFamily
  exact (congrArg (name code motion atPoint X).thenMap (classify_decoded (identity code motion atPoint).code).symm).trans
    ((congrArg (choose code motion atPoint X).thenMap compare).trans
      (congrArg X.value.thenMap (retag_classify (chosen_identity code motion atPoint X))))

open SignatureSurface (MemberAt)
open SignatureSurface.Binding (memberMeaning)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureNativeTorusLoopProjection (whole_agrees)

variable {localCode : Map (site.input.space X.old) russellUniverse.{u}} (localPoint : MemberAt localCode)
  (compatible : MemberChart (site.chart X.old) atPoint.member localPoint)
  (proof : MemberAt (memberMeaning localPoint localPoint).code)
  (payload : observeMember proof = X.value.thenMap
    (Russell.classifyTotal ((formedCode code motion atPoint).endpoint.family X.old)).value)

/-- When a later lexical proof has the same universal observation as
    the actual installed operation, their whole loop readings agree
    along the earlier displayed chart. -/
abbrev whole_of_observation :=
  whole_agrees (site.chart X.old) atPoint.member localPoint compatible (code.endpoint.family X.old)
    (Russell.decodeFibrant_reindex _ _) (name code motion atPoint X)
    (fun entry => name_over code motion atPoint X entry)
    (whole code motion atPoint X) (SignatureNativeDeclaredLoopRead.whole_projects code motion atPoint X)
    (fun entry => name_whole code motion atPoint X entry)
    proof (payload.trans (name_payload code motion atPoint X).symm)

end
end NatCubical.Glue.Sections.SignatureNativeDeclaredLoopLexical
