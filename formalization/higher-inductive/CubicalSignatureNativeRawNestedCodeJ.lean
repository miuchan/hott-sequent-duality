import CubicalSignatureNativeResolvedCodeJMember
import CubicalSignatureNativeDependentCodeJResolution
import CubicalSignatureNativeNestedCodeJLexicalReplay

namespace NatCubical.Glue.Sections.SignatureNativeRawNestedCodeJ

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixBasedCodeMotiveSite (refl)
open SignatureNativePrefixEndpointTotals (projection total)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (includeTotal includeTotal_over)
open SignatureNativeRawLocalizedCodeJPreparation (methodDisplay methodMotion)
open SignatureNativeResolvedCodeJMember (ResolvedMember ProofMotive MotiveSearch ofBackend)
open SignatureNativeCommonArgumentSpine (rechart rechart_section rechart_observes)
open SignatureNativeDependentCodeJResolution (Prepared)
open SignatureNativeNestedCodeJLexicalReplay (selectedMethod)
open SignatureNativeRawLocalizedCodeJPositive (Backend)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixRawCodeElimination (jCode jMember jErased)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {start motive method reached proof : RawTerm} {found : Elimination host scope start motive method reached proof}
  (outer : ProofMotive (site := site) found) (inner : ResolvedMember host site method)

private abbrev body := outer.body.read.tree.evaluate
private abbrev motion := outer.body.read.tree.motions outer.body.read.leaves
private abbrev atRefl := methodDisplay found outer.center (body outer)
private abbrev atReflMotion := methodMotion found outer.center (body outer) (motion outer)
private abbrev earlier := inner.chosen.resolution.toArgument
private abbrev pulled := reindex (atRefl outer) (earlier inner)
private abbrev pulledMotion := reindexMotions (atRefl outer) (earlier inner) (atReflMotion outer)

variable {value : Morphism inner.chosen.resolution.arity (total (pulled outer inner) (pulledMotion outer inner))}
  (aligned : rechart (earlier inner) inner.payload (pulled outer inner) (pulledMotion outer inner) = some value)

private abbrev ontoMethod := includeTotal (atRefl outer) (atReflMotion outer) (earlier inner)
private abbrev intoMotive := includeTotal (body outer).endpoint (motion outer) (refl outer.center)
private abbrev cap := (value.thenMap (ontoMethod outer inner)).thenMap (intoMotive outer)

include aligned in
private theorem cap_over :
    (cap outer inner (value := value)).thenMap (projection (body outer).endpoint (motion outer)) =
      (earlier inner).thenMap (refl outer.center) := by
  have earlierIndex :
      (value.thenMap (ontoMethod outer inner)).thenMap (projection (atRefl outer) (atReflMotion outer)) =
        earlier inner :=
    (congrArg value.thenMap (includeTotal_over (atRefl outer) (atReflMotion outer) (earlier inner))).trans
      (congrArg (fun map => map.thenMap (earlier inner)) (rechart_section _ inner.payload aligned))
  exact (congrArg (value.thenMap (ontoMethod outer inner)).thenMap
    (includeTotal_over (body outer).endpoint (motion outer) (refl outer.center))).trans
      (congrArg (fun map => map.thenMap (refl outer.center)) earlierIndex)

private theorem cap_classifies (X : P.models.Obj) :
    ((cap outer inner (value := value)).map X).thenMap (Russell.classifyTotal ((body outer).endpoint.family X)).value =
      (value.map X).thenMap (Russell.classifyTotal ((pulled outer inner).family X)).value := by
  have afterReflexivity :
      ((intoMotive outer).map X).thenMap (Russell.classifyTotal ((body outer).endpoint.family X)).value =
        (Russell.classifyTotal ((atRefl outer).family X)).value :=
    ambient_universal _ _ _ rfl
  have afterArgument :
      ((ontoMethod outer inner).map X).thenMap (Russell.classifyTotal ((atRefl outer).family X)).value =
        (Russell.classifyTotal ((pulled outer inner).family X)).value :=
    ambient_universal _ _ _ rfl
  exact (congrArg (fun map => (value.map X).thenMap (((ontoMethod outer inner).map X).thenMap map))
    afterReflexivity).trans (congrArg (value.map X).thenMap afterArgument)

include aligned in
private theorem cap_observes (X : P.models.Obj) :
    ((inner.chosen.select X).thenMap ((cap outer inner (value := value)).map X)).thenMap
      (Russell.classifyTotal ((body outer).endpoint.family X)).value =
    (site.chart X).thenMap (found.fixed.premises.data.method.thenMap
      (SignatureBasedSourceReindex.universeRead found.fixed.premises.data.code)) :=
  (congrArg (inner.chosen.select X).thenMap (cap_classifies outer inner X)).trans
    ((congrArg (inner.chosen.select X).thenMap (rechart_observes _ inner.payload aligned X)).trans
      ((inner.observations X).trans (congrArg (site.chart X).thenMap
        (selectedMethod found.fixed.premises inner.checked).observes)))

private def dependent (prepared : Prepared inner.chosen found outer.center (body outer) (motion outer)) :
    ResolvedMember host site (.codeJ start motive method reached proof) where
  chosen := prepared.selection
  payload := ⟨prepared.resultDisplay, prepared.resultMotion, prepared.roof.read, prepared.roof_over⟩
  code := jCode found
  member := jMember found
  checked := Option.bind_eq_some_iff.mpr ⟨found.output, found.checks, jErased found⟩
  names := prepared.result_names
  observations := prepared.selected_observes

/-- Lift the full earlier method into the actual outer reflexivity
    display, then prepare the later filler over that authenticated cap. -/
def prepare : Option (Prepared inner.chosen found outer.center (body outer) (motion outer)) :=
  (rechart (earlier inner) inner.payload (pulled outer inner) (pulledMotion outer inner)).attach.map fun chosen =>
    Prepared.ofObservation outer.path (cap outer inner (value := chosen.val)) (cap_over outer inner chosen.property)
      (cap_observes outer inner chosen.property) outer.body.matching

theorem prepare_available (checked : rechart (earlier inner) inner.payload (pulled outer inner)
    (pulledMotion outer inner) = some value) : (prepare outer inner).isSome := by
  unfold prepare
  rw [Option.attach_eq_some _ ⟨value, checked⟩, Option.map_some]
  rfl

def resolve : Option (ResolvedMember host site (.codeJ start motive method reached proof)) :=
  (prepare outer inner).map (dependent outer inner)

abbrev StrictReader (host : Host.{u}) (site : Site P.paths scope) :=
  ∀ {start motive method reached proof : RawTerm} (found : Elimination host scope start motive method reached proof),
    Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint)

/-- Recurse on the written method. When the method itself needs a
    resolution, the outer filler is computed over that whole resolution. -/
def read (strict : StrictReader host site) (motives : MotiveSearch host site) :
    (source : RawTerm) → Option (ResolvedMember host site source)
  | .codeJ start motive method reached proof =>
    (readCodeJ host scope start motive method reached proof).bind fun found =>
      ((strict found).map fun ready => ofBackend found ready.1 ready.2).orElse fun _ =>
        (read strict motives method).bind fun earlier =>
          motives found fun outer => resolve outer earlier
  | _ => none
termination_by structural source => source

end
end NatCubical.Glue.Sections.SignatureNativeRawNestedCodeJ
