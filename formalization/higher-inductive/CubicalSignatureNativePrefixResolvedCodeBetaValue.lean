import CubicalSignatureNativePrefixMovingCodeBeta
import CubicalSignatureNativeMovingCodeBetaLocalization
import CubicalSignatureNativeResolutionLocalization

namespace NatCubical.Glue.Sections.SignatureNativePrefixResolvedCodeBetaValue

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context Binder)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pullback left right square pathShape endpointMorphism constantMorphism)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center arity opened refl chart chart_reflexivity)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (total projection Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixRawCodeElimination (Computation)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof reindex)
open SignatureNativePrefixMemberIdentitySemantics (evaluated family line presentation proofLine)
open SignatureNativePrefixDisplayPresentation.Presentation (pack)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {start motive method : RawTerm}

/-- The original raw beta check and the actual interpreted proper operands
    determine a relative filler request. -/
structure Request (host : Host.{u}) (site : Site P.paths scope) (start motive method : RawTerm) where
  accepted : Computation host scope start motive method
  universeShape : Universe P
  center : Center host site universeShape start accepted.point
  meaning : Meaning host (opened center) motive
  motion : Motions meaning.endpoint
  methodRead : ValueRead motion host site method
  atRefl : methodRead.index = refl center

variable (request : Request (P := P) host site start motive method)

private abbrev over := projection request.meaning.endpoint request.motion
private abbrev nativeMotive := total request.meaning.endpoint request.motion

abbrev input := SignatureNativePrefixMovingCodeBeta.input request.accepted request.center request.meaning
  request.motion request.methodRead request.atRefl

abbrev argument := SignatureNativePrefixMovingCodeBeta.forget request.accepted request.center request.meaning
  request.motion request.methodRead request.atRefl

abbrev whole := SignatureNativePrefixMovingCodeBeta.whole request.accepted request.center request.meaning
  request.motion request.methodRead request.atRefl

abbrev index := SignatureNativePrefixResolvedBeta.index (over request) (refl request.center)
  request.methodRead.native request.atRefl

abbrev ends := SignatureNativePrefixResolvedBeta.ends (over request) (refl request.center)
  request.methodRead.native request.atRefl

theorem ends_at (side : Bool) : (ends request side).thenMap (over request) = index request :=
  SignatureNativePrefixResolvedBeta.ends_over _ _ _ _ side

theorem whole_at (side : Bool) : (whole request).thenMap (endpointMorphism (nativeMotive request) side) = ends request side :=
  SignatureNativePrefixResolvedBeta.wholeBeta_face _ _ _ _ side

/-- The all-filler projection is a resolution in the full evaluated
    arity category. Its lifts use the actual interpreted motive Kan. -/
def resolution : Resolution site.input where
  arity := input request
  toArgument := argument request
  uniform X := SignatureNativePrefixResolvedBeta.oldArgumentUniform (over request) (refl request.center)
    request.methodRead.native request.atRefl X (request.meaning.endpoint.family X).kan

/-- The dependent compact identity display remembers each fill's own
    elimination as its first endpoint, and the original method as its second. -/
abbrev result := presentation (evaluated request.meaning request.motion) (index request) (ends request) (ends_at request)

private abbrev bareProof := SignatureNativePrefixResolvedBeta.beta (over request) (refl request.center)
  request.methodRead.native request.atRefl

private def identityName := (bareProof request).thenMap
  (SignatureNativePrefixRelativeIdentityRequests.into (over request) (index request) (ends request) (ends_at request))

/-- The complete proof is a strict compact member on the marked input.
    No choice of filler on the original argument is required. -/
def value : Morphism (input request) (result request).packed :=
  (identityName request).thenMap (result request).pack

theorem value_at :
    (value request).thenMap (projection (result request).endpoint (result request).motions) =
      Morphism.id (input request) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun map => map.apply ((identityName request).map X |>.apply point))
    ((result request).backward_over X)

theorem value_whole (X : P.models.Obj) :
    ((value request).map X).thenMap
      (proofLine (evaluated request.meaning request.motion) (index request) (ends request) (ends_at request) X) =
      (whole request).map X := by
  apply Map.equal_of_apply_eq
  intro d point
  let name := ((identityName request).map X).apply point
  have reads := (result request).read X |>.forward_backward name
  exact congrArg (fun value => value.val.2) reads

/-- Later requests may inspect the entire dependent compact value: they
    are pulled back along this strict right leg of the marked roof. -/
def roof : Roof site.input (result request).packed :=
  ⟨resolution request, value request⟩

theorem compose_next {D : Shape P.paths} (next : Roof (result request).packed D) :
    ((roof request).compose next).localizedMap =
      (SignatureNativeResolutionLocalization.localized P.paths).thenDo (roof request).localizedMap next.localizedMap :=
  (roof request).localized_compose next

section OriginalRestriction

variable {D : Shape P.paths} (sub : Morphism D site.input)

/-- The original arity map changes the marked choice, before any filler
    or dependent compact value is evaluated. -/
abbrev onInput := reindex (resolution request) sub

abbrev retained := right sub (argument request)

def restrictedRoof : Roof D (result request).packed :=
  ⟨onInput request sub, (retained request sub).thenMap (value request)⟩

theorem restricted_value_at :
    (restrictedRoof request sub).read.thenMap (projection (result request).endpoint (result request).motions) =
      retained request sub := by
  exact congrArg (retained request sub).thenMap (value_at request)

theorem restricted_whole (X : P.models.Obj) :
    ((restrictedRoof request sub).read.map X).thenMap
      (proofLine (evaluated request.meaning request.motion) (index request) (ends request) (ends_at request) X) =
      ((retained request sub).map X).thenMap ((whole request).map X) :=
  congrArg ((retained request sub).map X).thenMap (value_whole request X)

open SignatureNativePrefixDecodedMemberSites (pulledTotal pulledProjection includeTotal liftValue liftValue_over liftValue_reads)

/-- Pull back the compact result display itself along the retained
    filler, so dependent continuations see a member on the new arity. -/
abbrev resultOn := pulledTotal (result request).endpoint (result request).motions (retained request sub)

private theorem restricted_fits :
    (restrictedRoof request sub).read.thenMap (projection (result request).endpoint (result request).motions) =
      (Morphism.id (onInput request sub).arity).thenMap (retained request sub) :=
  restricted_value_at request sub

def valueOn : Morphism (onInput request sub).arity (resultOn request sub) :=
  liftValue (result request).endpoint (result request).motions (retained request sub)
    (Morphism.id (onInput request sub).arity) (restrictedRoof request sub).read (restricted_fits request sub)

theorem valueOn_at : (valueOn request sub).thenMap
    (pulledProjection (result request).endpoint (result request).motions (retained request sub)) =
      Morphism.id (onInput request sub).arity :=
  liftValue_over _ _ _ _ _ _

theorem valueOn_reads : (valueOn request sub).thenMap
    (includeTotal (result request).endpoint (result request).motions (retained request sub)) =
      (restrictedRoof request sub).read :=
  liftValue_reads _ _ _ _ _ _

def compactRoofOn : Roof D (resultOn request sub) :=
  ⟨onInput request sub, valueOn request sub⟩

end OriginalRestriction

section Guard

open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativePrefixRuleCompilation (guardInclusion)

variable (guard : Guard scope.base)

abbrev onGuard := compactRoofOn request (guardInclusion site.input site.parameter guard)

/-- A guarded dependent request can inspect the compact beta proof, and
    its pullback composes in the actual localization of evaluated arities. -/
theorem guard_compose {D : Shape P.paths} (next : Roof
    (resultOn request (guardInclusion site.input site.parameter guard)) D) :
    ((onGuard request guard).compose next).localizedMap =
      (SignatureNativeResolutionLocalization.localized P.paths).thenDo
        (onGuard request guard).localizedMap next.localizedMap :=
  (onGuard request guard).localized_compose next

end Guard

section Kernel

open SignatureNativePrefixMovingCodeBeta (atModel atModel_over readMotive chosen_lexical_whole chosen_family)
open SignatureKaposiKovacsDisplayedPathOverChange (reindex_fibrant encoded_reindex_coordinates)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)

variable (X : P.models.Obj)

/-- Expanding the compact section gives exactly the whole right read of
    the small marked roof, at the same original all-filler cube. -/
theorem small_roof_reads
    (point : ((input request).space X).At d) :
    (proofLine (evaluated request.meaning request.motion) (index request) (ends request) (ends_at request) X).apply
        (((value request).map X).apply point) =
      (SignatureNativeLinePathSpans.trajectory
        (SignatureNativeMovingCodeBetaLocalization.line request.accepted request.center X)
        (request.meaning.endpoint.family X)).apply
        ((SignatureNativeMovingCodeBetaLocalization.right request.accepted request.center request.meaning
          request.motion request.methodRead request.atRefl X).value.apply
          ((SignatureNativeMovingCodeBetaLocalization.smallName request.accepted request.center request.meaning
            request.motion request.methodRead request.atRefl X).apply point)) :=
  (congrArg (fun map => map.apply point) (value_whole request X)).trans
    (SignatureNativeMovingCodeBetaLocalization.right_reads request.accepted request.center request.meaning
      request.motion request.methodRead request.atRefl X point).symm

abbrev selected := atModel request.accepted request.center request.meaning request.motion request.methodRead request.atRefl X
private abbrev data := request.accepted.based.data
private abbrev fibre := request.meaning.endpoint.family X
private abbrev oldLine := (data request).decoded.motive.betaLine
private abbrev resolvedLine := line (evaluated request.meaning request.motion) (index request) (ends request) (ends_at request) X
private abbrev selectedLine := (resolvedLine request X).precompose (selected request X)
private abbrev sourceFamily := SmallDisplayedPaths.fibrant (fibre request X) (selectedLine request X)

private theorem selected_index {d : Nat} (point : (site.input.space X).At d) :
    ((index request).map X).apply ((selected request X).apply point) = ((refl request.center).map X).apply point :=
  congrArg ((refl request.center).map X).apply
    (congrArg (fun map => map.apply point)
      (atModel_over request.accepted request.center request.meaning request.motion request.methodRead request.atRefl X))

private theorem lexical_parameter {d : Nat} (point : (site.input.space X).At d) :
    (chart request.center X).apply ((selectedLine request X).line point) =
      (oldLine request).line ((site.chart X).apply point) := by
  refine ((chart request.center X).natural (((index request).map X).apply ((selected request X).apply point))
    CubeSub.weaken).symm.trans ?_
  exact congrArg (fun value => (Binder.codes request.accepted.point.name).scope.restrict value CubeSub.weaken)
    ((congrArg (chart request.center X).apply (selected_index request X point)).trans
      (congrArg (fun map => map.apply point) (chart_reflexivity request.center X)))

private theorem lexical_ends {d : Nat} (point : (site.input.space X).At d) (side : Bool) :
    (readMotive request.accepted request.center request.meaning X).value.apply
      (((selectedLine request X).endpoint side).apply point) =
      ((oldLine request).endpoint side).apply ((site.chart X).apply point) := by
  let argument := (selected request X).apply point
  let cube := ((whole request).map X).apply argument
  let read := readMotive request.accepted request.center request.meaning X
  have endRead := congrArg (fun map => (map.map X).apply argument) (whole_at request side)
  change read.value.apply (((ends request side).map X).apply argument) = _
  refine (congrArg read.value.apply endRead.symm).trans ?_
  refine (read.value.natural cube (CubeSub.close side)).symm.trans ?_
  refine (congrArg (fun value => (data request).family.family.total.restrict value (CubeSub.close side))
    (chosen_lexical_whole request.accepted request.center request.meaning request.motion request.methodRead request.atRefl X point)).trans ?_
  cases side
  · exact ((data request).computation_ends ((site.chart X).apply point)).1
  · exact ((data request).computation_ends ((site.chart X).apply point)).2

private theorem chosen_compact :
    (data request).betaFamily.reindex (site.chart X) = sourceFamily request X :=
  reindex_fibrant (data request).family (fibre request X) (oldLine request) (selectedLine request X)
    (site.chart X) (chart request.center X) (chosen_family request.accepted request.center request.meaning X)
    (lexical_parameter request X) (lexical_ends request X)

private theorem precompose_compact :
    ((result request).family X).reindex (selected request X) = sourceFamily request X :=
  StrictSmallDisplayedPaths.precompose_fibrant _ _ _

/-- On the original kernel choice at any model, the dependent compact
    family is the exact pullback of the actual emitted beta code. -/
theorem kernel_family :
    ((result request).family X).reindex (selected request X) =
      (Russell.decodeFibrant request.accepted.code).reindex (site.chart X) :=
  (precompose_compact request X).trans ((chosen_compact request X).symm.trans
    (congrArg (fun family => family.reindex (site.chart X)) (data request).betaCode_decodes.symm))

private theorem compact_fits {d : Nat} (point : (site.input.space X).At d) :
    ((result request).family X).family.projection.apply (((value request).map X).apply ((selected request X).apply point)) =
      (selected request X).apply point :=
  congrArg (fun map => (map.map X).apply ((selected request X).apply point)) (value_at request)

private abbrev chosenBack := ((result request).family X).family.realizedMap (selected request X)
  (congrArg Fibrant.family (precompose_compact request X))

/-- Name the actual compact section over the rewritten base chart at
    the originally selected kernel witness. -/
def selectedValue : Map (site.input.space X) (sourceFamily request X).family.total :=
  liftMap (((result request).family X).family.realizedLift (selected request X)
      (congrArg Fibrant.family (precompose_compact request X)))
    (Map.identityMap _) ((selected request X).thenMap ((value request).map X)) (compact_fits request X)

private theorem selected_value_back {d : Nat} (point : (site.input.space X).At d) :
    (chosenBack request X).value.apply ((selectedValue request X).apply point) =
      ((value request).map X).apply ((selected request X).apply point) :=
  (((result request).family X).family.realizedLift (selected request X)
    (congrArg Fibrant.family (precompose_compact request X))).lift_value
      point (((value request).map X).apply ((selected request X).apply point)) (compact_fits request X point)

private theorem selected_value_at {d : Nat} (point : (site.input.space X).At d) :
    ((selectedValue request X).apply point).1 = point :=
  (((result request).family X).family.realizedLift (selected request X)
    (congrArg Fibrant.family (precompose_compact request X))).lift_parameter
      point (((value request).map X).apply ((selected request X).apply point)) (compact_fits request X point)

private theorem ambientIdentity {d : Nat} (point : (fibre request X).family.total.At d) :
    ((fibre request X).family.realizedMap (Map.identityMap _) (fibre request X).family.reindex_identity).value.apply point = point :=
  Sigma.ext (((fibre request X).family.realizedMap (Map.identityMap _) (fibre request X).family.reindex_identity).over point)
    ((fibre request X).family.realizedMap_value (Map.identityMap _) (fibre request X).family.reindex_identity point)

private theorem selected_cube {d : Nat} (point : (site.input.space X).At d) :
    ((SmallDisplayedPaths.encodeMap (fibre request X) (selectedLine request X)).apply
      ((selectedValue request X).apply point)).2.value =
      ((whole request).map X).apply ((selected request X).apply point) := by
  let next := (selectedValue request X).apply point
  have read := encoded_reindex_coordinates (fibre request X) (fibre request X) (resolvedLine request X) (selectedLine request X)
    (selected request X) (Map.identityMap _) (fibre request X).reindex_identity (fun _ => rfl)
    (fun point side => ambientIdentity request X (((selectedLine request X).endpoint side).apply point)) next
  have identity := (ambientIdentity request X
    (((SmallDisplayedPaths.encodeMap (fibre request X) (selectedLine request X)).apply next).2.value))
  have packed := (read.trans identity).symm.trans
    (congrArg (fun value =>
      ((SmallDisplayedPaths.encodeMap (fibre request X) (resolvedLine request X)).apply value).2.value)
      (selected_value_back request X point))
  exact packed.trans (congrArg (fun map => map.apply ((selected request X).apply point)) (value_whole request X))

private abbrev lexicalMap := (data request).betaFamily.family.realizedMap (site.chart X)
  (congrArg Fibrant.family (chosen_compact request X))

/-- The actual compact member in the all-filler model projects to the
    original raw beta term on its chosen filler, including the whole path. -/
theorem kernel_value : (selectedValue request X).thenMap (lexicalMap request X).value =
    (site.chart X).thenMap (data request).computation := by
  apply Map.equal_of_apply_eq
  intro d point
  let native := (selectedValue request X).apply point
  let project := lexicalMap request X
  let actual := project.value.apply native
  let expected := (data request).computation.apply ((site.chart X).apply point)
  let encode := SmallDisplayedPaths.encodeMap (data request).family (oldLine request)
  let decode := SmallDisplayedPaths.decodeMap (data request).family (oldLine request)
  have base : actual.1 = expected.1 :=
    (project.over native).trans (congrArg (site.chart X).apply (selected_value_at request X point))
  have coord := (encoded_reindex_coordinates (data request).family (fibre request X) (oldLine request) (selectedLine request X)
    (site.chart X) (chart request.center X) (chosen_family request.accepted request.center request.meaning X)
    (lexical_parameter request X) (lexical_ends request X) native).trans
      ((congrArg (readMotive request.accepted request.center request.meaning X).value.apply
        (selected_cube request X point)).trans
        (chosen_lexical_whole request.accepted request.center request.meaning request.motion request.methodRead request.atRefl X point))
  have encoded : encode.apply actual = encode.apply expected :=
    Sigma.ext base (PathLine.Member.heq_value base coord)
  have roundTrip (proof : (data request).betaFamily.family.total.At d) : decode.apply (encode.apply proof) = proof :=
    Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.decode_encode proof.2))
  exact (roundTrip actual).symm.trans ((congrArg decode.apply encoded).trans (roundTrip expected))

open SignatureLexicalChartReindex (observeMember)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureSurface (SectionAt)

private theorem transported_observation {A : Context.{u}} {code : Map A russellUniverse.{u}} {type : Fibrant.{u+1,u} A}
    (same : Russell.decodeFibrant code = type) (member : SectionAt type) :
    observeMember (cast (congrArg SectionAt same.symm) member) =
      member.term.name.thenMap (Russell.classifyTotal type).value := by
  cases same
  exact congrArg member.term.name.thenMap (classify_decoded code).symm

theorem kernel_observation :
    (selected request X).thenMap (((value request).map X).thenMap (Russell.classifyTotal ((result request).family X)).value) =
      (site.chart X).thenMap (observeMember request.accepted.member) := by
  have readBack : (selectedValue request X).thenMap (chosenBack request X).value =
      (selected request X).thenMap ((value request).map X) :=
    Map.equal_of_apply_eq fun point => selected_value_back request X point
  have original := transported_observation (data request).betaCode_decodes
    (⟨⟨(data request).computation, .computation (data request) request.accepted.based.body request.accepted.based.converted⟩,
      (data request).computation_at⟩ : SectionAt (data request).betaFamily)
  exact (congrArg (fun map => map.thenMap (Russell.classifyTotal ((result request).family X)).value) readBack.symm).trans
    ((congrArg (selectedValue request X).thenMap
      (ambient_universal ((result request).family X) (sourceFamily request X) (selected request X)
        (precompose_compact request X))).trans
      ((congrArg (selectedValue request X).thenMap
        (ambient_universal (data request).betaFamily (sourceFamily request X) (site.chart X)
          (chosen_compact request X)).symm).trans
        ((congrArg (fun map => map.thenMap (Russell.classifyTotal (data request).betaFamily).value)
          (kernel_value request X)).trans (congrArg (site.chart X).thenMap original.symm))))

section Recheck

open SignatureNativePrefixDecodedMemberSites (lifted_name)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativePrefixResolutionDescent (Guard)

variable {A : Shape P.paths} (sub : Morphism A site.input)

/-- Retain the original kernel's chosen filler over the actual restricted
    argument. No new choice of composition is made after opening a face. -/
def selectedOn : Map (A.space X) ((onInput request sub).arity.space X) where
  apply point := ⟨(point, (selected request X).apply ((sub.map X).apply point)),
    congrArg (fun map => map.apply ((sub.map X).apply point))
      (atModel_over request.accepted request.center request.meaning request.motion request.methodRead request.atRefl X)⟩
  natural point move := Subtype.ext (Prod.ext rfl
    (((selected request X).natural ((sub.map X).apply point) move).trans
      (congrArg (selected request X).apply ((sub.map X).natural point move))))

theorem selectedOn_retains :
    (selectedOn request X sub).thenMap ((retained request sub).map X) = (sub.map X).thenMap (selected request X) :=
  rfl

private abbrev localEndpoint :=
  SignatureNativePrefixCodeLineEndpointSubstitution.reindex (result request).endpoint (retained request sub)

/-- Even after restriction, the actual compact family of the resolved
    member decodes to the originally emitted code pulled to the new base. -/
theorem kernel_family_on :
    ((localEndpoint request sub).family X).reindex (selectedOn request X sub) =
      (Russell.decodeFibrant request.accepted.code).reindex ((sub.map X).thenMap (site.chart X)) :=
  (((result request).family X).reindex_compose ((retained request sub).map X) (selectedOn request X sub)).trans
    ((((result request).family X).reindex_compose (selected request X) (sub.map X)).symm.trans
      ((congrArg (fun family => family.reindex (sub.map X)) (kernel_family request X)).trans
        ((Russell.decodeFibrant request.accepted.code).reindex_compose (site.chart X) (sub.map X))))

/-- The typed compact section on the dependent base change has exactly
    the original erased host member as its complete observation. -/
theorem kernel_value_on :
    (selectedOn request X sub).thenMap (((valueOn request sub).map X).thenMap
        (Russell.classifyTotal ((localEndpoint request sub).family X)).value) =
      ((sub.map X).thenMap (site.chart X)).thenMap (observeMember request.accepted.member) := by
  have carried := lifted_name (result request).endpoint (result request).motions (retained request sub)
    (Morphism.id (onInput request sub).arity) (restrictedRoof request sub).read (restricted_fits request sub) X
  exact (congrArg (selectedOn request X sub).thenMap carried).trans
    (congrArg (sub.map X).thenMap (kernel_observation request X))

theorem kernel_onGuard (guard : Guard scope.base) :
    (selectedOn request X (guardInclusion site.input site.parameter guard)).thenMap
      (((onGuard request guard).read.map X).thenMap (Russell.classifyTotal
        ((localEndpoint request (guardInclusion site.input site.parameter guard)).family X)).value) =
    (((guardInclusion site.input site.parameter guard).map X).thenMap (site.chart X)).thenMap
      (observeMember request.accepted.member) :=
  kernel_value_on request X (guardInclusion site.input site.parameter guard)

end Recheck
end Kernel

end
end NatCubical.Glue.Sections.SignatureNativePrefixResolvedCodeBetaValue
