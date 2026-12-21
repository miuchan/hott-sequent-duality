import CubicalSignatureNativeInstalledDecodedSpines
import CubicalSignatureNativePositiveOpeningTransport

namespace NatCubical.Glue.Sections.SignatureNativePositiveRelativeFresh

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Positive)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint binder prior ends typed sourceType decoded_agrees proofAtSite)
open SignatureNativePrefixExpressions (Morphism totals)
open SignatureNativePrefixArityLimits (pathShape)
open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixIdentityDisplays (family literalIso reads_projection)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (liftValue liftValue_over liftValue_reads lifted_name includeTotal)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeInstalledDecodedSpines (ResultName)
open SignatureNativePrefixRetainedApplications
  (decodedVariable decodedVariableCode decoded_variable_reads decoded_variable_observed)
open SignatureLexicalChartReindex (observeMember)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureKaposiKovacsRawRenaming (term)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {written first last : RawTerm}
  (read : CodeRead host site written) (lower : Endpoint read first) (upper : Endpoint read last)

abbrev opened := binder read lower upper

private abbrev code := sourceType read lower upper

private abbrev sourceDisplay := Russell.decodeFibrant (code read lower upper).name

private abbrev nativeIso (X : P.models.Obj) :=
  literalIso X read.index (ends read lower upper) (typed read lower upper X)

/-- The original relative arity presents the small path family over the
    earlier arguments. Its strict arrows and motions retain whole lines. -/
def display : Presentation (prior read lower upper) where
  family X := family X read.index (ends read lower upper) (typed read lower upper X)
  read X := (nativeIso read lower upper X).symm
  over X := by
    apply Map.equal_of_apply_eq
    intro d point
    let iso := nativeIso read lower upper X
    have forward := reads_projection X read.index (ends read lower upper) (typed read lower upper X)
    exact (congrArg (fun map => map.apply (iso.backward.apply point)) forward).symm.trans
      (congrArg (family X read.index (ends read lower upper) (typed read lower upper X)).family.projection.apply
        (iso.forward_backward point))

abbrev openedEndpoint := reindex (display read lower upper).endpoint (prior read lower upper)

abbrev openedMotion :=
  reindexMotions (display read lower upper).endpoint (prior read lower upper) (display read lower upper).motions

private theorem pack_over : (display read lower upper).pack.thenMap
    (projection (display read lower upper).endpoint (display read lower upper).motions) =
    (Morphism.id _).thenMap (prior read lower upper) :=
  Morphism.ext (funext fun X => (display read lower upper).backward_over X)

/-- The fresh proof is the entire point of the relative arity, lifted
    into its path family over the original parameters. -/
def sectionValue : Morphism (opened read lower upper).input
    (total (openedEndpoint read lower upper) (openedMotion read lower upper)) :=
  liftValue (display read lower upper).endpoint (display read lower upper).motions (prior read lower upper)
    (Morphism.id _) (display read lower upper).pack (pack_over read lower upper)

theorem section_index : (sectionValue read lower upper).thenMap
    (projection (openedEndpoint read lower upper) (openedMotion read lower upper)) = Morphism.id _ :=
  liftValue_over (display read lower upper).endpoint (display read lower upper).motions (prior read lower upper)
    (Morphism.id _) (display read lower upper).pack (pack_over read lower upper)

abbrev line := SignatureNativePrefixIdentityInputs.line (SignatureNativePrefixExpressions.projection P.paths)
  read.index (ends read lower upper)

def unpackLine : Morphism (total (openedEndpoint read lower upper) (openedMotion read lower upper))
    (pathShape (totals P.paths)) :=
  ((includeTotal (display read lower upper).endpoint (display read lower upper).motions (prior read lower upper)).thenMap
    (display read lower upper).unpack).thenMap (line read lower upper)

/-- The bound proof evaluates to the full native line of the relative
    input, including its original endpoints and constant projected index. -/
theorem section_line : (sectionValue read lower upper).thenMap (unpackLine read lower upper) = line read lower upper := by
  have kept : (sectionValue read lower upper).thenMap
      (includeTotal (display read lower upper).endpoint (display read lower upper).motions (prior read lower upper)) =
      (display read lower upper).pack :=
    liftValue_reads (display read lower upper).endpoint (display read lower upper).motions (prior read lower upper)
      (Morphism.id _) (display read lower upper).pack (pack_over read lower upper)
  change (((sectionValue read lower upper).thenMap
    (includeTotal (display read lower upper).endpoint (display read lower upper).motions (prior read lower upper))).thenMap
      (display read lower upper).unpack).thenMap (line read lower upper) = _
  rw [kept]
  exact (congrArg (fun move => move.thenMap (line read lower upper)) (display read lower upper).pack_unpack).trans
    (Morphism.ext rfl)

private theorem retag_observes {A : Context.{u}} {first last : Fibrant.{u+1,u} A} (same : first = last) :
    (show Map first.family.total last.family.total from same ▸ Map.identityMap _).thenMap
      (Russell.classifyTotal last).value = (Russell.classifyTotal first).value := by
  cases same
  rfl

/-- The literal lexical scope reads the same whole proof as the native
    section, after both are observed in the universal decoded family. -/
theorem lexical_observes (X : P.models.Obj) :
    ((opened read lower upper).chart X).thenMap (observeMember (decodedVariable (code read lower upper))) =
      ((sectionValue read lower upper).map X).thenMap
        (Russell.classifyTotal ((openedEndpoint read lower upper).family X)).value := by
  let domain := sourceDisplay read lower upper
  let chart := site.chart X
  let actual := family X read.index (ends read lower upper) (typed read lower upper X)
  have transported := ambient_universal domain (domain.reindex chart) chart rfl
  have named : (domain.family.reindexFamilyMap chart).value.thenMap
      (Russell.decoded.reindexFamilyMap (code read lower upper).name).value =
      (Russell.classifyTotal (domain.reindex chart)).value :=
    (congrArg (domain.family.reindexFamilyMap chart).value.thenMap
      (classify_decoded (code read lower upper).name).symm).trans transported
  have after : (proofAtSite read lower upper X).thenMap (Russell.classifyTotal (domain.reindex chart)).value =
      (nativeIso read lower upper X).forward.thenMap (Russell.classifyTotal actual).value :=
    congrArg (nativeIso read lower upper X).forward.thenMap (retag_observes (decoded_agrees read lower upper X).symm)
  exact (congrArg ((opened read lower upper).chart X).thenMap (decoded_variable_observed (code read lower upper))).trans
    ((congrArg (proofAtSite read lower upper X).thenMap named).trans
      (after.trans (lifted_name (display read lower upper).endpoint (display read lower upper).motions (prior read lower upper)
        (Morphism.id _) (display read lower upper).pack (pack_over read lower upper) X).symm))

def rawValue : ValueRead (openedMotion read lower upper) host (opened read lower upper) (.variable 0) where
  lexical := .core (.member (decodedVariableCode (code read lower upper)) (decodedVariable (code read lower upper)))
  checked := decoded_variable_reads (code read lower upper) host
  code := decodedVariableCode (code read lower upper)
  member := decodedVariable (code read lower upper)
  erased := rfl
  native := sectionValue read lower upper
  observes := lexical_observes read lower upper

section Named

variable (name : ResultName host (scope.decoded (code read lower upper)) (decodedVariableCode (code read lower upper)))

private theorem classifies (X : P.models.Obj) :
    ((openedEndpoint read lower upper).family X).classify = ((opened read lower upper).chart X).thenMap name.code.name := by
  let original := code read lower upper
  let native := (display read lower upper).family X
  let chart := site.chart X
  have domain : native.classify = chart.thenMap original.name :=
    (congrArg Fibrant.classify (decoded_agrees read lower upper X).symm).trans
      ((classify_reindex (sourceDisplay read lower upper) chart).trans
        (congrArg chart.thenMap (Russell.classify_decodeFibrant original.name)))
  exact (classify_reindex native ((prior read lower upper).map X)).trans
    ((congrArg ((prior read lower upper).map X).thenMap domain).trans
      ((congrArg (fun map => map.thenMap original.name) (Positive.chart_prior (.relative read lower upper) X).symm).trans
        (congrArg ((opened read lower upper).chart X).thenMap name.exactName.symm)))

private def meaning : Meaning host (opened read lower upper) name.source :=
  ⟨name.code, name.checked, Action.ofEndpoint (opened read lower upper) (openedEndpoint read lower upper)
    (classifies read lower upper name)⟩

private theorem meaning_endpoint : (meaning read lower upper name).endpoint = openedEndpoint read lower upper :=
  Action.ofEndpoint_exact (opened read lower upper) (openedEndpoint read lower upper) (classifies read lower upper name)

private def retagSection {domain : RawTerm} (type : Meaning host (opened read lower upper) domain)
    {E : SignatureNativePrefixCodeLineModels.Endpoint (opened read lower upper).input} {motion : Motions E}
    (same : type.endpoint = E) (value : ValueRead motion host (opened read lower upper) (.variable 0))
    (over : value.index = Morphism.id _) : SectionRead type (same.symm ▸ motion) (.variable 0) := by
  cases same
  exact ⟨value, over⟩

private theorem retagSection_native {domain : RawTerm} (type : Meaning host (opened read lower upper) domain)
    {E : SignatureNativePrefixCodeLineModels.Endpoint (opened read lower upper).input} {motion : Motions E}
    (same : type.endpoint = E) (value : ValueRead motion host (opened read lower upper) (.variable 0))
    (over : value.index = Morphism.id _) :
    HEq (retagSection read lower upper type same value over).value.native value.native := by
  cases same
  rfl

def memberRead : MemberRead host (opened read lower upper) (.variable 0) where
  typeSource := name.source
  type := meaning read lower upper name
  paths := (meaning_endpoint read lower upper name).symm ▸ openedMotion read lower upper
  sectionRead := retagSection read lower upper _ (meaning_endpoint read lower upper name)
    (rawValue read lower upper) (section_index read lower upper)

theorem memberRead_endpoint : (memberRead read lower upper name).type.endpoint = openedEndpoint read lower upper :=
  meaning_endpoint read lower upper name

theorem memberRead_motion : HEq (memberRead read lower upper name).paths (openedMotion read lower upper) :=
  eqRec_heq _ _

theorem memberRead_native : HEq (memberRead read lower upper name).sectionRead.value.native (sectionValue read lower upper) :=
  retagSection_native read lower upper _ (meaning_endpoint read lower upper name)
    (rawValue read lower upper) (section_index read lower upper)

end Named

section Recheck

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : Admits (Map.identityMap scope.base))

private abbrev annotation := RawTerm.memberIdentity written first last

private abbrev shiftedAnnotation := term (fun address => address + 1) (annotation (written := written) (first := first) (last := last))

include converts external applications identity in
private theorem code_exists :
    ∃ checked : Term (scope.decoded (code read lower upper)).total russellUniverse.{u},
      RawTerm.code host (scope.decoded (code read lower upper))
        (shiftedAnnotation (written := written) (first := first) (last := last)) = some checked ∧
      checked.name = decodedVariableCode (code read lower upper) :=
  (rechecks converts external applications annotation (Positive.scopeChange scope (code read lower upper)) identity).code
    (code read lower upper) (SignatureNativePrefixSourceIdentity.source_checks read lower upper)

def resultName : ResultName host (scope.decoded (code read lower upper)) (decodedVariableCode (code read lower upper)) :=
  let found := code_exists read lower upper converts external applications identity
  ⟨shiftedAnnotation, Classical.choose found, (Classical.choose_spec found).1, (Classical.choose_spec found).2⟩

/-- The ordinary checker rechecks the original identity annotation one
    slot deeper. Its new proof member is the entire native relative line. -/
def fresh : MemberRead host (opened read lower upper) (.variable 0) :=
  memberRead read lower upper (resultName read lower upper converts external applications identity)

theorem fresh_typeSource : (fresh read lower upper converts external applications identity).typeSource =
    term (fun address => address + 1) (.memberIdentity written first last) := rfl

theorem fresh_native : HEq (fresh read lower upper converts external applications identity).sectionRead.value.native
    (sectionValue read lower upper) :=
  memberRead_native read lower upper (resultName read lower upper converts external applications identity)

end Recheck

end
end NatCubical.Glue.Sections.SignatureNativePositiveRelativeFresh
