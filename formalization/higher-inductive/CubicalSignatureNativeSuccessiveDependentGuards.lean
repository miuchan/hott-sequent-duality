import CubicalSignatureNativeDependentGuardedCellInitiality
import CubicalSignatureNativeSmallAttachmentPrefix
import CubicalSignatureNativeReindexedPointGuard

namespace NatCubical.Glue.Sections.SignatureNativeSuccessiveDependentGuards

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawTerm RawType)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (totals)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativeClockEndpoints (readSign readSign_end)
open RelativeMapHomotopy (endPosition)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeGuardedAttachmentCandidates (attachment)
open SignatureNativeSmallAttachmentPrefix (guarded guardedMotion declaredTotal declaredProjection weakenMap selectedCell
  declaredTotal_supported declaredTotal_kan)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativePrefixGuardedCellAttachment (oldLeg newLeg old_meets_new)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open GuardedDerivedInitiality (Initial)

universe u
noncomputable section

variable {B : Context.{u}} (P : Prefix B) (firstSeed nextSeed : SignatureNativePointedRoofs.Model Clock.{u})


abbrev firstRule := SignatureNativeDependentGuardedCellInitiality.rule P firstSeed
abbrev firstAttachment := attachment (firstRule P firstSeed)
abbrev firstPrefix := guarded (firstRule P firstSeed)

private abbrev firstMotion := guardedMotion (firstRule P firstSeed)

/-- The result arity of the next declaration is literally the earlier
    selected total, including the name of its earlier guarded constructor. -/
abbrev result := declaredTotal (firstAttachment P firstSeed) (firstMotion P firstSeed)

abbrev profile :=
  (declaredProjection (firstAttachment P firstSeed) (firstMotion P firstSeed)).thenMap
    (weakenMap (firstAttachment P firstSeed) (firstMotion P firstSeed) (SignatureNativeDependentGuardedCellInitiality.profile P))

abbrev secondRule := SignatureNativeReindexedPointGuard.rule (profile P firstSeed) nextSeed (single true)

abbrev secondAttachment := attachment (secondRule P firstSeed nextSeed)
abbrev secondPrefix := guarded (secondRule P firstSeed nextSeed)

def resultSupported : (firstPrefix P firstSeed).Supported (result P firstSeed) :=
  declaredTotal_supported (firstAttachment P firstSeed) (firstMotion P firstSeed)
    (P.generated_supported (SignatureNativeDependentGuardedCellInitiality.site P firstSeed).generated)

def resultKan {X Y : (firstPrefix P firstSeed).models.Obj} (f : (firstPrefix P firstSeed).models.Hom X Y)
    (marked : (firstPrefix P firstSeed).Marked f) :
    Kan Cofibrations.original ((result P firstSeed).change f) :=
  declaredTotal_kan (firstAttachment P firstSeed) (firstMotion P firstSeed) (SignatureNativeDependentGuardedCellInitiality.resultKan P) f marked

variable (baseSmall : Small.{u} B)

abbrev resultSmall (X : (firstPrefix P firstSeed).models.Obj) : Small.{u} ((result P firstSeed).space X) :=
  displayedSmall X.family.family (SignatureNativeDependentGuardedCellInitiality.aritySmall P baseSmall X.old)

private abbrev seedSmall (X : (firstPrefix P firstSeed).models.Obj) :=
  displayedSmall ((SignatureNativeReindexedPointGuard.entry (profile P firstSeed) nextSeed).family X).family (resultSmall P firstSeed baseSmall X)

abbrev firstCandidate (start : P.models.Obj) : (firstPrefix P firstSeed).models.Obj :=
  candidate (SignatureNativeDependentGuardedCellInitiality.aritySmall P baseSmall)
    (SignatureNativeGuardedAttachmentCandidates.small (firstRule P firstSeed)
      (displayedSmall ((SignatureNativeDependentGuardedCellInitiality.entry P firstSeed).family start).family (SignatureNativeDependentGuardedCellInitiality.aritySmall P baseSmall start))
      (SignatureNativeDependentGuardedCellInitiality.aritySmall P baseSmall start))

abbrev secondCandidate (start : P.models.Obj) : (secondPrefix P firstSeed nextSeed).models.Obj :=
  candidate (resultSmall P firstSeed baseSmall)
    (SignatureNativeGuardedAttachmentCandidates.small (secondRule P firstSeed nextSeed)
      (seedSmall P firstSeed nextSeed baseSmall (firstCandidate P firstSeed baseSmall start))
      (resultSmall P firstSeed baseSmall (firstCandidate P firstSeed baseSmall start)))

/-- Both successive dependent guarded installations are initial in the
    original ordinary marked localization once the earlier prefix is. -/
def initial {start : P.models.Obj} (prior : Initial (D := Localization.category (D := P.models) P.Marked) start) :
    Initial (D := Localized (secondAttachment P firstSeed nextSeed)) (secondCandidate P firstSeed nextSeed baseSmall start) :=
  SignatureNativeGuardedAttachmentCandidates.localizedInitial (secondRule P firstSeed nextSeed)
    (resultSmall P firstSeed baseSmall) (seedSmall P firstSeed nextSeed baseSmall) (resultSmall P firstSeed baseSmall)
    (SignatureNativeDependentGuardedCellInitiality.initial P firstSeed baseSmall prior) (resultKan P firstSeed)
    (fun f _ => SignatureNativeReindexedPointGuard.inputCartesian (D := result P firstSeed) f) (fun f _ => SignatureNativeReindexedPointGuard.seedCartesian (profile P firstSeed) nextSeed f)

section Source

open SignatureNativeDependentGuardedCellInitiality (sourceScope sourceCode sourceMember sourceMember_reads)
open SignatureNativePrefixCodeLineEndpointSubstitution (includeFamily)
open SignatureNativePrefixExternalEndpointArguments (fixed)

theorem second_result_checked (host : Host.{u}) :
    RawType.elaborate host (sourceScope nextSeed) (.decode (.variable 1)) = some (.decoded (sourceCode nextSeed)) :=
  SignatureNativeDependentGuardedCellInitiality.checkedResult nextSeed host

theorem second_boundary_checked (host : Host.{u}) :
    RawTerm.elaborate host (sourceScope nextSeed) (.variable 0) =
      some (.core (.member (sourceCode nextSeed).name (sourceMember nextSeed))) :=
  SignatureNativeDependentGuardedCellInitiality.checkedBoundary nextSeed host

/-- The checked result is evaluated over the actual first selected family. -/
theorem second_result_reads (X : (firstPrefix P firstSeed).models.Obj) :
    Russell.decodeFibrant (((profile P firstSeed).map X).thenMap (sourceCode nextSeed).name) =
      (SignatureNativeReindexedPointGuard.entry (profile P firstSeed) nextSeed).family X :=
  (Russell.decodeFibrant_reindex (sourceCode nextSeed).name ((profile P firstSeed).map X)).symm.trans
    (congrArg (fun family => family.reindex ((profile P firstSeed).map X))
      (Russell.decodeFibrant_classify nextSeed.family))

/-- The original selected guard reads the written earlier member at
    every actual dependent probe of the second rule. -/
theorem second_boundary_reads (X : (firstPrefix P firstSeed).models.Obj) :
    (((secondRule P firstSeed nextSeed).boundary.map X).thenMap
      (includeFamily (fixed nextSeed.family) (profile P firstSeed) X).value).thenMap
        (Russell.classifyTotal nextSeed.family).value =
      ((secondRule P firstSeed nextSeed).includeGuard.map X).thenMap
        (((profile P firstSeed).map X).thenMap (observeMember (sourceMember nextSeed))) :=
  (congrArg (fun map => (((secondRule P firstSeed nextSeed).includeGuard.map X).thenMap map).thenMap
    (Russell.classifyTotal nextSeed.family).value)
      (SignatureNativeReindexedPointGuard.retained_reads (profile P firstSeed) nextSeed X)).trans
        (congrArg (fun map => ((secondRule P firstSeed nextSeed).includeGuard.map X).thenMap
          (((profile P firstSeed).map X).thenMap map)) (sourceMember_reads nextSeed).symm)

end Source

section ActualReads

variable (X : (firstPrefix P firstSeed).models.Obj) {d : Nat} (probe : ((totals P.paths).space X.old).At d)

abbrev firstValue (side : Bool) : ((result P firstSeed).space X).At d :=
  ((selectedCell (firstRule P firstSeed)).map X).apply (SignatureNativeDependentGuardedCellInitiality.endpoint P probe side)

/-- The later guard reads the external profile of the actual first named cell. -/
theorem firstValue_profile (side : Bool) :
    ((profile P firstSeed).map X |>.apply (firstValue P firstSeed X probe side)).down = endPosition side := by
  let atFace := SignatureNativeDependentGuardedCellInitiality.endpoint P probe side
  have projected : X.project.apply (firstValue P firstSeed X probe side) = atFace :=
    congrArg (fun map => (map.map X).apply atFace)
      (SignatureNativeSmallAttachmentPrefix.selectedCell_over (firstRule P firstSeed))
  exact congrArg (fun point => (((SignatureNativeDependentGuardedCellInitiality.profile P).map X.old).apply point).down)
    projected

/-- The second attachment glues at the upper face of the first constructor,
    in exactly that earlier chosen fibre. -/
theorem upper_glues :
    (oldLeg (secondRule P firstSeed nextSeed) X).apply
        (((SignatureNativeReindexedPointGuard.retained (profile P firstSeed) nextSeed).map X).apply (firstValue P firstSeed X probe true)) =
      (newLeg (secondRule P firstSeed nextSeed) X).apply (firstValue P firstSeed X probe true) := by
  let rule := secondRule P firstSeed nextSeed
  let atFirst : (rule.guard.space X).At d :=
    ⟨firstValue P firstSeed X probe true,
      (single_holds.{u} true ((profile P firstSeed).map X |>.apply (firstValue P firstSeed X probe true))).mpr
        (firstValue_profile P firstSeed X probe true)⟩
  exact congrArg (fun map => map.apply atFirst)
    (SignatureNativePrefixCellAttachment.glue (rule.includeGuard.map X) (rule.boundary.map X))

/-- The lower face of the first value gives the opposite geometric case:
    the second raw generator there belongs to no earlier seed cube. -/
theorem lower_separate (old : ((SignatureNativeReindexedPointGuard.entry (profile P firstSeed) nextSeed).family X).family.total.At d) :
    (oldLeg (secondRule P firstSeed nextSeed) X).apply old ≠
      (newLeg (secondRule P firstSeed nextSeed) X).apply (firstValue P firstSeed X probe false) := by
  intro same
  let rule := secondRule P firstSeed nextSeed
  obtain ⟨onGuard, included, _⟩ :=
    (old_meets_new rule X old (firstValue P firstSeed X probe false)).mp same
  have active := (single_holds.{u} true ((profile P firstSeed).map X |>.apply onGuard.val)).mp onGuard.property
  have impossible : endPosition (e := d) false = endPosition (e := d) true :=
    (firstValue_profile P firstSeed X probe false).symm.trans
      ((congrArg (fun point => ((profile P firstSeed).map X).apply point |>.down) included).symm.trans active)
  exact Bool.noConfusion ((readSign_end false).symm.trans
    ((congrArg readSign impossible).trans (readSign_end true)))

variable (Y : Model (secondAttachment P firstSeed nextSeed))

/-- In an installed model the second selected constructor projects to
    exactly the selected first constructor, including every generalized probe. -/
theorem second_projects_to_first (point : ((totals P.paths).space Y.old.old).At d) (side : Bool) :
    Y.project.apply (((selectedCell (secondRule P firstSeed nextSeed)).map Y).apply
      (firstValue P firstSeed Y.old point side)) = firstValue P firstSeed Y.old point side :=
  congrArg (fun map => map.apply (firstValue P firstSeed Y.old point side))
    (congrArg (fun map => map.map Y) (SignatureNativeSmallAttachmentPrefix.selectedCell_over (secondRule P firstSeed nextSeed)))

end ActualReads

end
end NatCubical.Glue.Sections.SignatureNativeSuccessiveDependentGuards
