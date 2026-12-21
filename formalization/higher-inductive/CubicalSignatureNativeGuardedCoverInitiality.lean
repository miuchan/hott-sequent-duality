import CubicalSignatureNativeNamedCoverInversion
import CubicalSignatureNativeGuardedMatchingContraction
import CubicalSignatureNativeSmallAttachmentCandidateBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCoverInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativeGuardedAttachmentCandidates (span spanMap attachment small)
open SignatureNativeGuardedMatchingContraction (relative rawContraction)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Attachment Model Marked category)
open SignatureNativeSmallAttachmentCompletion (candidate candidates raw displayed unitValue unitOver)
open SignatureNativeSmallAttachmentHomotopy (Localized includeMaps)
open SignatureNativeSmallAttachmentCandidateBaseChange
  (pulledCandidate comparisonMap comparison_reads rawComparison pulled_name_reads project project_marked comparison comparison_project)
open SignatureNativeKanLeftLifting (Lifts nativeCompletion comp)
open SignatureNativeRelativeKanBoxBaseChange (pullbackMove)
open SignatureNativePrefixExternalBindings (reindexIso reindexIso_old)
open SignatureNativeKanLeftFrobenius (changeSlice of_iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)
open GuardedCarrierReflection
open GuardedDerivedInitiality (Initial)
open RoofLocalization (Inverse)

universe u

noncomputable section

section Candidates

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}
  (attached : Attachment arity)
  (base : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (size : ∀ X : P.models.Obj, Small.{u} (attached.total X))
  {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev finish : Model attached := candidate base (size Y)
private abbrev finishUnit : SignatureNativePrefixRecursiveCellTower.Move
    (raw attached Y).carrier (displayed (finish attached base size (Y := Y))).carrier :=
  ⟨unitValue base (raw attached Y) (size Y), unitOver base (raw attached Y) (size Y)⟩

private abbrev basePull := pullbackMove (arity.change f) (finishUnit attached base size (Y := Y))
private abbrev chart := reindexIso (finish attached base size (Y := Y)).family (arity.change f)

private def pulledUnit :
    FamilyMap ((attached.project Y).pullbackProjection (arity.change f))
      (pulledCandidate attached base size f).family.family.projection (Map.identityMap _) where
  value := (basePull attached base size f).val.thenMap (chart attached base size f).forward
  over point :=
    (congrArg (fun map => map.apply ((basePull attached base size f).val.apply point))
      (reindexIso_old (finish attached base size (Y := Y)).family (arity.change f))).trans
        (congrArg (fun map => map.apply point) (basePull attached base size f).property)

private theorem pulledUnit_lifts (relative : Kan Cofibrations.original (arity.change f)) :
    Lifts (pulledUnit attached base size f).value :=
  comp
    (changeSlice (arity.change f) (finishUnit attached base size (Y := Y))
      (nativeCompletion (raw attached Y).carrier (base Y) (size Y)) relative)
    (of_iso (chart attached base size f))

private def setup (relative : Kan Cofibrations.original (arity.change f))
    (cover : ContractedFibres (rawComparison attached f)) :
    SignatureNativeNamedCoverInversion.Situation attached X where
  X := ⟨(candidate base (size X)).family, (candidate base (size X)).name⟩
  Y := pulledCandidate attached base size f
  forward := comparisonMap attached base size f
  forwardReads := comparison_reads attached base size f
  rawTarget := ((attached.project Y).pullback (arity.change f))
  atR := (attached.project Y).pullbackProjection (arity.change f)
  raw := ⟨rawComparison attached f, fun _ => rfl⟩
  target := pulledUnit attached base size f
  targetReads := pulled_name_reads attached base size f
  contract := cover
  targetLifts := pulledUnit_lifts attached base size f relative

/-- The exact forward completion inverts every marked old arrow whose
    relative raw comparison contracts, using the same pulled completion. -/
def invert_candidate (marked : P.Marked f) (relative : Kan Cofibrations.original (arity.change f))
    (cover : ContractedFibres (rawComparison attached f)) :
    Inverse ((includeMaps attached).map ((candidates (attached := attached) base size).map f)) := by
  let vertical : Inverse ((includeMaps attached).map (comparison attached base size f)) :=
    (setup attached base size f relative cover).invert
      (nativeCompletion (raw attached X).carrier (base X) (size X))
  let horizontal := Localization.inverts (D := category attached) (fun {_ _} g => Marked attached g)
    (project attached (finish attached base size (Y := Y)) f)
    (project_marked attached (finish attached base size (Y := Y)) f marked)
  have reads := ((includeMaps attached).map_comp _ _).symm.trans
    (congrArg (includeMaps attached).map (comparison_project attached base size f))
  exact reads ▸ composeInverse (D := Localized attached) vertical horizontal

end Candidates

section Guarded

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion)
  (baseSmall : ∀ X, Small.{u} (D.space X))
  (seedSmall : ∀ X, Small.{u} (entry.family X).family.total)
  (inputSmall : ∀ X, Small.{u} (rule.input.space X))

/-- The geometric premises concern only the reached marked arrows. On
    cells they are uniform original-face lifts of the actual relative
    matching map, so the cells may have many open lifts. -/
def localizedInitial {start : P.models.Obj}
    (prior : Initial (D := Localization.category (D := P.models) P.Marked) start)
    (relativeKan : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      Kan Cofibrations.original (D.change f))
    (seeds : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      TotalPullback (D.change f) (entry.family Y).family.projection (entry.family X).family.projection
        (entry.change f).value)
    (cells : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      UniformFillers (over := (relative rule f).cell) Cofibrations.original) :
    Initial (D := Localized (attachment rule))
      (candidate baseSmall (small rule (seedSmall start) (inputSmall start))) :=
  SignatureNativeSmallAttachmentInitialPrefix.localizedInitial (attachment rule) baseSmall
    (fun X => small rule (seedSmall X) (inputSmall X))
    (fun f marked => invert_candidate (attachment rule) baseSmall (fun X => small rule (seedSmall X) (inputSmall X))
      f marked (relativeKan f marked) (rawContraction rule f (seeds f marked) (cells f marked))) prior

end Guarded
end
end NatCubical.Glue.Sections.SignatureNativeGuardedCoverInitiality
