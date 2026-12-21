import CubicalSignatureNativeAttachmentEarlierRoofInitiality
import CubicalSignatureNativeRelativeCompletionContractedFactor

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentCoveredRoofInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model)
open SignatureNativeSmallAttachmentCompletion (candidate raw displayed unitValue unitOver)
open SignatureNativeSmallAttachmentCandidateBaseChange (rawComparison)
open SignatureNativeSmallAttachmentPrefixPaths (Motion)
open SignatureNativeSmallAttachmentPrefix (extend)
open SignatureNativeAttachmentRoofCompletion (Match matchingSeed EarlierRoofRetraction retractToEarlierOfUniform forgetRoofs)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeRelativeKanBoxBaseChange (pullbackMove)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeRelativeKanCompletion (free)
open SignatureNativeKanLeftLifting (Lifts comp nativeCompletion)
open SignatureNativeKanLeftFrobenius (of_iso changeSlice)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres UniformFillers)
open SignatureCocycleNerveInitiality (InitialAt)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)
  (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))
  (size : ∀ X : P.models.Obj, Small.{u} (attached.total X))
  {X Y : P.models.Obj} (left : P.models.Hom X Y)

private abbrev source := candidate (attached := attached) base (size Y)

private def completedName : Move (raw attached Y).carrier (displayed (source attached base size (Y := Y))).carrier :=
  ⟨unitValue base (raw attached Y) (size Y), unitOver base (raw attached Y) (size Y)⟩

private def matchChart : Iso ((source attached base size (Y := Y)).project.pullback (arity.change left))
    (Match (source attached base size (Y := Y)) left) where
  forward := ⟨fun point => ⟨point.val.swap, point.property.symm⟩, fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨point.val.swap, point.property.symm⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

private def completeMatching : Map ((attached.project Y).pullback (arity.change left))
    (Match (source attached base size (Y := Y)) left) :=
  (pullbackMove (arity.change left) (completedName attached base size (Y := Y))).val.thenMap
    (matchChart attached base size left).forward

private theorem completeMatching_reads :
    (rawComparison attached left).thenMap (completeMatching attached base size left) =
      (matchingSeed (source attached base size (Y := Y)) left).project :=
  Map.equal_of_apply_eq fun _ => Subtype.ext rfl

/- The raw matching comparison can have a whole fibre of choices. Its
   contraction persists after relative free completion against the
   exact pulled-back name of the completed source. -/
def matchingUniform (relative : Kan Cofibrations.original (arity.change left))
    (contract : ContractedFibres (rawComparison attached left)) :
    UniformFillers (over := (free (matchingSeed (source attached base size (Y := Y)) left)).carrier.project)
      Cofibrations.original := by
  have lifting : Lifts (completeMatching attached base size left) :=
    comp (changeSlice (arity.change left) (completedName attached base size (Y := Y))
      (nativeCompletion (raw attached Y).carrier (base Y) (size Y)) relative)
      (of_iso (matchChart attached base size left))
  let evidence := SignatureNativeRelativeCompletionContractedFactor.uniform
    (rawComparison attached left) (completeMatching attached base size left) contract lifting
  let hasFillers (project : Map (attached.total X) (Match (source attached base size (Y := Y)) left)) :=
    UniformFillers (over := (free (⟨attached.total X, project⟩ : Object _)).carrier.project) Cofibrations.original
  exact Eq.mp (congrArg hasFillers (completeMatching_reads attached base size left)) evidence

variable (relative : ∀ {X : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → Kan Cofibrations.original (arity.change f))
  (covers : ∀ {X : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → ContractedFibres (rawComparison attached f))

/-- Under contracted relative input comparisons, the actual new roof
    nerve is an all-degree retract of the earlier roof nerve. -/
def candidateRetraction (target : Model attached) : EarlierRoofRetraction (source attached base size (Y := Y)) target :=
  retractToEarlierOfUniform (source attached base size (Y := Y)) base target size
    (fun f mark => matchingUniform attached base size f (relative f mark) (covers f mark))

def candidateOutgoing (motion : Motion attached) (prior : InitialAt (C := P.models) P.Marked Y) :
    InitialAt (C := (extend attached motion).models) (extend attached motion).Marked (source attached base size (Y := Y)) :=
  fun target =>
    let comparison := candidateRetraction attached base size relative covers target
    (prior target.old).retractAlong (forgetRoofs _ _) comparison.restore comparison.retraction

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentCoveredRoofInitiality
