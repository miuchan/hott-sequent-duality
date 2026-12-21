import CubicalSignatureRankedRoofDiagram
import CubicalSignatureRoofPostLocalization
import CubicalSignatureNativeSmallAttachmentCotensorContraction

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRoofRealizationComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentCotensor (constant constantInverse)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeSmallAttachmentModels (Attachment Model Marked category)
open SignatureRankedRoofDiagram (CubicalDiagram DiagramMap smallAttachment)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedHomotopyZigzags (SimplicialZigzag)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open RoofNerves

universe u v w x y z

noncomputable section

/-- Inverse functors up to zigzags of actual simplicial homotopies. -/
structure NerveEquivalence {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} (forward : Functor D E) where
  back : Functor E D
  before : SimplicialZigzag (forward.comp back) (Nerve.identity D)
  after : SimplicialZigzag (back.comp forward) (Nerve.identity E)

def NerveEquivalence.comp {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {K : SortCategory.{y,z}}
    {f : Functor D E} {g : Functor E K} (first : NerveEquivalence f) (next : NerveEquivalence g) :
    NerveEquivalence (f.comp g) where
  back := next.back.comp first.back
  before := .trans ((next.before.whiskerBefore f).whiskerAfter first.back) first.before
  after := .trans ((first.after.whiskerBefore next.back).whiskerAfter g) next.after

private def thenMap {first middle last : CubicalDiagram.{u,v}}
    (one : DiagramMap first middle) (two : DiagramMap middle last) : DiagramMap first last where
  atRank rank := (one.atRank rank).comp (two.atRank rank)
  natural {d e} sub := by
    change (one.atRank d).comp ((two.atRank d).comp (last.restrict sub)) =
      ((first.restrict sub).comp (one.atRank e)).comp (two.atRank e)
    rw [two.natural sub]
    exact congrArg (fun map => map.comp (two.atRank e)) (one.natural sub)

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)
  (source target : Model attached)

abbrev constantOrdinary := (smallAttachment attached).constantOrdinary (Marked attached) source target
abbrev ordinaryInclusion := (smallAttachment attached).inclusion (Marked attached) source target

/-- The strict cubical map from the original ordinary roof nerve to the
    moving ranked roof nerve, using the actual constant cotensor arrow. -/
def constantToRanked :
    DiagramMap (CubicalDiagram.constant (Cocycle.category (D := category attached) (Marked attached) source target))
      ((smallAttachment attached).ranked (Marked attached) source target) :=
  thenMap (constantOrdinary attached source target) (ordinaryInclusion attached source target)

def constantOrdinaryAt (rank : Nat) : NerveEquivalence ((constantOrdinary attached source target).atRank rank) :=
  let inverse := SignatureRoofPostLocalization.ofInverse (C := category attached) (Marked attached) source (hypercovers attached)
    (constant attached target rank) (constantInverse attached target rank)
  ⟨inverse.back, inverse.before, inverse.after⟩

def ordinaryInclusionAt (rank : Nat) : NerveEquivalence ((ordinaryInclusion attached source target).atRank rank) :=
  ⟨SignatureNativeSmallAttachmentRankedRoofs.replacement attached rank source target,
    .reverse (.step (SignatureNativeSmallAttachmentRankedRoofs.constant attached rank source target)),
    .step (SignatureNativeSmallAttachmentRankedRoofs.evaluation attached rank source target)⟩

/-- At each cube rank the strict comparison has an inverse on actual
    roof nerves, with all-degree homotopies in both directions. -/
def constantToRankedAt (rank : Nat) : NerveEquivalence ((constantToRanked attached source target).atRank rank) :=
  (constantOrdinaryAt attached source target rank).comp (ordinaryInclusionAt attached source target rank)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRoofRealizationComparison
