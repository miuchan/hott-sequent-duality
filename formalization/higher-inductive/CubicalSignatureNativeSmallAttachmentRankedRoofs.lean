import CubicalSignatureNativeSmallAttachmentCotensorRestrictionAlgebra
import CubicalSignatureNativeSmallAttachmentHypercovers
import CubicalSignatureRankedRoofComparison

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRankedRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentCotensor
  (cotensorAlgebra mapArrow_marked restrict restriction_natural restriction_constant restriction_diagonal)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureRankedArrowCalculus (Restriction)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)

abbrev ordinary (rank : Nat) (X Y : Model attached) :=
  Cocycle.category (Marked attached) X ((cotensorAlgebra attached rank).power.obj Y)

abbrev ranked (rank : Nat) (X Y : Model attached) :=
  SignatureRankedRoofComparison.category (cotensorAlgebra attached rank) (Marked attached) X Y

/-- The relative cotensor turns a whole refinement into a strict
refinement of the original marked roof category at this rank. -/
def replacement (rank : Nat) (X Y : Model attached) :=
  SignatureRankedRoofComparison.replacement (cotensorAlgebra attached rank) (Marked attached)
    (hypercovers attached) (mapArrow_marked attached rank) X Y

def evaluation (rank : Nat) (X Y : Model attached) :=
  SignatureRankedRoofComparison.simplicialEvaluation (cotensorAlgebra attached rank) (Marked attached)
    (hypercovers attached) (mapArrow_marked attached rank) X Y

def constant (rank : Nat) (X Y : Model attached) :=
  SignatureRankedRoofComparison.simplicialConstant (cotensorAlgebra attached rank) (Marked attached)
    (hypercovers attached) (mapArrow_marked attached rank) X Y

/-- Exterior substitutions preserve the actual attachment name and
the strict cotensor multiplication. -/
def substitution {rank degree : Nat} (sub : CubeSub rank degree) :
    Restriction (cotensorAlgebra attached rank) (cotensorAlgebra attached degree) :=
  ⟨fun X => restrict attached X sub, fun f => restriction_natural attached sub f,
    restriction_constant attached sub, restriction_diagonal attached sub⟩

/-- The comparison between these replacements is itself a strict
refinement over the original source. -/
def replacementRestriction {rank degree : Nat} (sub : CubeSub rank degree) (X Y : Model attached) :=
  SignatureRankedRoofComparison.replacementRestriction (T := cotensorAlgebra attached rank) (U := cotensorAlgebra attached degree)
    (Marked attached) (hypercovers attached)
    (mapArrow_marked attached rank) (substitution attached sub) (mapArrow_marked attached degree) X Y

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRankedRoofs
