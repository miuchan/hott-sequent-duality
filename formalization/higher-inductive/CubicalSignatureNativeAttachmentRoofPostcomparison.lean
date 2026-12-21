import CubicalSignatureRoofPostLocalization
import CubicalSignatureNativeSmallAttachmentInitiality
import CubicalSignatureNativeSmallAttachmentHypercovers
import CubicalSignatureNativeSmallAttachmentCotensorContraction

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentRoofPostcomparison

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeSmallAttachmentCompletion (unit)
open SignatureNativeSmallAttachmentInitiality (unitInverse)
open SignatureNativeSmallAttachmentCotensor (constant constantInverse)
open SignatureNativeSmallAttachmentHomotopy (JoinedPaths)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureRoofPostLocalization (PostInverse ofInverse ofEquality)
open SignatureMarkedRoofTargetChange (post)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedHomotopyZigzags (SimplicialZigzag)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}
  (attached : Attachment arity) (source : Model attached)

/-- Completing an actual named attachment gives a homotopy equivalent
    target on its full marked roof nerve. -/
def completionUnit (base : ∀ X, Small.{u} (arity.space X)) (target : Model attached) :
    PostInverse (C := category attached) (Marked attached) source (unit base target) :=
  ofInverse (C := category attached) (Marked attached) source (hypercovers attached) (unit base target) (unitInverse attached base target)

/-- Adding constant exterior coordinates through the native cotensor
    acts by a homotopy equivalence of entire marked roof nerves. -/
def cotensor (target : Model attached) (rank : Nat) :
    PostInverse (C := category attached) (Marked attached) source (constant attached target rank) :=
  ofInverse (C := category attached) (Marked attached) source (hypercovers attached) (constant attached target rank)
    (constantInverse attached target rank)

variable {first target : Model attached} {lower upper : Arrow first target}

theorem postJoinedPaths (joined : JoinedPaths attached lower upper) :
    SimplicialZigzag (post (C := category attached) (Marked attached) source lower)
      (post (C := category attached) (Marked attached) source upper) :=
  ofEquality (C := category attached) (Marked attached) source (hypercovers attached) lower upper joined.localized

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentRoofPostcomparison
