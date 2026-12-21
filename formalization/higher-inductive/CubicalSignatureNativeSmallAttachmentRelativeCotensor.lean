import CubicalSignatureNativeSmallAttachmentCotensorAction
import CubicalSignatureNativeSmallAttachmentHypercovers

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRelativeCotensor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentCotensor (model constant mapArrow mapArrow_marked mapArrow_comp constant_natural)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
  (attached : Attachment arity) (rank : Nat) {U V X : Model attached}

/-- Pull the marked left arrow cotensored in every coordinate back along
    the constant map of its exact source. The whole name is retained. -/
def chosen (left : Arrow U X) (covered : Marked attached left) :
    {square : Pullback (D := category attached) (constant attached X rank) (mapArrow attached rank left) //
      Marked attached square.left} :=
  (hypercovers attached).baseChange (constant attached X rank) (mapArrow attached rank left)
    (mapArrow_marked attached rank left covered)

abbrev pullback (left : Arrow U X) (covered : Marked attached left) := (chosen attached rank left covered).val

variable (left : Arrow U X) (covered : Marked attached left)

/-- The old apex maps to its relative cotensor by the constant cube. -/
def fromConstant : Arrow U (pullback attached rank left covered).apex :=
  (pullback attached rank left covered).lift left (constant attached U rank) (constant_natural attached rank left)

theorem fromConstant_left :
    (fromConstant attached rank left covered).thenDo (pullback attached rank left covered).left = left :=
  (pullback attached rank left covered).lift_left left (constant attached U rank) (constant_natural attached rank left)

theorem fromConstant_right :
    (fromConstant attached rank left covered).thenDo (pullback attached rank left covered).right = constant attached U rank :=
  (pullback attached rank left covered).lift_right left (constant attached U rank) (constant_natural attached rank left)

variable (next : Arrow V X) (nextCovered : Marked attached next) (refines : Arrow U V)
  (leftTriangle : refines.thenDo next = left)

include leftTriangle in
private theorem map_square : (pullback attached rank left covered).left.thenDo (constant attached X rank) =
    ((pullback attached rank left covered).right.thenDo (mapArrow attached rank refines)).thenDo (mapArrow attached rank next) :=
  let square := pullback attached rank left covered
  square.square.trans ((congrArg square.right.thenDo
    ((congrArg (mapArrow attached rank) leftTriangle.symm).trans (mapArrow_comp attached rank refines next))).trans
      ((category attached).assoc square.right (mapArrow attached rank refines) (mapArrow attached rank next)).symm)

/-- A strict refinement over the common marked source gives the induced
    strict map between the two relative cotensors. -/
def mapRefinement : Arrow (pullback attached rank left covered).apex (pullback attached rank next nextCovered).apex :=
  let square := pullback attached rank left covered
  (pullback attached rank next nextCovered).lift square.left (square.right.thenDo (mapArrow attached rank refines))
    (map_square attached rank left covered next refines leftTriangle)

theorem mapRefinement_left : (mapRefinement attached rank left covered next nextCovered refines leftTriangle).thenDo
    (pullback attached rank next nextCovered).left = (pullback attached rank left covered).left :=
  let square := pullback attached rank left covered
  (pullback attached rank next nextCovered).lift_left square.left (square.right.thenDo (mapArrow attached rank refines))
    (map_square attached rank left covered next refines leftTriangle)

theorem mapRefinement_right : (mapRefinement attached rank left covered next nextCovered refines leftTriangle).thenDo
    (pullback attached rank next nextCovered).right = (pullback attached rank left covered).right.thenDo (mapArrow attached rank refines) :=
  let square := pullback attached rank left covered
  (pullback attached rank next nextCovered).lift_right square.left (square.right.thenDo (mapArrow attached rank refines))
    (map_square attached rank left covered next refines leftTriangle)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRelativeCotensor
