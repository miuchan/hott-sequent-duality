import CubicalSignatureNativeCheckedTorusRoofGraphFunctor
import CubicalSignatureNativeJointPathPostcomposition

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofPostMatching

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeSmallAttachmentRoofConnector
  (Roof paired physical geometricName normalKan normalProject)
open SignatureNativeCheckedTorusRoofGraphFunctor (posts postRaw postRaw_graph)
open SignatureNativeJointMappingPathFactorization (Pair pairIndex pairKan)
open SignatureNativeJointPathPostcomposition (postPair postPair_preserves)
open SignatureNativeJointPathRefinements (changePair changePair_preserves)
open SignatureNativeJointRefinementConnector (normalizedName normalizedName_left normalizedName_right)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)

private abbrev cell := Globular.{u}
private abbrev attached := attachment site.input (cell)

variable {X Y Z : Model (attached site)} (R : Roof site.input cell (X := X) (Y := Y)) (along : Arrow Y Z)

private abbrev T := posts site along R
private abbrev arity := site.input.space R.apex.old
private abbrev leftBase := site.input.change R.left.old
private abbrev rightBase := site.input.change R.right.old
private abbrev nextBase := site.input.change along.old
private abbrev finalBase := site.input.change (T site R along).right.old

private abbrev rewriteBase := changePair (leftOver := X.project) (rightOver := Z.project)
  (leftBase₀ := leftBase site R) (leftBase₁ := leftBase site R)
  (rightBase₀ := (rightBase site R).thenMap (nextBase site along)) (rightBase₁ := finalBase site R along)
  (base := Map.identityMap (arity site R)) rfl (site.input.change_comp R.right.old along.old)

private abbrev outer (R : Roof site.input cell (X := X) (Y := Y)) :=
  pairIndex (leftOver := X.project) (rightOver := Y.project)
    (leftBase := site.input.change R.left.old) (rightBase := site.input.change R.right.old)

private abbrev outerKan (R : Roof site.input cell (X := X) (Y := Y)) :=
  pairKan (leftBase := site.input.change R.left.old) (rightBase := site.input.change R.right.old) X.family.kan Y.family.kan

/-- Postcompose the right output of the paired request and retain the
    literal composed arity of the right leg of the new roof. -/
def pairMap : FamilyMap (outer site R) (outer site (T site R along)) (Map.identityMap (arity site R)) :=
  (postPair (leftBase := leftBase site R) (rightBase := rightBase site R) (leftOver := X.project)
    along.display.value).thenFamily (rewriteBase site R along)

theorem pair_preserves (keeps : along.display.value.Preserves Y.family.kan Z.family.kan) :
    (pairMap site R along).Preserves (outerKan site R) (outerKan site (T site R along)) :=
  FamilyMap.Preserves.thenFamily
    (postPair_preserves (leftBase := leftBase site R) (rightBase := rightBase site R) along.display.value
      X.family.kan Y.family.kan Z.family.kan keeps)
    (changePair_preserves (base := Map.identityMap (arity site R))
      (leftBase₀ := leftBase site R) (leftBase₁ := leftBase site R)
      (rightBase₀ := (rightBase site R).thenMap (nextBase site along)) (rightBase₁ := finalBase site R along)
      rfl (site.input.change_comp R.right.old along.old) X.family.kan Z.family.kan)

/-- Act on the full raw path over the postcomposed matching pair,
    before normalizing either of its names. -/
def step : FamilyMap (paired site.input cell R) (paired site.input cell (T site R along)) (pairMap site R along).value where
  value := postRaw site along R
  over point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (along.value.natural point.val.2 (BoundSides.CubeSub.close true)) rfl)) rfl)

theorem step_graph : (geometricName site.input cell R).thenMap (step site R along).value =
    geometricName site.input cell (T site R along) :=
  Map.equal_of_apply_eq fun point => postRaw_graph site along R (R.apex.name.value.apply point.swap)

private abbrev domain := Product cell (arity site R)

open SignatureNativeSmallAttachmentRoofConnector (Normalization)

variable (first : Normalization site.input cell R) (next : Normalization site.input cell (T site R along))
  (firstStarts : (first.atEnd false).value = geometricName site.input cell R)
  (nextStarts : (next.atEnd false).value = geometricName site.input cell (T site R along))

/-- Compare the two whole chosen names over the postcomposed matching pair,
    without imposing naturality on the choices of normalization. -/
abbrev name := normalizedName (step site R along) (Map.identityMap (domain site R))
  (geometricName site.input cell R) (geometricName site.input cell (T site R along)) (step_graph site R along)
  first next firstStarts nextStarts (normalKan site.input cell (T site R along))

abbrev name_left := normalizedName_left (step site R along) (Map.identityMap (domain site R))
  (geometricName site.input cell R) (geometricName site.input cell (T site R along)) (step_graph site R along)
  first next firstStarts nextStarts (normalKan site.input cell (T site R along))

abbrev name_right := normalizedName_right (step site R along) (Map.identityMap (domain site R))
  (geometricName site.input cell R) (geometricName site.input cell (T site R along)) (step_graph site R along)
  first next firstStarts nextStarts (normalKan site.input cell (T site R along))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofPostMatching
