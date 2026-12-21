import CubicalSignatureRankedSectionedRoofNerve
import CubicalSignatureNativeSmallAttachmentRankedRoofs

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentSectionedRoofNerve

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentCotensor (cotensorAlgebra restrict_id restrict_comp restrict_congruent)
open SignatureNativeSmallAttachmentRankedRoofs (ranked substitution)
open SignatureRankedArrowCalculus (Restriction)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)
  {X Y : Model attached} {rank : Nat}

abbrev sectioned (rank : Nat) (X Y : Model attached) :=
  SignatureRankedSectionedRoofNerve.category (cotensorAlgebra attached rank) (Marked attached) X Y

private theorem cube_id (value : (cotensorAlgebra attached rank).Cube X Y) :
    (substitution attached (CubeSub.identity : CubeSub rank rank)).cube value = value :=
  (congrArg value.thenDo (restrict_id attached Y)).trans ((category attached).then_id value)

private theorem cube_comp {degree last : Nat} (value : (cotensorAlgebra attached rank).Cube X Y)
    (first : CubeSub rank degree) (next : CubeSub degree last) :
    (substitution attached next).cube ((substitution attached first).cube value) =
      (substitution attached (first.thenDo next)).cube value :=
  ((category attached).assoc value _ _).trans (congrArg value.thenDo (restrict_comp attached Y first next))

private theorem cube_congruent {degree : Nat} (value : (cotensorAlgebra attached rank).Cube X Y)
    {first next : CubeSub rank degree} (same : CubeEquivalent first next) :
    (substitution attached first).cube value = (substitution attached next).cube value :=
  congrArg value.thenDo (restrict_congruent attached Y same)

private abbrev readRank {degree : Nat} (sub : CubeSub rank degree) :=
  SignatureRankedRoofComparison.restrictRanked (Marked attached) (substitution attached sub) X Y

private theorem roof_id (roof : (ranked attached rank X Y).Obj) :
    (readRank attached CubeSub.identity).obj roof = roof := by
  rcases roof with ⟨apex, left, right, cover⟩
  exact congrArg (fun map => SignatureRankedRoofComparison.Roof.mk apex left map cover) (cube_id attached right)

private theorem roof_comp {degree last : Nat} (roof : (ranked attached rank X Y).Obj)
    (first : CubeSub rank degree) (next : CubeSub degree last) :
    (readRank attached next).obj ((readRank attached first).obj roof) =
      (readRank attached (first.thenDo next)).obj roof := by
  rcases roof with ⟨apex, left, right, cover⟩
  exact congrArg (fun map => SignatureRankedRoofComparison.Roof.mk apex left map cover) (cube_comp attached right first next)

private theorem roof_congruent {degree : Nat} (roof : (ranked attached rank X Y).Obj)
    {first next : CubeSub rank degree} (same : CubeEquivalent first next) :
    (readRank attached first).obj roof = (readRank attached next).obj roof := by
  rcases roof with ⟨apex, left, right, cover⟩
  exact congrArg (fun map => SignatureRankedRoofComparison.Roof.mk apex left map cover) (cube_congruent attached right same)

private theorem rankedSimplex_ext {m : Nat} {first next : Nerve.Simplex (ranked attached rank X Y) m}
    (objects : first.obj = next.obj)
    (edges : ∀ {a b} (edge : (Nerve.ordinal m).Hom a b), HEq (first.map edge).value (next.map edge).value) :
    first = next := by
  cases first with
  | mk firstObj firstMap firstId firstComp =>
    cases next with
    | mk nextObj nextMap nextId nextComp =>
      cases objects
      have maps : @firstMap = @nextMap := by
        funext a b arrow
        exact SignatureRankedRoofComparison.Refinement.ext (eq_of_heq (edges arrow))
      cases maps
      rfl

/-- The original chains of genuine ranked roofs form a presheaf in the
exterior cube. The simplicial length is held fixed. -/
def rankedNerve (X Y : Model attached) (m : Nat) : Context.{u} where
  At rank := Nerve.Simplex (ranked attached rank X Y) m
  restrict value sub := Nerve.map (readRank attached sub) value
  identity value := by
    apply rankedSimplex_ext attached
    · funext i
      exact roof_id attached (value.obj i)
    · intro a b edge
      exact heq_of_eq (cube_id attached (value.map edge).value)
  compose value first next := by
    apply rankedSimplex_ext attached
    · funext i
      exact roof_comp attached (value.obj i) first next
    · intro a b edge
      exact heq_of_eq (cube_comp attached (value.map edge).value first next)
  congruent := by
    intro rank degree value first next same
    apply rankedSimplex_ext attached
    · funext i
      exact roof_congruent attached (value.obj i) same
    · intro a b edge
      exact heq_of_eq (cube_congruent attached (value.map edge).value same)

private abbrev readSections {degree : Nat} (sub : CubeSub rank degree) :=
  SignatureRankedSectionedRoofNerve.restrictFunctor (Marked attached) (substitution attached sub) X Y

/-- The sectioned chains vary with the same actual cube substitutions
as the unsectioned roofs and their refinements. -/
def sectionedNerve (X Y : Model attached) (m : Nat) : Context.{u} where
  At rank := Nerve.Simplex (sectioned attached rank X Y) m
  restrict value sub := Nerve.map (readSections attached sub) value
  identity value := by
    apply SignatureRankedSectionedRoofNerve.simplex_ext
    · funext i
      exact SignatureRankedSectionedRoofNerve.SectionedRoof.ext (roof_id attached (value.obj i).roof)
        (heq_of_eq (cube_id attached (value.obj i).chosen.value))
    · intro a b edge
      exact heq_of_eq (cube_id attached (value.map edge).underlying.value)
  compose value first next := by
    apply SignatureRankedSectionedRoofNerve.simplex_ext
    · funext i
      exact SignatureRankedSectionedRoofNerve.SectionedRoof.ext (roof_comp attached (value.obj i).roof first next)
        (heq_of_eq (cube_comp attached (value.obj i).chosen.value first next))
    · intro a b edge
      exact heq_of_eq (cube_comp attached (value.map edge).underlying.value first next)
  congruent := by
    intro rank degree value first next same
    apply SignatureRankedSectionedRoofNerve.simplex_ext
    · funext i
      exact SignatureRankedSectionedRoofNerve.SectionedRoof.ext (roof_congruent attached (value.obj i).roof same)
        (heq_of_eq (cube_congruent attached (value.obj i).chosen.value same))
    · intro a b edge
      exact heq_of_eq (cube_congruent attached (value.map edge).underlying.value same)

def forgetNerve (X Y : Model attached) (m : Nat) :
    Map (sectionedNerve attached X Y m) (rankedNerve attached X Y m) where
  apply value := Nerve.map (SignatureRankedSectionedRoofNerve.forget (cotensorAlgebra attached _) (Marked attached) X Y) value
  natural _ _ := rfl

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentSectionedRoofNerve
