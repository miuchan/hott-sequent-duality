import CubicalSignatureInverseFlagFunctors
namespace NatCubical.Glue.Sections.SignatureInverseFlagFunctors
open PrincipalMatching (SortCategory)
open SignatureSubdivisionBoundaryAnchor (Flag inverseShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u v w a b
variable {V : Type u} {precedes : V → V → Prop} {S : SortCategory.{v,w}} {T : SortCategory.{a,b}}
  (F : Functor S T) (source : Data precedes S) (target : Data precedes T)

/-- Prescribed agreement of proper flags and refinements identifies
    the full inverse flag functor after strict rendering. -/
theorem image_eq
    (objects : ∀ i, target.obj i = F.obj (source.obj i))
    (arrows : ∀ {i j} (edge : (inverseShape precedes).Edge i j),
      HEq (target.properMap edge) (F.map (source.properMap edge))) :
    functor target = (functor source).comp F := by
  have read : target = fromFunctor ((functor source).comp F) := by
    apply Data.ext (funext objects)
    intro i j edge
    exact (arrows edge).trans (heq_of_eq
      (congrArg (fun f : S.Hom (source.obj i) (source.obj j) => F.map f) (map_proper source edge).symm))
  exact (congrArg functor read).trans (functor_from ((functor source).comp F))

end NatCubical.Glue.Sections.SignatureInverseFlagFunctors
