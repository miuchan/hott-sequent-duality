import CubicalSignatureNativePrefixExactExpressions

namespace NatCubical.Glue.Sections.SignatureNativeGeneratedPathSquares

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixArityLimits (pathShape product productProjection pullback)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixTables (tabulate)
open SignatureNativeArityMotionPaths (pathMotion motion_precompose motion_postcompose)
open NatCubical.DependentVectors (pathArgument)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {X Y X' Y' : C.Obj} (f : C.Hom X Y) (g : C.Hom X' Y') (target : C.Hom Y Y')
  (apex : C.Hom (P f).apex (P g).apex)

/-- Compatibility tests the whole chosen trajectory along the actual
    old apex map, before any signed evaluation. -/
def Compatible (S : Shape P) : Prop :=
  (S.change apex).thenMap (S.motion g) = (S.motion f).thenMap (applyPaths (S.change target))

variable {f g target apex}

/-- A motion square can be checked by an original whole-motion reading. -/
theorem observe {S T : Shape P} (observe : Morphism S T)
    (commutes : Compatible f g target apex T) :
    ((S.change apex).thenMap (S.motion g)).thenMap (applyPaths (observe.map Y')) =
      ((S.motion f).thenMap (applyPaths (S.change target))).thenMap (applyPaths (observe.map Y')) :=
  (congrArg (S.change apex).thenMap (observe.preserves g).symm).trans
    ((congrArg (fun map => map.thenMap (T.motion g)) (observe.natural apex).symm).trans
      ((congrArg (observe.map (P f).apex).thenMap commutes).trans
        ((congrArg (fun map => map.thenMap (applyPaths (T.change target))) (observe.preserves f)).trans
          (congrArg (S.motion f).thenMap (congrArg applyPaths (observe.natural target))))))

private theorem pathCompatible {S : Shape P} (fit : Compatible f g target apex S) :
    Compatible f g target apex (pathShape S) :=
  (motion_precompose (S.change apex) (S.motion g)).symm.trans
    ((congrArg pathMotion fit).trans (motion_postcompose (S.motion f) (S.change target)))

private theorem productCompatible {J : Type u} (S : J → Shape P)
    (fit : ∀ j, Compatible f g target apex (S j)) : Compatible f g target apex (product S) := by
  apply Map.equal_of_apply_eq
  intro d point
  funext j
  exact congrArg (fun map => map.apply point) (observe (productProjection S j) (fit j))

private theorem pullbackCompatible {L R D : Shape P} (l : Morphism L D) (r : Morphism R D)
    (left : Compatible f g target apex L) (right : Compatible f g target apex R) :
    Compatible f g target apex (pullback l r) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (observe (SignatureNativePrefixArityLimits.left l r) left))
    (congrArg (fun map => map.apply point) (observe (SignatureNativePrefixArityLimits.right l r) right)))

private theorem guardCompatible {S : Shape P} {K : Context.{u}} (parameter : Morphism S (external P K))
    (face : CofibrantParameterFace Cofibrations.original K) (fit : Compatible f g target apex S) :
    Compatible f g target apex (guardShape S parameter face) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (congrArg (fun map => map.apply point)
    (observe (guardInclusion S parameter face) fit))

private theorem tableCompatible {L : Shape P} {Q K : Context.{u}} (slots : Map Q K)
    (coordinate : Morphism L (external P Q)) (fit : Compatible f g target apex L) :
    Compatible f g target apex (tabulate slots coordinate) := by
  apply Map.equal_of_apply_eq
  intro d table
  refine Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext ?_))
  intro e probe slot shown
  let original := table.2.apply (BoundSides.CubeSub.weaken.thenDo probe) slot
    (shown.trans (K.compose table.1 BoundSides.CubeSub.weaken probe))
  let tick := pathArgument (probe 0)
  change (L.space Y').restrict ((L.motion g).apply ((L.change apex).apply original)) tick =
    (L.change target).apply ((L.space Y).restrict ((L.motion f).apply original) tick)
  exact (congrArg ((L.space Y').restrict · tick) (congrArg (fun map => map.apply original) fit)).trans
    ((L.change target).natural ((L.motion f).apply original) tick)

/-- Every generated arity respects the actual old path square once the
    literal index and total trajectories do. This includes dependent
    tables, where each generalized external slot is retained. -/
theorem generated (index : Compatible f g target apex (indices P)) (total : Compatible f g target apex (totals P)) :
    ∀ {S : Shape P}, Generated P S → Compatible f g target apex S
  | _, .index => index
  | _, .total => total
  | _, .fixed _ => rfl
  | _, .paths body => pathCompatible (generated index total body)
  | _, .products S parts => productCompatible S fun j => generated index total (parts j)
  | _, .compatible l r left right _ => pullbackCompatible l r (generated index total left) (generated index total right)
  | _, .table slots coordinate body => tableCompatible slots coordinate (generated index total body)
  | _, .guard parameter face body => guardCompatible parameter face (generated index total body)

end
end NatCubical.Glue.Sections.SignatureNativeGeneratedPathSquares
