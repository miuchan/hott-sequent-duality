import CubicalSignatureNativeGeneratedPathSquares
import CubicalSignatureNativeGuardedPathReversal

namespace NatCubical.Glue.Sections.SignatureNativeGeneratedPathReversal

open BoundSides (CubeSub)
open SquareAxes (swapFresh)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixArityLimits (pathShape product productProjection pullback)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixTables (tabulate)
open SignatureNativeArityMotionPaths (pathMotion motion_precompose)
open SignatureNativeGuardedPathReversal (reversePath reversePath_map)
open NatCubical.DependentVectors (pathArgument)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {X Y : C.Obj} (f : C.Hom X Y) (flip : C.Hom (P f).apex (P f).apex)

/-- Reading the original arity's complete motion after the old
    reversal reverses exactly the path coordinate of that motion. -/
def Reverses (S : Shape P) : Prop :=
  (S.change flip).thenMap (S.motion f) = (S.motion f).thenMap (reversePath (S.space Y))

variable {f flip}

/-- Reversal commutes with every original whole-motion reading. -/
theorem observe {S T : Shape P} (observe : Morphism S T)
    (commutes : Reverses f flip T) :
    ((S.change flip).thenMap (S.motion f)).thenMap (applyPaths (observe.map Y)) =
      ((S.motion f).thenMap (reversePath (S.space Y))).thenMap (applyPaths (observe.map Y)) :=
  (congrArg (S.change flip).thenMap (observe.preserves f).symm).trans
    ((congrArg (fun map => map.thenMap (T.motion f)) (observe.natural flip).symm).trans
      ((congrArg (observe.map (P f).apex).thenMap commutes).trans
        ((congrArg (fun map => map.thenMap (reversePath (T.space Y))) (observe.preserves f)).trans
          (congrArg (S.motion f).thenMap (reversePath_map (observe.map Y)).symm))))

private theorem reverse_swap (d : Nat) :
    (reverseLineSub (d+1)).thenDo (swapFresh d) = (swapFresh d).thenDo (reverseLineSub d).lift := by
  funext axis
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) axis

private theorem reverse_motion {U V : Presheaf.{u}} (motion : Map U (paths V)) :
    pathMotion (motion.thenMap (reversePath V)) = (pathMotion motion).thenMap (reversePath (paths V)) :=
  Map.equal_of_apply_eq fun {d} point =>
    (V.compose (motion.apply point) (reverseLineSub (d+1)) (swapFresh d)).trans
      ((congrArg (V.restrict (motion.apply point)) (reverse_swap d)).trans
        (V.compose (motion.apply point) (swapFresh d) (reverseLineSub d).lift).symm)

private theorem pathReversal {S : Shape P} (fit : Reverses f flip S) : Reverses f flip (pathShape S) :=
  (motion_precompose (S.change flip) (S.motion f)).symm.trans
    ((congrArg pathMotion fit).trans (reverse_motion (S.motion f)))

private theorem productReversal {J : Type u} (S : J → Shape P)
    (fit : ∀ j, Reverses f flip (S j)) : Reverses f flip (product S) := by
  apply Map.equal_of_apply_eq
  intro d point
  funext j
  exact congrArg (fun map => map.apply point) (observe (productProjection S j) (fit j))

private theorem pullbackReversal {L R D : Shape P} (l : Morphism L D) (r : Morphism R D)
    (left : Reverses f flip L) (right : Reverses f flip R) : Reverses f flip (pullback l r) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (observe (SignatureNativePrefixArityLimits.left l r) left))
    (congrArg (fun map => map.apply point) (observe (SignatureNativePrefixArityLimits.right l r) right)))

private theorem guardReversal {S : Shape P} {K : Context.{u}} (parameter : Morphism S (external P K))
    (face : CofibrantParameterFace Cofibrations.original K) (fit : Reverses f flip S) :
    Reverses f flip (guardShape S parameter face) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (congrArg (fun map => map.apply point)
    (observe (guardInclusion S parameter face) fit))

private theorem tableReversal {L : Shape P} {Q K : Context.{u}} (slots : Map Q K)
    (coordinate : Morphism L (external P Q)) (fit : Reverses f flip L) :
    Reverses f flip (tabulate slots coordinate) := by
  apply Map.equal_of_apply_eq
  intro d table
  have sameBase : K.restrict table.1 (CubeSub.weaken : CubeSub d (d+1)) =
      K.restrict (K.restrict table.1 CubeSub.weaken) (reverseLineSub d) :=
    ((K.compose table.1 CubeSub.weaken (reverseLineSub d)).trans
      (congrArg (K.restrict table.1) (reverseLine_weaken d))).symm
  refine Sigma.ext sameBase (DependentProduct.Section.dependent_ext sameBase ?_)
  intro e probe slot shown before
  let after := (reverseLineSub d).thenDo probe
  let left := (CubeSub.weaken : CubeSub d (d+1)).thenDo probe
  let right := (CubeSub.weaken : CubeSub d (d+1)).thenDo after
  have same : right = left := (cube_compose CubeSub.weaken (reverseLineSub d) probe).symm.trans
    (congrArg (fun sub : CubeSub d (d+1) => sub.thenDo probe) (reverseLine_weaken d))
  let original := table.2.apply left slot (shown.trans (K.compose table.1 CubeSub.weaken probe))
  have read : table.2.apply right slot ((before.trans (K.compose _ _ _)).trans (K.compose table.1 CubeSub.weaken after)) = original :=
    table.2.congruent (same ▸ (show CubeEquivalent right right from fun _ _ => rfl)) slot _ _
  have tick : (reverseLineSub e).thenDo (pathArgument (probe 0)) = pathArgument (after 0) := by
    funext axis
    exact Fin.cases rfl (fun _ => rfl) axis
  change (L.space Y).restrict ((L.motion f).apply ((L.change flip).apply original)) (pathArgument (probe 0)) =
    (L.space Y).restrict ((L.motion f).apply (table.2.apply right slot _)) (pathArgument (after 0))
  exact (congrArg ((L.space Y).restrict · (pathArgument (probe 0))) (congrArg (fun map => map.apply original) fit)).trans
    (((L.space Y).compose ((L.motion f).apply original) (reverseLineSub e) (pathArgument (probe 0))).trans
      ((congrArg ((L.space Y).restrict ((L.motion f).apply original)) tick).trans
        (congrArg (fun x => (L.space Y).restrict ((L.motion f).apply x) (pathArgument (after 0))) read.symm)))

/-- Reversal of the two native carrier motions gives reversal for
    all generated arities, including tables over actual external slots. -/
theorem generated (index : Reverses f flip (indices P)) (total : Reverses f flip (totals P)) :
    ∀ {S : Shape P}, Generated P S → Reverses f flip S
  | _, .index => index
  | _, .total => total
  | _, .fixed K => Map.equal_of_apply_eq fun {d} point =>
      ((K.compose point CubeSub.weaken (reverseLineSub d)).trans
        (congrArg (K.restrict point) (reverseLine_weaken d))).symm
  | _, .paths body => pathReversal (generated index total body)
  | _, .products S parts => productReversal S fun j => generated index total (parts j)
  | _, .compatible l r left right _ => pullbackReversal l r (generated index total left) (generated index total right)
  | _, .table slot coordinate body => tableReversal slot coordinate (generated index total body)
  | _, .guard parameter face body => guardReversal parameter face (generated index total body)

end
end NatCubical.Glue.Sections.SignatureNativeGeneratedPathReversal
