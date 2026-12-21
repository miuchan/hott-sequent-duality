import CubicalSignatureNativePrefixArityLimits

namespace NatCubical.Glue.Sections.SignatureNativePrefixPathConnections

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism constantMorphism pathMorphism pullback)
open SignatureNativeArityMotionPaths (pathMotion)
open SignatureNativeArityMotionPullbacks (pairPaths)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths)
open SquareAxes (swapFresh)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

/-- The connection deforms the inner path by meeting its coordinate with
    a new independent time coordinate. -/
def meetPath (A : Context.{u}) : Map (paths A) (paths (paths A)) where
  apply {d} line := A.restrict line (Connection.diagonal d)
  natural {d e} line sub :=
    (A.compose line (Connection.diagonal d) sub.lift.lift).trans
      ((congrArg (A.restrict line) (Connection.diagonal_lift sub)).trans
        (A.compose line sub.lift (Connection.diagonal e)).symm)

private theorem meet_axes (d : Nat) :
    ((Connection.diagonal d).lift.thenDo (swapFresh (d+1))).thenDo (swapFresh d).lift =
      (swapFresh d).thenDo (Connection.diagonal (d+1)) := by
  funext axis
  exact Fin.cases rfl (fun next => Fin.cases rfl (fun _ => rfl) next) axis

private theorem meet_outer {A D : Context.{u}} (move : Map A (paths D)) :
    (meetPath A).thenMap (pathMotion (pathMotion move)) =
      (pathMotion move).thenMap (applyPaths (meetPath D)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let name := move.apply point
  change D.restrict (D.restrict (move.apply (A.restrict point (Connection.diagonal d))) (swapFresh (d+1)))
      (swapFresh d).lift = D.restrict (D.restrict name (swapFresh d)) (Connection.diagonal (d+1))
  exact (congrArg (fun value => D.restrict (D.restrict value (swapFresh (d+1))) (swapFresh d).lift)
      (move.natural point (Connection.diagonal d)).symm).trans
    ((D.compose (D.restrict name (Connection.diagonal d).lift) (swapFresh (d+1)) (swapFresh d).lift).trans
      ((D.compose name (Connection.diagonal d).lift ((swapFresh (d+1)).thenDo (swapFresh d).lift)).trans
        ((congrArg (D.restrict name) (cube_compose (Connection.diagonal d).lift (swapFresh (d+1)) (swapFresh d).lift).symm).trans
          ((congrArg (D.restrict name) (meet_axes d)).trans
            (D.compose name (swapFresh d) (Connection.diagonal (d+1))).symm))))

/-- The connection on a relative path commutes with the independent
    exterior model motion. No choice of a fill is involved. -/
def connection (A : Shape P) : Morphism (pathShape A) (pathShape (pathShape A)) where
  map X := meetPath (A.space X)
  natural f := Map.equal_of_apply_eq fun point => ((A.change f).natural point (Connection.diagonal _)).symm
  preserves f := meet_outer (A.motion f)

private theorem lower_time (d : Nat) :
    CubeEquivalent ((Connection.diagonal d).thenDo (CubeSub.close false : CubeSub (d+1) d).lift)
      ((CubeSub.close false : CubeSub (d+1) d).thenDo CubeSub.weaken) := by
  intro axis valuation
  refine Fin.cases ?_ (fun _ => rfl) axis
  change (valuation (0, true) && false) = false
  exact Bool.and_false _

theorem connection_false (A : Shape P) :
    (connection A).thenMap (endpointMorphism (pathShape A) false) =
      (endpointMorphism A false).thenMap (constantMorphism A) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let E := A.space X
  exact (E.compose point (Connection.diagonal d) (CubeSub.close false).lift).trans
    ((E.congruent point (lower_time d)).trans (E.compose point (CubeSub.close false) CubeSub.weaken).symm)

theorem connection_true (A : Shape P) :
    (connection A).thenMap (endpointMorphism (pathShape A) true) = Morphism.id (pathShape A) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let E := A.space X
  exact (E.compose point (Connection.diagonal d) (CubeSub.close true).lift).trans
    ((E.congruent point Connection.diagonal_close_lift_upper).trans (E.identity point))

theorem connection_inner_lower (A : Shape P) :
    (connection A).thenMap (pathMorphism (endpointMorphism A false)) =
      (endpointMorphism A false).thenMap (constantMorphism A) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let E := A.space X
  exact (E.compose point (Connection.diagonal d) (CubeSub.close false)).trans
    ((E.congruent point Connection.diagonal_lower).trans (E.compose point (CubeSub.close false) CubeSub.weaken).symm)

theorem connection_constant (A : Shape P) :
    (constantMorphism A).thenMap (connection A) =
      (constantMorphism A).thenMap (constantMorphism (pathShape A)) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let E := A.space X
  exact (E.compose point CubeSub.weaken (Connection.diagonal d)).trans
    ((congrArg (E.restrict point) (rfl :
      (CubeSub.weaken : CubeSub d (d+1)).thenDo (Connection.diagonal d) = CubeSub.weaken.thenDo CubeSub.weaken.lift)).trans
      (E.compose point CubeSub.weaken CubeSub.weaken.lift).symm)

theorem connection_natural {A D : Shape P} (f : Morphism A D) :
    (connection A).thenMap (pathMorphism (pathMorphism f)) = (pathMorphism f).thenMap (connection D) :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point => ((f.map X).natural point (Connection.diagonal _)).symm)

variable {L R D T : Shape P} (a : Morphism L D) (b : Morphism R D)
  (first : Morphism T (pathShape L)) (next : Morphism T (pathShape R))
  (agrees : first.thenMap (pathMorphism a) = next.thenMap (pathMorphism b))

/-- The whole axes of two compatible paths determine a path in the
    original pullback, with its full exterior mapping-path motion. -/
def pair : Morphism T (pathShape (pullback a b)) where
  map X := pairPaths (a.map X) (b.map X) (first.map X) (next.map X) (congrArg (fun m => m.map X) agrees)
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (first.natural f)) (congrArg (fun map => map.apply point) (next.natural f)))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (first.preserves f)) (congrArg (fun map => map.apply point) (next.preserves f)))

end
end NatCubical.Glue.Sections.SignatureNativePrefixPathConnections
