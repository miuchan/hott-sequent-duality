import CubicalSignatureNativePrefixUniversePathSquares
import CubicalSignatureNativeGeneratedPathReversal
import CubicalSignatureNativeMixedPrefixes

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniversePathReversal

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow)
open SignatureNativePrefixUniversePaths
  (apex line sourceFamily readSource lowerCap lowerCap_over lowerCap_reads lifted
    trajectory trajectory_projects trajectory_lower trajectory_upper trajectory_graph left right graph graph_left graph_right)
open SignatureNativePrefixUniversePathSquares.Square (arrow_ext)
open SignatureNativeGuardedPathReversal (reversePath reversePath_map)
open SignatureNativeGeneratedPathReversal (Reverses)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open BrownMappingPaths (paths endpoint applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {S : Shape P}

private abbrev oldPath (X : Model S) := P (C.id X.old)
private abbrev reflexive (X : Model S) := Arrow.id X

/-- The chosen earlier reversal reverses the actual old arity motion
    and interchanges its two endpoint reads. -/
structure Reversal (X : Model S) where
  flip : C.Hom (oldPath X).apex (oldPath X).apex
  involutive : C.thenDo flip flip = C.id (oldPath X).apex
  atLeft : C.thenDo flip (oldPath X).left = (oldPath X).right
  arity : Reverses (C.id X.old) flip S

namespace Reversal

variable {X : Model S} (reversal : Reversal X)

private theorem old_right :
    C.thenDo reversal.flip (oldPath X).right = (oldPath X).left :=
  (congrArg (C.thenDo reversal.flip) reversal.atLeft.symm).trans
    ((C.assoc _ _ _).symm.trans
      ((congrArg (fun arrow => C.thenDo arrow (oldPath X).left) reversal.involutive).trans (C.id_then _)))

private abbrev parameter := (apex (reflexive X)).projection.thenMap (S.change reversal.flip)
private abbrev selectedSource := (right (reflexive X)).value.value
private abbrev whole := (trajectory (reflexive X)).thenMap (reversePath X.total)

private theorem stage_fit {d : Nat} (point : (apex (reflexive X)).total.At d) :
    X.projection.apply ((selectedSource (X := X)).apply point) =
      (S.change (oldPath X).left).apply ((parameter reversal).apply point) := by
  have common := (S.change_comp reversal.flip (oldPath X).left).symm.trans (congrArg S.change reversal.atLeft)
  exact ((right (reflexive X)).value.over point).trans
    (congrArg (fun map => map.apply ((apex (reflexive X)).projection.apply point)) common).symm

private abbrev sourceLift := X.family.family.reindexLift (S.change (oldPath X).left)

private def stage : Map (apex (reflexive X)).total (sourceFamily (reflexive X)).family.total :=
  liftMap (sourceLift (X := X)) (parameter reversal) (selectedSource (X := X)) (stage_fit reversal)

private theorem stage_over {d : Nat} (point : (apex (reflexive X)).total.At d) :
    (sourceFamily (reflexive X)).family.projection.apply ((stage reversal).apply point) = (parameter reversal).apply point :=
  (sourceLift (X := X)).lift_parameter _ _ (stage_fit reversal point)

private theorem stage_reads {d : Nat} (point : (apex (reflexive X)).total.At d) :
    (readSource (reflexive X)).apply ((stage reversal).apply point) = (selectedSource (X := X)).apply point :=
  (sourceLift (X := X)).lift_value _ _ (stage_fit reversal point)

private theorem whole_over {d : Nat} (point : (apex (reflexive X)).total.At d) :
    ((whole (X := X)).apply point).1 = (line (reflexive X)).line ((stage reversal).apply point) :=
  (X.projection.natural ((trajectory (reflexive X)).apply point) (reverseLineSub d)).symm.trans
    ((congrArg ((S.space X.old).restrict · (reverseLineSub d))
        (congrArg (fun map => map.apply point) (trajectory_projects (reflexive X)))).trans
      ((congrArg (fun map => map.apply ((apex (reflexive X)).projection.apply point)) reversal.arity).symm.trans
        (congrArg (S.motion (C.id X.old)).apply (stage_over reversal point)).symm))

private theorem whole_lower {d : Nat} (point : (apex (reflexive X)).total.At d) :
    (endpoint X.total false).apply ((whole (X := X)).apply point) =
      ((line (reflexive X)).endInclude X.family false).value.apply
        ((lowerCap (reflexive X)).apply ((stage reversal).apply point)) :=
  (restrict_reverseLine_close X.total ((trajectory (reflexive X)).apply point) false).trans
    ((congrArg (fun map => map.apply point) (trajectory_upper (reflexive X))).trans
      ((stage_reads reversal point).symm.trans
        (lowerCap_reads (reflexive X) ((stage reversal).apply point)).symm))

private abbrev namePath :=
  (SignatureNativeMovingLowerPaths.nameMap (line (reflexive X)) X.family (lowerCap (reflexive X)) (lowerCap_over (reflexive X))
    (stage reversal) (whole (X := X)) (whole_over reversal) (whole_lower reversal)).value

private abbrev flatten {d : Nat} (point : (lifted (reflexive X)).family.total.At d) : (apex (reflexive X)).total.At d :=
  ⟨point.1.1, ⟨point.1.2, point.2⟩⟩

/-- Reverse the actual declared path by naming its old upper point
    and retaining the complete reversed trajectory. -/
def lift : Arrow (apex (reflexive X)) (apex (reflexive X)) where
  old := reversal.flip
  value := ⟨⟨fun point => flatten ((namePath reversal).apply point),
    fun point sub => congrArg (fun named : (lifted (reflexive X)).family.total.At _ => flatten named)
      ((namePath reversal).natural point sub)⟩, stage_over reversal⟩

theorem lift_left : reversal.lift.thenMap (left (reflexive X)) = right (reflexive X) :=
  Arrow.ext reversal.atLeft (Map.equal_of_apply_eq (stage_reads reversal))

theorem lift_trajectory :
    reversal.lift.value.value.thenMap (trajectory (reflexive X)) = whole (X := X) :=
  Map.equal_of_apply_eq (SignatureNativeMovingLowerPaths.nameMap_trajectory (line (reflexive X)) X.family
    (lowerCap (reflexive X)) (lowerCap_over (reflexive X)) (stage reversal) (whole (X := X))
    (whole_over reversal) (whole_lower reversal))

theorem lift_right : reversal.lift.thenMap (right (reflexive X)) = left (reflexive X) := by
  apply Arrow.ext (old_right reversal)
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply (reversal.lift.value.value.apply point)) (trajectory_upper (reflexive X))).symm.trans
    ((congrArg (endpoint X.total true).apply
      (congrArg (fun map : Map (apex (reflexive X)).total (paths X.total) => map.apply point) (lift_trajectory reversal))).trans
      ((restrict_reverseLine_close X.total ((trajectory (reflexive X)).apply point) true).trans
        (congrArg (fun map => map.apply point) (trajectory_lower (reflexive X)))))

theorem lift_involutive : reversal.lift.thenMap reversal.lift = Arrow.id (apex (reflexive X)) := by
  apply arrow_ext (g := reflexive X) reversal.involutive
  · apply Arrow.ext
    · exact congrArg (fun arrow => C.thenDo arrow (oldPath X).left) reversal.involutive
    · apply Map.equal_of_apply_eq
      intro d point
      exact (congrArg (fun arrow => arrow.value.value.apply (reversal.lift.value.value.apply point))
        (lift_left reversal)).trans
        (congrArg (fun arrow => arrow.value.value.apply point) (lift_right reversal))
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => map.apply (reversal.lift.value.value.apply point)) (lift_trajectory reversal)).trans
      ((congrArg (fun map : Map (apex (reflexive X)).total (paths X.total) => (reversePath X.total).apply (map.apply point))
        (lift_trajectory reversal)).trans (restrict_reverseLine_twice X.total ((trajectory (reflexive X)).apply point)))

def liftInverse : Inverse (E := SignatureNativePrefixUniverseModels.category S) reversal.lift :=
  ⟨reversal.lift, lift_involutive reversal, lift_involutive reversal⟩

/-- Reversal of the newly declared whole trajectory is the exact
    arity reversal of its declared total. -/
theorem declaredTotal_reverses :
    Reverses (P := SignatureNativePrefixUniverseShapes.paths S) (reflexive X) reversal.lift
      (SignatureNativePrefixUniverseShapes.declaredTotal S) :=
  lift_trajectory reversal

theorem weaken_reverses {T : Shape P} (previous : Reverses (C.id X.old) reversal.flip T) :
    Reverses (P := SignatureNativePrefixUniverseShapes.paths S) (reflexive X) reversal.lift
      (SignatureNativePrefixUniverseShapes.weaken S T) :=
  previous

/-- If the constant graph is fixed by the old reversal, the actual
    constant graph in the declared universe is fixed as well. -/
theorem lift_graph (oldGraph : C.thenDo (oldPath X).graph reversal.flip = (oldPath X).graph) :
    (graph (reflexive X)).thenMap reversal.lift = graph (reflexive X) := by
  apply arrow_ext (g := reflexive X) oldGraph
  · apply Arrow.ext (congrArg (fun map => C.thenDo map (oldPath X).left) oldGraph)
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun arrow => arrow.value.value.apply ((graph (reflexive X)).value.value.apply point))
      (lift_left reversal)).trans
      (congrArg (fun arrow => arrow.value.value.apply point)
        ((graph_right (reflexive X)).trans (graph_left (reflexive X)).symm))
  · apply Map.equal_of_apply_eq
    intro d point
    let route := trajectory (reflexive X)
    let read := (graph (reflexive X)).value.value
    have constant : route.apply (read.apply point) = X.total.restrict point CubeSub.weaken :=
      congrArg (fun map : Map X.total (paths X.total) => map.apply point) (trajectory_graph (reflexive X))
    exact (congrArg (fun map : Map (apex (reflexive X)).total (paths X.total) => map.apply (read.apply point))
      (lift_trajectory reversal)).trans
      ((congrArg (reversePath X.total).apply constant).trans
        (((X.total.compose point CubeSub.weaken (reverseLineSub d)).trans
          (congrArg (X.total.restrict point) (reverseLine_weaken d))).trans constant.symm))

/-- Old naturality and exact square motion imply naturality of the
    reversal on the full selected universe path. -/
theorem lift_natural {Y : Model S} {move : Arrow X Y} (next : Reversal Y)
    (square : SignatureNativePrefixUniversePathSquares.Square (f := reflexive X) (g := reflexive Y) move move)
    (commutes : (reflexive X).thenMap move = move.thenMap (reflexive Y))
    (natural : C.thenDo reversal.flip square.old = C.thenDo square.old next.flip) :
    reversal.lift.thenMap (square.lift commutes) = (square.lift commutes).thenMap next.lift := by
  apply arrow_ext (g := reflexive Y) natural
  · apply Arrow.ext (congrArg (fun arrow => C.thenDo arrow (oldPath Y).left) natural)
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun arrow => arrow.value.value.apply (reversal.lift.value.value.apply point))
      (square.lift_left commutes)).trans
      ((congrArg (fun arrow => move.value.value.apply (arrow.value.value.apply point)) (lift_left reversal)).trans
        ((congrArg (fun arrow => arrow.value.value.apply point) (square.lift_right commutes)).symm.trans
          (congrArg (fun arrow => arrow.value.value.apply ((square.lift commutes).value.value.apply point))
            (lift_left next)).symm))
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map : Map (apex (reflexive X)).total (paths Y.total) =>
      map.apply (reversal.lift.value.value.apply point)) (square.lift_trajectory commutes)).trans
      ((congrArg move.value.value.apply
        (congrArg (fun map : Map (apex (reflexive X)).total (paths X.total) => map.apply point)
          (lift_trajectory reversal))).trans
        ((congrArg (fun map : Map (paths X.total) (paths Y.total) => map.apply ((trajectory (reflexive X)).apply point))
          (reversePath_map move.value.value)).trans
          ((congrArg (fun map : Map (apex (reflexive X)).total (paths Y.total) =>
            (reversePath Y.total).apply (map.apply point)) (square.lift_trajectory commutes)).symm.trans
            (congrArg (fun map : Map (apex (reflexive Y)).total (paths Y.total) =>
              map.apply ((square.lift commutes).value.value.apply point)) (lift_trajectory next)).symm)))

end Reversal

open SignatureNativeMixedPrefixes (Prefix)

variable {old : Prefix B} {S' : Shape old.paths} {X' : Model S'} (reversal : Reversal X')

include reversal in
/-- The upper evaluation of the original universe identity path is
    an original mark, by actual reversal of its marked lower leg. -/
theorem upperMarked : (old.adjoinUniverse S').Marked (right (Arrow.id X')) :=
  (reversal.lift_left) ▸ (old.adjoinUniverse S').composeMarked
    ((old.adjoinUniverse S').isoMarked reversal.liftInverse)
    ((old.adjoinUniverse S').leftMarked (Arrow.id X'))

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniversePathReversal
