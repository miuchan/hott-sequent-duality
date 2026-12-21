import CubicalSignatureNativePointedEndpointFilling
import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.SignatureUniformCancellation

open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)

universe u

noncomputable section

variable {U V W : Presheaf.{u}} (f : Map U V) (g : Map V W)
  (composite : UniformFillers (over := f.thenMap g) Cofibrations.original)
  (projection : UniformFillers (over := g) Cofibrations.original)

variable {d : Nat} (goal : V.At d) {face : Extent d}
  (wall : Partial U face) (over : CubeLifting.OnCube f goal wall) (allowed : Cofibrations.original.allows face)

include over in
private theorem compositeOver : CubeLifting.OnCube (f.thenMap g) (g.apply goal) wall :=
  fun sub visible => (congrArg g.apply (over sub visible)).trans (g.natural goal sub).symm

private abbrev picked := composite.lifts face allowed (g.apply goal) wall (compositeOver f g goal wall over)

private theorem filler_eq {A B : Presheaf.{u}} {map : Map A B} (uniform : UniformFillers (over := map) Cofibrations.original)
    {d : Nat} {extent : Extent d} {point next : B.At d} {wall wall' : Partial A extent}
    (same : point = next) (boundary : wall = wall')
    (valid : Cofibrations.original.allows extent) (over : CubeLifting.OnCube map point wall)
    (over' : CubeLifting.OnCube map next wall') :
    (uniform.lifts extent valid point wall over).value = (uniform.lifts extent valid next wall' over').value := by
  cases same
  cases boundary
  rfl

private theorem picked_pull {e : Nat} (sub : CubeSub d e)
    (restricted : CubeLifting.OnCube f (V.restrict goal sub) (wall.pull sub)) :
    U.restrict (picked f g composite goal wall over allowed).value sub =
      (picked f g composite (V.restrict goal sub) (wall.pull sub) restricted (Cofibrations.original.pull allowed sub)).value := by
  have fits : CubeLifting.OnCube (f.thenMap g) (W.restrict (g.apply goal) sub) (wall.pull sub) :=
    fun next active => (compositeOver f g goal wall over (sub.thenDo next) active).trans (W.compose (g.apply goal) sub next).symm
  exact (composite.natural allowed (g.apply goal) wall (compositeOver f g goal wall over) sub fits).trans
    (filler_eq composite (g.natural goal sub) rfl (Cofibrations.original.pull allowed sub) fits
      (compositeOver f g (V.restrict goal sub) (wall.pull sub) restricted))

private theorem chosen_reads {e : Nat} (sub : CubeSub d e) (visible : face.holds sub) :
    V.restrict (f.apply (picked f g composite goal wall over allowed).value) sub = V.restrict goal sub :=
  (f.natural _ sub).trans ((congrArg f.apply ((picked f g composite goal wall over allowed).agrees sub visible)).trans
    (over sub visible))

private def request : (relativeEnds g).At d :=
  ⟨W.restrict (g.apply goal) CubeSub.weaken,
    fun side => if side then goal else f.apply (picked f g composite goal wall over allowed).value,
    fun side => by
      cases side
      · exact (picked f g composite goal wall over allowed).over.trans
          (restrict_weaken_close W (g.apply goal) false).symm
      · exact (restrict_weaken_close W (g.apply goal) true).symm⟩

private def wallPath (goal : V.At d) (face : Extent d) : Partial (paths V) face where
  value sub _ := V.restrict (V.restrict goal sub) CubeSub.weaken
  natural sub next _ _ :=
    (restrict_weaken_lift V (V.restrict goal sub) next).trans
      (congrArg (V.restrict · CubeSub.weaken) (V.compose goal sub next))
  congruent same _ _ := congrArg (V.restrict · CubeSub.weaken) (V.congruent goal same)

private theorem wallPathOver : CubeLifting.OnCube (relativeEndsMap g)
    (request f g composite goal wall over allowed) (wallPath goal face) := by
  intro e sub visible
  apply RelativeEnds.ext g
  · exact (g.natural (V.restrict goal sub) CubeSub.weaken).symm.trans
      ((congrArg (W.restrict · CubeSub.weaken) (g.natural goal sub).symm).trans
        (restrict_weaken_lift W (g.apply goal) sub).symm)
  · funext side
    cases side
    · exact (restrict_weaken_close V (V.restrict goal sub) false).trans
        (chosen_reads f g composite goal wall over allowed sub visible).symm
    · exact restrict_weaken_close V (V.restrict goal sub) true

private abbrev travelled := (relativeEndsUniform g projection).lifts face allowed
  (request f g composite goal wall over allowed) (wallPath goal face) (wallPathOver f g composite goal wall over allowed)

private theorem end_reads (side : Bool) : V.restrict (travelled f g composite projection goal wall over allowed).value (CubeSub.close side) =
    (request f g composite goal wall over allowed).point side :=
  congrArg (fun item : (relativeEnds g).At d => item.point side) (travelled f g composite projection goal wall over allowed).over

private def box : Box f d where
  parameter := (travelled f g composite projection goal wall over allowed).value
  extent := face
  cap := (picked f g composite goal wall over allowed).value
  side := wall.constantWall
  capAt := (end_reads f g composite projection goal wall over allowed false).symm
  sideAt sub visible :=
    (f.natural (wall.value sub visible) CubeSub.weaken).symm.trans
      ((congrArg (V.restrict · CubeSub.weaken) (over sub visible)).trans
        ((travelled f g composite projection goal wall over allowed).agrees sub visible).symm)
  lower sub visible := (restrict_weaken_close U (wall.value sub visible) false).trans
    ((picked f g composite goal wall over allowed).agrees sub visible).symm

private theorem request_pull {e : Nat} (sub : CubeSub d e)
    (restricted : CubeLifting.OnCube f (V.restrict goal sub) (wall.pull sub)) :
    (relativeEnds g).restrict (request f g composite goal wall over allowed) sub =
      request f g composite (V.restrict goal sub) (wall.pull sub) restricted (Cofibrations.original.pull allowed sub) := by
  apply RelativeEnds.ext g
  · exact (restrict_weaken_lift W (g.apply goal) sub).trans
      (congrArg (W.restrict · CubeSub.weaken) (g.natural goal sub))
  · funext side
    cases side
    · exact (f.natural (picked f g composite goal wall over allowed).value sub).trans
        (congrArg f.apply (picked_pull f g composite goal wall over allowed sub restricted))
    · rfl

private theorem wallPath_pull {e : Nat} (sub : CubeSub d e) :
    (wallPath goal face).pull sub = wallPath (V.restrict goal sub) (face.pull sub) := by
  apply eq_of_heq
  apply Partial.values_heq rfl
  intro k next first second
  exact congrArg (V.restrict · CubeSub.weaken) (V.compose goal sub next).symm

private theorem travelled_pull {e : Nat} (sub : CubeSub d e)
    (restricted : CubeLifting.OnCube f (V.restrict goal sub) (wall.pull sub)) :
    V.restrict (travelled f g composite projection goal wall over allowed).value sub.lift =
      (travelled f g composite projection (V.restrict goal sub) (wall.pull sub) restricted
        (Cofibrations.original.pull allowed sub)).value := by
  let output := relativeEndsUniform g projection
  let req := request f g composite goal wall over allowed
  let data := wallPath goal face
  have fits : CubeLifting.OnCube (relativeEndsMap g) ((relativeEnds g).restrict req sub) (data.pull sub) :=
    fun next active => ((wallPathOver f g composite goal wall over allowed) (sub.thenDo next) active).trans
      ((relativeEnds g).compose req sub next).symm
  exact (output.natural allowed req data (wallPathOver f g composite goal wall over allowed) sub fits).trans
    (filler_eq output (request_pull f g composite goal wall over allowed sub restricted) (wallPath_pull goal (face := face) sub)
      (Cofibrations.original.pull allowed sub) fits
      (wallPathOver f g composite (V.restrict goal sub) (wall.pull sub) restricted (Cofibrations.original.pull allowed sub)))

private theorem box_pull {e : Nat} (sub : CubeSub d e)
    (restricted : CubeLifting.OnCube f (V.restrict goal sub) (wall.pull sub)) :
    (box f g composite projection goal wall over allowed).pull sub =
      box f g composite projection (V.restrict goal sub) (wall.pull sub) restricted (Cofibrations.original.pull allowed sub) := by
  apply Box.ext_components
  · exact travelled_pull f g composite projection goal wall over allowed sub restricted
  · rfl
  · exact picked_pull f g composite goal wall over allowed sub restricted
  · intro k next a b
    rfl

/-- If the projection and the composite have original uniform lifts,
    a relative Kan map itself has original uniform lifts. Correct the
    preliminary composite lift along a path in the projection fibre,
    holding the full prescribed face constant during the correction. -/
def cancel (kan : Kan Cofibrations.original f) : UniformFillers (over := f) Cofibrations.original where
  lifts _ allowed goal wall over :=
    let chosen := box f g composite projection goal wall over allowed
    ⟨kan.compose chosen allowed, (kan.atUpper chosen allowed).trans (end_reads f g composite projection goal wall over allowed true),
      fun sub visible => (kan.onSide chosen allowed sub visible).trans (restrict_weaken_close U (wall.value sub visible) true)⟩
  natural allowed goal wall over sub restricted :=
    (kan.natural (box f g composite projection goal wall over allowed) allowed sub).trans
      (kan.compose_equal (box_pull f g composite projection goal wall over allowed sub restricted) _ _)

end
end NatCubical.Glue.Sections.SignatureUniformCancellation
