import CubicalSignatureBrownMappingPathFibration
import CubicalRussellLines

namespace NatCubical.Glue.Sections.SignatureNativePointedEndpointFilling

open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)

universe u

variable {U A : Presheaf.{u}} (w : Map U A) {d e : Nat} {face : Extent d}
  (base : (relativeEnds w).At d) (boundary : Partial (paths U) face)
  (over : CubeLifting.OnCube (relativeEndsMap w) base boundary)

private abbrev ends (d : Nat) : Extent (d+1) :=
  (Extent.newest d false).union (Extent.newest d true)

private abbrev fullBoundary (face : Extent d) : Extent (d+1) := (ends d).union face.cylinder

private def decideEnds (move : CubeSub (d+1) e) : Decidable ((ends d).holds move) := by
  letI := Extent.newestDecidable false move
  letI := Extent.newestDecidable true move
  exact inferInstanceAs (Decidable ((Extent.newest d false).holds move ∨ (Extent.newest d true).holds move))

private def endpointPart (side : Bool) : Partial U (Extent.newest d side) where
  value move _ := U.restrict (base.point side) (exteriorMap move)
  natural move next _ _ := (U.compose (base.point side) (exteriorMap move) next).trans
    (congrArg (U.restrict (base.point side)) (cube_compose CubeSub.weaken move next))
  congruent same _ _ := U.congruent (base.point side) (same.before CubeSub.weaken)

private def both : Partial U (ends d) :=
  letI {e : Nat} (move : CubeSub (d+1) e) := Extent.newestDecidable false move
  (endpointPart w base false).union (endpointPart w base true) fun move lo hi => (Extent.newest_disjoint move lo hi).elim

private theorem onEnds (side : Bool) (move : CubeSub (d+1) e) (visible : (Extent.newest d side).holds move) :
    (ends d).holds move := by
  cases side
  · exact Or.inl visible
  · exact Or.inr visible

private theorem both_value (side : Bool) (move : CubeSub (d+1) e) (visible : (Extent.newest d side).holds move)
    (active : (ends d).holds move) : (both w base).value move active = U.restrict (base.point side) (exteriorMap move) := by
  letI {f : Nat} (next : CubeSub (d+1) f) := Extent.newestDecidable false next
  cases side
  · exact Partial.union_left (endpointPart w base false) (endpointPart w base true)
      (fun sub lo hi => (Extent.newest_disjoint sub lo hi).elim) move visible
  · exact Partial.union_right (endpointPart w base false) (endpointPart w base true)
      (fun sub lo hi => (Extent.newest_disjoint sub lo hi).elim) move visible

private def wall : Wall U face := ⟨boundary.value, boundary.natural, boundary.congruent⟩

private theorem specialize_end (side : Bool) (move : CubeSub (d+1) e) (visible : (Extent.newest d side).holds move) :
    CubeEquivalent (substituteNewest (move 0)) (CubeSub.close side) := by
  cases side
  · exact substituteNewest_equiv (fun valuation => Extent.newest_evaluates false move visible valuation)
  · exact substituteNewest_equiv (fun valuation => Extent.newest_evaluates true move visible valuation)

include over in
private theorem wall_endpoint (side : Bool) (move : CubeSub (d+1) e) (visible : (Extent.newest d side).holds move)
    (active : face.cylinder.holds move) :
    (wall boundary).lineSection.value move active = U.restrict (base.point side) (exteriorMap move) := by
  have read := congrArg (fun value : RelativeEnds w e => value.point side) (over (exteriorMap move) active)
  exact (U.congruent _ (specialize_end side move visible)).trans read

include over in
private theorem overlap (move : CubeSub (d+1) e) (endFace : (ends d).holds move) (lateral : face.cylinder.holds move) :
    (both w base).value move endFace = (wall boundary).lineSection.value move lateral := by
  rcases endFace with lo | hi
  · exact (both_value w base false move lo _).trans (wall_endpoint w base boundary over false move lo lateral).symm
  · exact (both_value w base true move hi _).trans (wall_endpoint w base boundary over true move hi lateral).symm

private def merged : Partial U (fullBoundary face) :=
  letI {e : Nat} (move : CubeSub (d+1) e) := decideEnds move
  (both w base).union (wall boundary).lineSection (overlap w base boundary over)

private theorem merged_endpoint (side : Bool) (move : CubeSub (d+1) e) (visible : (Extent.newest d side).holds move)
    (active : (fullBoundary face).holds move) :
    (merged w base boundary over).value move active = U.restrict (base.point side) (exteriorMap move) := by
  letI {f : Nat} (next : CubeSub (d+1) f) := decideEnds next
  exact (Partial.union_left (both w base) (wall boundary).lineSection (overlap w base boundary over) move
      (onEnds side move visible)).trans (both_value w base side move visible _)

private theorem merged_wall (move : CubeSub (d+1) e) (visible : face.cylinder.holds move)
    (active : (fullBoundary face).holds move) :
    (merged w base boundary over).value move active = U.restrict (boundary.value (exteriorMap move) visible) (substituteNewest (move 0)) := by
  letI {f : Nat} (next : CubeSub (d+1) f) := decideEnds next
  exact Partial.union_right (both w base) (wall boundary).lineSection (overlap w base boundary over) move visible

private theorem rebuild (move : CubeSub (d+1) e) :
    (exteriorMap move).lift.thenDo (substituteNewest (move 0)) = move := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change ((move old.succ).subst CubeSub.weaken).subst (substituteNewest (move 0)) = move old.succ
  rw [BoundSides.Dimension.subst_compose]
  exact (move old.succ).subst_identity

private theorem merged_fits : CubeLifting.OnCube w base.named (merged w base boundary over) := by
  intro degree move visible
  have endpointFit (side : Bool) (active : (Extent.newest d side).holds move) :
      w.apply ((merged w base boundary over).value move visible) = A.restrict base.named move :=
    (congrArg w.apply (merged_endpoint w base boundary over side move active visible)).trans
      (((w.natural (base.point side) (exteriorMap move)).symm).trans
        ((congrArg (fun point => A.restrict point (exteriorMap move)) (base.atEnd side)).trans
          ((A.compose base.named (CubeSub.close side) (exteriorMap move)).trans
            (A.congruent base.named (Extent.factor_newest side move active)))))
  rcases visible with (lo | hi) | lateral
  · exact endpointFit false lo
  · exact endpointFit true hi
  · let path : U.At (degree+1) := boundary.value (exteriorMap move) lateral
    let evaluate := substituteNewest (move 0)
    have read : w.apply path = A.restrict base.named (exteriorMap move).lift :=
      congrArg (fun ends : RelativeEnds w degree => ends.named) (over (exteriorMap move) lateral)
    exact (congrArg w.apply (merged_wall w base boundary over move lateral (.inr lateral))).trans
      ((w.natural path evaluate).symm.trans ((congrArg (fun cube => A.restrict cube evaluate) read).trans
        ((A.compose _ _ _).trans (congrArg (A.restrict base.named) (rebuild move)))))

private theorem moved_lateral (sub : CubeSub d e) (visible : face.holds sub) : face.cylinder.holds sub.lift := by
  change face.holds (CubeSub.weaken.thenDo sub.lift)
  rw [weaken_lift]
  exact face.stable visible CubeSub.weaken

private theorem syntaxEq {first next : CubeSub d e} (same : first = next) : CubeEquivalent first next :=
  fun index valuation => congrArg (fun name => (name index).erase.eval valuation) same

private theorem merged_lift (sub : CubeSub d e) (visible : face.holds sub) :
    (merged w base boundary over).value sub.lift (.inr (moved_lateral sub visible)) = boundary.value sub visible := by
  let later := face.stable visible CubeSub.weaken
  have actual := (boundary.congruent (syntaxEq (weaken_lift sub)) (moved_lateral sub visible) later).trans
    (boundary.natural sub CubeSub.weaken visible later).symm
  let evaluate := substituteNewest (BoundSides.Dimension.literal (0 : Fin (e+1)) true)
  exact (merged_wall w base boundary over sub.lift (moved_lateral sub visible) _).trans
    ((congrArg (fun cube => U.restrict cube evaluate) actual).trans
      ((U.compose (boundary.value sub visible) CubeSub.weaken.lift evaluate).trans
        ((congrArg (U.restrict (boundary.value sub visible)) (substituteNewest_lift_weaken e)).trans (U.identity _))))

private theorem face_pull (face : Extent d) (change : CubeSub d e) :
    (fullBoundary face).pull change.lift = fullBoundary (face.pull change) := by
  apply Extent.ext_holds
  intro f probe
  have endFace (side : Bool) : (Extent.newest d side).holds (change.lift.thenDo probe) ↔ (Extent.newest e side).holds probe :=
    Iff.of_eq (congrArg (fun extent : Extent (e+1) => extent.holds probe) (Extent.newest_pull_lift side change))
  change (((Extent.newest d false).holds (change.lift.thenDo probe) ∨ (Extent.newest d true).holds (change.lift.thenDo probe)) ∨
    face.holds (exteriorMap (change.lift.thenDo probe))) ↔
      (((Extent.newest e false).holds probe ∨ (Extent.newest e true).holds probe) ∨ face.holds (change.thenDo (exteriorMap probe)))
  rw [exteriorMap_lift]
  exact or_congr (or_congr (endFace false) (endFace true)) Iff.rfl

private theorem merged_pull (change : CubeSub d e)
    (nextOver : CubeLifting.OnCube (relativeEndsMap w) ((relativeEnds w).restrict base change) (boundary.pull change)) :
    HEq ((merged w base boundary over).pull change.lift)
      (merged w ((relativeEnds w).restrict base change) (boundary.pull change) nextOver) := by
  apply Partial.values_heq (face_pull face change)
  intro f probe before after
  let outer := exteriorMap_lift change probe
  let moved := (relativeEnds w).restrict base change
  have endValue (side : Bool) (active : (Extent.newest d side).holds (change.lift.thenDo probe)) :
      ((merged w base boundary over).pull change.lift).value probe before =
        (merged w moved (boundary.pull change) nextOver).value probe after := by
    have accepted : (Extent.newest e side).holds probe :=
      congrArg (fun extent : Extent (e+1) => extent.holds probe) (Extent.newest_pull_lift side change) ▸ active
    exact (merged_endpoint w base boundary over side _ active before).trans
      ((congrArg (U.restrict (base.point side)) outer).trans
        ((U.compose (base.point side) change (exteriorMap probe)).symm.trans
          (merged_endpoint w moved (boundary.pull change) nextOver side probe accepted after).symm))
  rcases before with (lo | hi) | lateral
  · exact endValue false lo
  · exact endValue true hi
  · have accepted : (face.pull change).cylinder.holds probe :=
      congrArg (fun move => face.holds move) outer ▸ lateral
    exact (merged_wall w base boundary over _ lateral (.inr lateral)).trans
      ((congrArg (fun cube => U.restrict cube (substituteNewest (probe 0)))
        (boundary.congruent (syntaxEq outer) lateral accepted)).trans
        (merged_wall w moved (boundary.pull change) nextOver probe accepted after).symm)

private theorem fills_eq (uniform : UniformFillers (over := w) Cofibrations.original)
    {k : Nat} {point : A.At k} {f g : Extent k} {p : Partial U f} {q : Partial U g}
    (faces : f = g) (walls : HEq p q) (first : Cofibrations.original.allows f) (next : Cofibrations.original.allows g)
    (firstOver : CubeLifting.OnCube w point p) (nextOver : CubeLifting.OnCube w point q) :
    (uniform.lifts f first point p firstOver).value = (uniform.lifts g next point q nextOver).value := by
  cases faces
  cases walls
  rfl

private theorem allowedBoundary (allowed : Cofibrations.original.allows face) : Cofibrations.original.allows (fullBoundary face) :=
  Cofibrations.original.union (Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true))
    (Cofibrations.original.pull allowed CubeSub.weaken)

/-- A chosen uniform lift for the original map lifts an entire relative path with
    both specified endpoints and the whole original lateral wall. -/
def relativeEndsUniform (uniform : UniformFillers (over := w) Cofibrations.original) :
    UniformFillers (over := relativeEndsMap w) Cofibrations.original where
  lifts {d} face allowed base boundary over := by
    let filled := uniform.lifts (fullBoundary face) (allowedBoundary allowed) base.named
      (merged w base boundary over) (merged_fits w base boundary over)
    refine ⟨filled.value, RelativeEnds.ext w filled.over ?_, ?_⟩
    · funext side
      let close : CubeSub (d+1) d := CubeSub.close side
      have endFace := Extent.newest_close_active d side
      let visible : (fullBoundary face).holds close := Or.inl (onEnds side close endFace)
      exact (filled.agrees close visible).trans ((merged_endpoint w base boundary over side close endFace visible).trans
        ((congrArg (U.restrict (base.point side)) (weaken_close d side)).trans (U.identity _)))
    · intro e sub visible
      exact (filled.agrees sub.lift (.inr (moved_lateral sub visible))).trans (merged_lift w base boundary over sub visible)
  natural allowed base boundary over sub nextOver := by
    let entire := merged w base boundary over
    have first : CubeLifting.OnCube w base.named entire := merged_fits w base boundary over
    have fits : CubeLifting.OnCube w (A.restrict base.named sub.lift) (entire.pull sub.lift) :=
      fun move visible => (first (sub.lift.thenDo move) visible).trans (A.compose base.named sub.lift move).symm
    exact (uniform.natural (allowedBoundary allowed) base.named entire first sub.lift fits).trans
      (fills_eq w uniform (face_pull _ sub) (merged_pull w base boundary over sub nextOver) _ _ fits
        (merged_fits w ((relativeEnds w).restrict base sub) (boundary.pull sub) nextOver))

end NatCubical.Glue.Sections.SignatureNativePointedEndpointFilling
