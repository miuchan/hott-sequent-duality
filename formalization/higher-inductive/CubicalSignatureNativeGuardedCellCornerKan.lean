import CubicalSignatureNativeGuardedCellCorners

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCellCornerKan

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureAlgebraMapCubes (Parameters)
open SignatureNativePointedChoiceFilling (Cube maps restrict postcompose)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellCorners (Goal corner cornerUniform precompose)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths relativeLower relativeLowerUniform)

universe u

noncomputable section

variable {S C U D : Presheaf.{u}}

/-- Move the newest exterior coordinate into the value of the natural map,
    weakening the source probe in precisely that coordinate. -/
def pathCube {d : Nat} (cube : Cube S U (d+1)) : Cube S (paths U) d where
  apply point := cube.apply (S.restrict point.1 CubeSub.weaken, NamedLine.liftName point.2)
  natural point sub :=
    (cube.natural (S.restrict point.1 CubeSub.weaken, NamedLine.liftName point.2) sub.lift).trans
      (congrArg cube.apply (Prod.ext (restrict_weaken_lift S point.1 sub)
        (NamedLine.liftName_restrict point.2 sub)))

theorem pathCube_end {d : Nat} (cube : Cube S U (d+1)) (side : Bool) :
    (pathCube cube).thenMap (endpoint U side) = restrict cube (CubeSub.close side) := by
  apply Map.equal_of_apply_eq
  intro e point
  exact (cube.natural (S.restrict point.1 CubeSub.weaken, NamedLine.liftName point.2) (CubeSub.close side)).trans
    (congrArg cube.apply (Prod.ext (restrict_weaken_close S point.1 side)
      (NamedLine.liftName_endpoint point.2 side)))

private theorem liftName_map {d e n : Nat} (sub : CubeSub d e) (name : (representable e).At n) :
    (cubeMap sub.lift).apply (NamedLine.liftName name) = NamedLine.liftName ((cubeMap sub).apply name) := by
  induction name using Quot.ind with
  | mk stored =>
    change Quot.mk CubeEquivalent (sub.lift.thenDo stored.lift) =
      Quot.mk CubeEquivalent ((sub.thenDo stored).lift)
    rw [CubeSub.lift_compose]

theorem pathCube_restrict {d e : Nat} (cube : Cube S U (d+1)) (sub : CubeSub d e) :
    pathCube (restrict cube sub.lift) = restrict (pathCube cube) sub :=
  Map.equal_of_apply_eq fun point =>
    congrArg cube.apply (Prod.ext rfl (liftName_map sub point.2))

theorem pathCube_precompose {d : Nat} (along : Map C S) (cube : Cube S U (d+1)) :
    pathCube ((precompose along U).apply cube) = (precompose along (paths U)).apply (pathCube cube) :=
  Map.equal_of_apply_eq fun point =>
    congrArg cube.apply (Prod.ext (along.natural point.1 CubeSub.weaken).symm rfl)

theorem pathCube_postcompose {d : Nat} (f : Map U D) (cube : Cube S U (d+1)) :
    pathCube (cube.thenMap f) = (pathCube cube).thenMap (applyPaths f) :=
  Map.equal_of_apply_eq fun _ => rfl

section Corner

variable (face : CofibrantParameterFace Cofibrations.original S) (f : Map U D)

private abbrev Lower := (endpoint D false).pullback f

variable {d : Nat} (box : Box (corner face f) d)

private theorem cap_whole : box.cap.thenMap f =
    (pathCube box.parameter.val.1).thenMap (endpoint D false) :=
  (congrArg (fun data => data.val.1) box.capAt).trans (pathCube_end box.parameter.val.1 false).symm

/-- The entire desired output line with the specified lower value retained
    in the literal relative-lower target. -/
private def wholeRequest : Cube S (Lower f) d where
  apply point := ⟨(box.cap.apply point, (pathCube box.parameter.val.1).apply point),
    (congrArg (fun map => map.apply point) (cap_whole face f box)).symm⟩
  natural point sub := Subtype.ext (Prod.ext (box.cap.natural point sub)
    ((pathCube box.parameter.val.1).natural point sub))

private theorem requestGuard :
    (pathCube box.parameter.val.2).thenMap (relativeLower f) =
      (precompose (inclusion face) (Lower f)).apply (wholeRequest face f box) := by
  apply Map.equal_of_apply_eq
  intro e point
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg (fun map => map.apply point) (pathCube_end box.parameter.val.2 false)).trans
      (congrArg (fun data => data.val.2.apply point) box.capAt).symm
  · exact (congrArg (fun map => map.apply point) (pathCube_postcompose f box.parameter.val.2)).symm.trans
      ((congrArg (fun map => (pathCube map).apply point) box.parameter.property).trans
        (congrArg (fun map => map.apply point) (pathCube_precompose (inclusion face) box.parameter.val.1)))

private def request : (Goal face (relativeLower f)).At d :=
  ⟨(wholeRequest face f box, pathCube box.parameter.val.2), requestGuard face f box⟩

private def walls : Partial (maps S (paths U)) box.extent where
  value sub active := pathCube (box.side.value sub active)
  natural sub next active after :=
    (pathCube_restrict (box.side.value sub active) next).symm.trans
      (congrArg pathCube (box.side.natural sub next active after))
  congruent same active after := congrArg pathCube (box.side.congruent same active after)

private theorem walls_over : CubeLifting.OnCube (corner face (relativeLower f))
    (request face f box) (walls face f box) := by
  intro e sub active
  apply Subtype.ext
  apply Prod.ext
  · apply Map.equal_of_apply_eq
    intro n point
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (fun map => map.apply point) (pathCube_end (box.side.value sub active) false)).trans
        (congrArg (fun map => map.apply point) (box.lower sub active))
    · exact (congrArg (fun map => map.apply point) (pathCube_postcompose f (box.side.value sub active))).symm.trans
        ((congrArg (fun data => (pathCube data.val.1).apply point) (box.sideAt sub active)).trans
          (congrArg (fun map => map.apply point) (pathCube_restrict box.parameter.val.1 sub)))
  · exact (pathCube_precompose (inclusion face) (box.side.value sub active)).symm.trans
      ((congrArg (fun data => pathCube data.val.2) (box.sideAt sub active)).trans
        (pathCube_restrict box.parameter.val.2 sub))

private theorem request_pull {e : Nat} (sub : CubeSub d e) :
    (Goal face (relativeLower f)).restrict (request face f box) sub = request face f (box.pull sub) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Map.equal_of_apply_eq
    intro n point
    exact Subtype.ext (Prod.ext rfl
      (congrArg (fun map => map.apply point) (pathCube_restrict box.parameter.val.1 sub).symm))
  · exact (pathCube_restrict box.parameter.val.2 sub).symm

/-- Change the literal target of a uniform lifting problem. All the other
    inputs, including the partial wall, are the same. -/
private theorem lifts_base_eq {A T : Presheaf.{u}} {w : Map A T}
    (uniform : UniformFillers (over := w) Cofibrations.original)
    {extent : Extent d} (allowed : Cofibrations.original.allows extent)
    {first next : T.At d} (same : first = next) (wall : Partial A extent)
    (firstOver : CubeLifting.OnCube w first wall) (nextOver : CubeLifting.OnCube w next wall) :
    (uniform.lifts extent allowed first wall firstOver).value =
      (uniform.lifts extent allowed next wall nextOver).value := by
  cases same
  rfl

variable (chosen : Kan Cofibrations.original f) (allowed : Cofibrations.original.allows box.extent)

private def uniform : UniformFillers (over := corner face (relativeLower f)) Cofibrations.original :=
  cornerUniform face (relativeLower f) (relativeLowerUniform f chosen)

private def filling : CubeLifting.Fill (corner face (relativeLower f)) (request face f box) (walls face f box) :=
  (uniform face f chosen).lifts box.extent allowed (request face f box) (walls face f box) (walls_over face f box)

/-- The whole constructor line keeps the source cap, full projected line,
    prescribed guard and every exterior wall. -/
def fillCube : Cube S (paths U) d := (filling face f box chosen allowed).value

theorem fillCube_lower : (fillCube face f box chosen allowed).thenMap (endpoint U false) = box.cap :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun data => (data.val.1.apply point).val.1) (filling face f box chosen allowed).over

theorem fillCube_whole : (fillCube face f box chosen allowed).thenMap (applyPaths f) = pathCube box.parameter.val.1 :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun data => (data.val.1.apply point).val.2) (filling face f box chosen allowed).over

theorem fillCube_guard :
    (precompose (inclusion face) (paths U)).apply (fillCube face f box chosen allowed) = pathCube box.parameter.val.2 :=
  congrArg (fun data => data.val.2) (filling face f box chosen allowed).over

theorem fillCube_onSide {e : Nat} (sub : CubeSub d e) (active : box.extent.holds sub) :
    restrict (fillCube face f box chosen allowed) sub = pathCube (box.side.value sub active) :=
  (filling face f box chosen allowed).agrees sub active

theorem fillCube_pull {e : Nat} (sub : CubeSub d e) :
    restrict (fillCube face f box chosen allowed) sub =
      fillCube face f (box.pull sub) chosen (Cofibrations.original.pull allowed sub) := by
  let base := Goal face (relativeLower f)
  have restricted : CubeLifting.OnCube (corner face (relativeLower f))
      (base.restrict (request face f box) sub) ((walls face f box).pull sub) :=
    fun next active => ((walls_over face f box) (sub.thenDo next) active).trans
      (base.compose (request face f box) sub next).symm
  exact ((uniform face f chosen).natural allowed _ _ (walls_over face f box) sub restricted).trans
    (lifts_base_eq (uniform face f chosen) (Cofibrations.original.pull allowed sub)
      (request_pull face f box sub) (walls face f (box.pull sub)) restricted (walls_over face f (box.pull sub)))

/-- Postcomposition with a relative Kan map, with simultaneous restriction
    to the original arity face, has relative Kan composition. -/
def kan : Kan Cofibrations.original (corner face f) where
  compose box allowed := (fillCube face f box chosen allowed).thenMap (endpoint U true)
  atUpper box allowed := by
    apply Subtype.ext
    apply Prod.ext
    · apply Map.equal_of_apply_eq
      intro n point
      exact (f.natural ((fillCube face f box chosen allowed).apply point) (CubeSub.close true)).symm.trans
        ((congrArg (fun value => D.restrict value (CubeSub.close true))
          (congrArg (fun move => move.apply point) (fillCube_whole face f box chosen allowed))).trans
          (congrArg (fun move => move.apply point) (pathCube_end box.parameter.val.1 true)))
    · exact (congrArg (fun move => move.thenMap (endpoint U true)) (fillCube_guard face f box chosen allowed)).trans
        (pathCube_end box.parameter.val.2 true)
  natural box allowed sub :=
    congrArg (fun move => move.thenMap (endpoint U true)) (fillCube_pull face f box chosen allowed sub)
  full box allowed active :=
    have whole := ((maps S (paths U)).identity (fillCube face f box chosen allowed)).symm.trans
      (fillCube_onSide face f box chosen allowed CubeSub.identity active)
    (congrArg (fun move => move.thenMap (endpoint U true)) whole).trans
      (pathCube_end (box.side.value CubeSub.identity active) true)

end Corner

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCellCornerKan
