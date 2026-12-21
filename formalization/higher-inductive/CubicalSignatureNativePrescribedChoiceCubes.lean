import CubicalSignatureNativeGuardedCellCorners

namespace NatCubical.Glue.Sections.SignatureNativePrescribedChoiceCubes

open BoundSides (CubeSub)
open SignatureAlgebraMapCubes (Parameters forget time)
open SignatureNativePointedChoiceFilling (Cube maps restrict)
open SignatureNativeGuardedCellFilling
  (faceContext inclusion pullFace pullInclusion pullBoundary pull_agrees extend extend_over extend_on_face extend_pull)
open SignatureNativeGuardedCellCorners (glue glue_left glue_right onePoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {S U D : Presheaf.{u}} {cof : Cofibrations} {projection : Map U D}
  (face : CofibrantParameterFace cof S) (base : Map S D) (prescribed : Map (faceContext face) U)

/-- A whole cube of solutions over the fixed base and prescribed face. -/
structure Choice (rank : Nat) where
  cube : Cube S U rank
  projects : ∀ {d} (point : (Parameters S rank).At d), projection.apply (cube.apply point) = base.apply point.1
  fixed : ∀ {d} (point : (Parameters (faceContext face) rank).At d), cube.apply (point.1.val, point.2) = prescribed.apply point.1

namespace Choice

variable {face base prescribed}

theorem ext {d : Nat} {first next : Choice (projection := projection) face base prescribed d}
    (same : first.cube = next.cube) : first = next := by
  cases first
  cases next
  cases same
  rfl

def move {d e : Nat} (chosen : Choice (projection := projection) face base prescribed d) (sub : CubeSub d e) :
    Choice (projection := projection) face base prescribed e where
  cube := restrict chosen.cube sub
  projects point := chosen.projects ((time S sub).apply point)
  fixed point := chosen.fixed ((time (faceContext face) sub).apply point)

end Choice

def choices : Presheaf.{u} where
  At := Choice (projection := projection) face base prescribed
  restrict chosen sub := chosen.move sub
  identity chosen := Choice.ext ((maps S U).identity chosen.cube)
  compose chosen first next := Choice.ext ((maps S U).compose chosen.cube first next)
  congruent := by
    intro d e chosen first next same
    exact Choice.ext ((maps S U).congruent chosen.cube same)

def forgetChoice : Map (choices (projection := projection) face base prescribed) onePoint :=
  ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

section Fill

variable (over : prescribed.thenMap projection = (inclusion face).thenMap base)
  {rank : Nat} {extent : Extent rank} (allowed : cof.allows extent)
  (walls : Partial (choices (projection := projection) face base prescribed) extent)

private abbrev sourceFace := pullFace face (forget S rank)

private def clock (S : Presheaf.{u}) (rank : Nat) : Map (Parameters S rank) (representable rank) :=
  ⟨Prod.snd, fun _ _ => rfl⟩

private abbrev exteriorFace := CofibrantParameterFace.ofExtent extent allowed (clock S rank)

private abbrev cover := (sourceFace face (rank := rank)).union (exteriorFace (S := S) allowed)

private theorem exterior_holds {d : Nat} (point : (Parameters S rank).At d) :
    (exteriorFace (S := S) allowed).Holds point ↔ extent.asFace.holds point.2 := by
  rcases point with ⟨site, tick⟩
  induction tick using Quot.ind with
  | mk tick => exact CofibrantParameterFace.ofExtent_holds_name extent allowed (clock S rank) (site, Quot.mk _ tick) tick rfl

private def exposed : Map (faceContext (exteriorFace (S := S) allowed)) extent.asFace.context :=
  ⟨fun point => ⟨point.val.2, (exterior_holds allowed point.val).mp point.property⟩, fun _ _ => rfl⟩

private def namedChoice := (exposed (S := S) allowed).thenMap
  (walls.asMap (fun {_} (_ : CubeSub rank _) => Classical.propDecidable _))

private def exterior : Map (faceContext (exteriorFace (S := S) allowed)) U where
  apply point := ((namedChoice face base prescribed allowed walls).apply point).cube.apply (point.val.1, genericCube _)
  natural point sub := by
    let lift := (namedChoice face base prescribed allowed walls).apply point
    exact (lift.cube.natural (point.val.1, genericCube _) sub).trans
      ((congrArg (fun probe => lift.cube.apply (S.restrict point.val.1 sub, probe)) (Russell.generic_restrict sub)).trans
        (congrArg (fun (choice : Choice (projection := projection) face base prescribed _) =>
          choice.cube.apply (S.restrict point.val.1 sub, genericCube _)) ((namedChoice face base prescribed allowed walls).natural point sub)))

private theorem exterior_named {d : Nat} (site : S.At d) (probe : CubeSub rank d)
    (active : (exteriorFace (S := S) allowed).Holds (site, Quot.mk _ probe)) :
    (exterior face base prescribed allowed walls).apply ⟨(site, Quot.mk _ probe), active⟩ =
      (walls.value probe ((exterior_holds allowed (site, Quot.mk _ probe)).mp active)).cube.apply (site, genericCube d) :=
  congrArg (fun chosen => chosen.cube.apply (site, genericCube d))
    (walls.asMap_mk (fun _ => Classical.propDecidable _) probe ((exterior_holds allowed (site, Quot.mk _ probe)).mp active))

private def source : Map (faceContext (sourceFace face (rank := rank))) U :=
  (pullInclusion face (forget S rank)).thenMap prescribed

private theorem overlap {d : Nat} (point : (Parameters S rank).At d)
    (here : (sourceFace face (rank := rank)).Holds point) (there : (exteriorFace (S := S) allowed).Holds point) :
    (source face prescribed (rank := rank)).apply ⟨point, here⟩ = (exterior face base prescribed allowed walls).apply ⟨point, there⟩ := by
  rcases point with ⟨site, probe⟩
  induction probe using Quot.ind with
  | mk probe =>
    have visible := (exterior_holds allowed (site, Quot.mk _ probe)).mp there
    exact ((walls.value probe visible).fixed (⟨site, here⟩, genericCube d)).symm.trans
      (exterior_named face base prescribed allowed walls site probe there).symm

private def joint : Map (faceContext (cover face allowed)) U :=
  glue (sourceFace face (rank := rank)) (exteriorFace allowed) (source face prescribed)
    (exterior face base prescribed allowed walls) (overlap face base prescribed allowed walls)

private theorem joint_source {d : Nat} (point : (faceContext (cover face allowed)).At d)
    (here : (sourceFace face (rank := rank)).Holds point.val) :
    (joint face base prescribed allowed walls).apply point = (source face prescribed).apply ⟨point.val, here⟩ :=
  glue_left _ _ _ _ (overlap face base prescribed allowed walls) point here

private theorem joint_exterior {d : Nat} (point : (faceContext (cover face allowed)).At d)
    (there : (exteriorFace (S := S) allowed).Holds point.val) :
    (joint face base prescribed allowed walls).apply point = (exterior face base prescribed allowed walls).apply ⟨point.val, there⟩ :=
  glue_right _ _ _ _ (overlap face base prescribed allowed walls) point there

include over in
private theorem joint_over : (joint face base prescribed allowed walls).thenMap projection =
    (inclusion (cover face allowed)).thenMap ((forget S rank).thenMap base) := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point.property with here | there
  · exact (congrArg projection.apply (joint_source face base prescribed allowed walls point here)).trans
      (congrArg (fun map => map.apply ⟨point.val.1, here⟩) over)
  · exact (congrArg projection.apply (joint_exterior face base prescribed allowed walls point there)).trans
      (((namedChoice face base prescribed allowed walls).apply ⟨point.val, there⟩).projects (point.val.1, genericCube d))

variable (uniform : UniformFillers (over := projection) cof)

private def filled := extend (cover face allowed) uniform ((forget S rank).thenMap base)
  (joint face base prescribed allowed walls) (joint_over face base prescribed over allowed walls)

private theorem filled_boundary {d : Nat} (point : (faceContext (cover face allowed)).At d) :
    (filled face base prescribed over allowed walls uniform).apply point.val = (joint face base prescribed allowed walls).apply point :=
  congrArg (fun map => map.apply point) (extend_on_face (cover face allowed) uniform ((forget S rank).thenMap base)
    (joint face base prescribed allowed walls) (joint_over face base prescribed over allowed walls))

def fill : Choice (projection := projection) face base prescribed rank where
  cube := filled face base prescribed over allowed walls uniform
  projects point := congrArg (fun map => map.apply point) (extend_over (cover face allowed) uniform _ _
    (joint_over face base prescribed over allowed walls))
  fixed point := by
    let site : (faceContext (cover face allowed)).At _ := ⟨(point.1.val, point.2), Or.inl point.1.property⟩
    exact (filled_boundary face base prescribed over allowed walls uniform site).trans
      (joint_source face base prescribed allowed walls site point.1.property)

theorem fill_agrees {d : Nat} (probe : CubeSub rank d) (active : extent.holds probe) :
    (choices (projection := projection) face base prescribed).restrict (fill face base prescribed over allowed walls uniform) probe =
      walls.value probe active := by
  apply Choice.ext
  apply Map.equal_of_apply_eq
  rintro k ⟨site, name⟩
  induction name using Quot.ind with
  | mk raw =>
    let point : (Parameters S rank).At k := (site, Quot.mk _ (probe.thenDo raw))
    have visible := (exterior_holds allowed point).mpr (extent.stable active raw)
    let view : (faceContext (cover face allowed)).At k := ⟨point, Or.inr visible⟩
    exact (filled_boundary face base prescribed over allowed walls uniform view).trans
      ((joint_exterior face base prescribed allowed walls view visible).trans
        ((exterior_named face base prescribed allowed walls site (probe.thenDo raw) visible).trans
          ((congrArg (fun choice => choice.cube.apply (site, genericCube k)) (walls.natural probe raw active _)).symm.trans
           (congrArg (fun named => (walls.value probe active).cube.apply (site, Quot.mk _ named)) (cube_right_identity raw)))))

private theorem face_eq {P : Presheaf.{u}} {first next : CofibrantParameterFace cof P}
    (same : ∀ {d} (point : P.At d), first.extent point = next.extent point) : first = next := by
  have extentEq : @first.extent = @next.extent := funext fun _ => funext same
  cases first with
  | mk firstExtent firstPull firstAllows firstTest =>
    cases next with
    | mk nextExtent nextPull nextAllows nextTest =>
      cases extentEq
      have tests : @firstTest = @nextTest := funext fun _ => funext fun _ => funext fun _ =>
        funext fun _ => Subsingleton.elim _ _
      cases tests
      rfl

private theorem cover_time {d : Nat} (sub : CubeSub rank d) :
    pullFace (cover face allowed) (time S sub) = cover face (cof.pull allowed sub) := by
  apply face_eq
  rintro k ⟨site, name⟩
  induction name using Quot.ind with
  | mk raw =>
    change (face.extent site).union (extent.pull (sub.thenDo raw)) = (face.extent site).union ((extent.pull sub).pull raw)
    exact congrArg (face.extent site).union (extent.pull_compose_extent sub raw).symm

private theorem exterior_time {d k : Nat} (sub : CubeSub rank d) (point : (Parameters S d).At k)
    (first : (exteriorFace (S := S) allowed).Holds ((time S sub).apply point))
    (next : (exteriorFace (S := S) (cof.pull allowed sub)).Holds point) :
    (exterior face base prescribed allowed walls).apply ⟨(time S sub).apply point, first⟩ =
      (exterior face base prescribed (cof.pull allowed sub) (walls.pull sub)).apply ⟨point, next⟩ := by
  rcases point with ⟨site, name⟩
  induction name using Quot.ind with
  | mk raw =>
    exact (exterior_named face base prescribed allowed walls site (sub.thenDo raw) first).trans
      (exterior_named face base prescribed (cof.pull allowed sub) (walls.pull sub) site raw next).symm

private theorem joint_time {d k : Nat} (sub : CubeSub rank d) (point : (Parameters S d).At k)
    (before : (pullFace (cover face allowed) (time S sub)).Holds point)
    (after : (cover face (cof.pull allowed sub)).Holds point) :
    (pullBoundary (cover face allowed) (time S sub) (joint face base prescribed allowed walls)).apply ⟨point, before⟩ =
      (joint face base prescribed (cof.pull allowed sub) (walls.pull sub)).apply ⟨point, after⟩ := by
  let oldFace := (time S sub).apply point
  let next := cof.pull allowed sub
  by_cases here : face.Holds point.1
  · exact (joint_source face base prescribed allowed walls ⟨oldFace, before⟩ here).trans
      (joint_source face base prescribed next (walls.pull sub) ⟨point, after⟩ here).symm
  · have first : (exteriorFace (S := S) allowed).Holds oldFace := before.resolve_left here
    have last : (exteriorFace (S := S) next).Holds point := after.resolve_left here
    exact (joint_exterior face base prescribed allowed walls ⟨oldFace, before⟩ first).trans
      ((exterior_time face base prescribed allowed walls sub point first last).trans
        (joint_exterior face base prescribed next (walls.pull sub) ⟨point, after⟩ last).symm)

private theorem extend_congr {P : Presheaf.{u}} (base : Map P D)
    {first next : CofibrantParameterFace cof P} (same : first = next)
    {before : Map (faceContext first) U} {after : Map (faceContext next) U}
    (left : before.thenMap projection = (inclusion first).thenMap base)
    (right : after.thenMap projection = (inclusion next).thenMap base)
    (values : ∀ {d} (point : P.At d) (old : first.Holds point) (new : next.Holds point),
      before.apply ⟨point, old⟩ = after.apply ⟨point, new⟩) :
    extend first uniform base before left = extend next uniform base after right := by
  cases same
  have sameMap : before = after := Map.equal_of_apply_eq fun point => values point.val point.property point.property
  cases sameMap
  rfl

theorem fill_natural {d : Nat} (sub : CubeSub rank d) :
    (choices (projection := projection) face base prescribed).restrict (fill face base prescribed over allowed walls uniform) sub =
      fill face base prescribed over (cof.pull allowed sub) (walls.pull sub) uniform := by
  apply Choice.ext
  let data := joint face base prescribed allowed walls
  let compat := joint_over face base prescribed over allowed walls
  refine (extend_pull (cover face allowed) (time S sub) ((forget S rank).thenMap base) data compat uniform).trans ?_
  exact extend_congr uniform ((forget S d).thenMap base) (cover_time face allowed sub)
    (pull_agrees (cover face allowed) (time S sub) ((forget S rank).thenMap base) data compat)
    (joint_over face base prescribed over (cof.pull allowed sub) (walls.pull sub))
    (joint_time face base prescribed allowed walls sub)

end Fill

/-- Uniform relative filling in the admitted class gives uniform fillers
    for the entire cubical space of choices with the prescribed face fixed. -/
def uniformChoices (over : prescribed.thenMap projection = (inclusion face).thenMap base)
    (uniform : UniformFillers (over := projection) cof) :
    UniformFillers (over := forgetChoice (projection := projection) face base prescribed) cof where
  lifts _ allowed _ walls _ :=
    ⟨fill face base prescribed over allowed walls uniform, PUnit.ext _ _, fill_agrees face base prescribed over allowed walls uniform⟩
  natural allowed _ walls _ sub _ := fill_natural face base prescribed over allowed walls uniform sub

end
end NatCubical.Glue.Sections.SignatureNativePrescribedChoiceCubes
