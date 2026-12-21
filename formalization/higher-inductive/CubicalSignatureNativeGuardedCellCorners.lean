import CubicalSignatureNativeGuardedCellFilling
import CubicalSignatureNativePointedChoiceFilling

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCellCorners

open BoundSides (CubeSub)
open SignatureAlgebraMapCubes (Parameters forget time)
open SignatureNativePointedChoiceFilling (Cube maps restrict postcompose)
open SignatureNativeGuardedCellFilling
  (faceContext inclusion pullFace pullBoundary pull_agrees extend extend_over extend_on_face extend_pull)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {S C U D : Presheaf.{u}}

/-- Precomposition of a source map, retaining the original entire exterior clock. -/
def precompose (along : Map C S) (U : Presheaf.{u}) : Map (maps S U) (maps C U) where
  apply cube := (⟨fun point => (along.apply point.1, point.2), fun point sub =>
    Prod.ext (along.natural point.1 sub) rfl⟩ : Map (Parameters C _) (Parameters S _)).thenMap cube
  natural _ _ := rfl

variable (face : CofibrantParameterFace Cofibrations.original S) (f : Map U D)

/-- The target remembers the full ordinary value and its prescribed lift on the source guard. -/
abbrev Goal := (postcompose (faceContext face) f).pullback (precompose (inclusion face) D)

def corner : Map (maps S U) (Goal face f) where
  apply cube := ⟨((postcompose S f).apply cube, (precompose (inclusion face) U).apply cube), rfl⟩
  natural _ _ := Subtype.ext (Prod.ext rfl rfl)

abbrev whole {d : Nat} (goal : (Goal face f).At d) : Cube S D d := goal.val.1
abbrev guard {d : Nat} (goal : (Goal face f).At d) : Cube (faceContext face) U d := goal.val.2

section Gluing

variable {P : Presheaf.{u}} {cof : Cofibrations} (first next : CofibrantParameterFace cof P)
  (left : Map (faceContext first) U) (right : Map (faceContext next) U)
  (overlap : ∀ {d} (point : P.At d) (here : first.Holds point) (there : next.Holds point),
    left.apply ⟨point, here⟩ = right.apply ⟨point, there⟩)

private def gluedAt {d : Nat} (point : (faceContext (first.union next)).At d) : U.At d :=
  letI := first.test point.val CubeSub.identity
  if here : first.Holds point.val then left.apply ⟨point.val, here⟩
  else right.apply ⟨point.val, point.property.resolve_left here⟩

private theorem gluedAt_left {d : Nat} (point : (faceContext (first.union next)).At d)
    (here : first.Holds point.val) :
    gluedAt first next left right point = left.apply ⟨point.val, here⟩ := by
  unfold gluedAt
  rw [dite_eq_left here]

include overlap in
private theorem gluedAt_right {d : Nat} (point : (faceContext (first.union next)).At d)
    (there : next.Holds point.val) :
    gluedAt first next left right point = right.apply ⟨point.val, there⟩ := by
  letI := first.test point.val CubeSub.identity
  by_cases here : first.Holds point.val
  · exact (gluedAt_left first next left right point here).trans (overlap point.val here there)
  · unfold gluedAt
    rw [dite_eq_right here]

/-- Compatible natural data on actual faces determine a map on their union. -/
def glue : Map (faceContext (first.union next)) U where
  apply := gluedAt first next left right
  natural point sub := by
    rcases point.property with here | there
    · have same := gluedAt_left first next left right point here
      exact (congrArg (fun name => U.restrict name sub) same).trans
        ((left.natural ⟨point.val, here⟩ sub).trans
          (gluedAt_left first next left right ((faceContext (first.union next)).restrict point sub) (first.stable here sub)).symm)
    · have same := gluedAt_right first next left right overlap point there
      exact (congrArg (fun name => U.restrict name sub) same).trans
        ((right.natural ⟨point.val, there⟩ sub).trans
          (gluedAt_right first next left right overlap ((faceContext (first.union next)).restrict point sub) (next.stable there sub)).symm)

theorem glue_left {d : Nat} (point : (faceContext (first.union next)).At d) (here : first.Holds point.val) :
    (glue first next left right overlap).apply point = left.apply ⟨point.val, here⟩ :=
  gluedAt_left first next left right point here

theorem glue_right {d : Nat} (point : (faceContext (first.union next)).At d) (there : next.Holds point.val) :
    (glue first next left right overlap).apply point = right.apply ⟨point.val, there⟩ :=
  gluedAt_right first next left right overlap point there

end Gluing

section Requests

private def clock (S : Presheaf.{u}) (d : Nat) : Map (Parameters S d) (representable d) :=
  ⟨Prod.snd, fun _ _ => rfl⟩

abbrev sourceFace (d : Nat) : CofibrantParameterFace Cofibrations.original (Parameters S d) :=
  pullFace face (forget S d)

private def sourceFaceNames (d : Nat) :
    Map (faceContext (sourceFace face d)) (Parameters (faceContext face) d) :=
  ⟨fun point => (⟨point.val.1, point.property⟩, point.val.2), fun _ _ => rfl⟩

variable {d : Nat} {extent : Extent d} (allowed : Cofibrations.original.allows extent)

abbrev exteriorFace : CofibrantParameterFace Cofibrations.original (Parameters S d) :=
  CofibrantParameterFace.ofExtent extent allowed (clock S d)

private theorem exterior_clock {e : Nat} (point : (Parameters S d).At e) :
    (exteriorFace (S := S) allowed).Holds point ↔ extent.asFace.holds point.2 := by
  rcases point with ⟨site, tick⟩
  induction tick using Quot.ind with
  | mk tick => exact CofibrantParameterFace.ofExtent_holds_name extent allowed (clock S d) (site, Quot.mk _ tick) tick rfl

private def exposedClock :
    Map (faceContext (exteriorFace (S := S) allowed)) extent.asFace.context :=
  ⟨fun point => ⟨point.val.2, (exterior_clock allowed point.val).mp point.property⟩, fun _ _ => rfl⟩

abbrev cellFace := (sourceFace face d).union (exteriorFace (S := S) allowed)

theorem cellFace_extent_named {e : Nat} (site : S.At e) (tick : CubeSub d e) :
    (cellFace face allowed).extent (site, Quot.mk _ tick) =
      (face.extent site).union (extent.pull tick) := rfl

private theorem evaluate_natural {d e : Nat} (cube : Cube S U d) (site : S.At d) (sub : CubeSub d e) :
    U.restrict (cube.apply (site, genericCube d)) sub =
      (restrict cube sub).apply (S.restrict site sub, genericCube e) :=
  (cube.natural (site, genericCube d) sub).trans
    (congrArg (fun probe => cube.apply (S.restrict site sub, probe)) (Russell.generic_restrict sub))

variable (goal : (Goal face f).At d) (outside : Partial (maps S U) extent)

private def sourceData : Map (faceContext (sourceFace face d)) U :=
  (sourceFaceNames face d).thenMap (guard face f goal)

private def exposedMap : Map (faceContext (exteriorFace (S := S) allowed)) (maps S U) :=
  (exposedClock allowed).thenMap (outside.asMap (fun {e} (_sub : CubeSub d e) => Classical.propDecidable _))

private def exteriorData : Map (faceContext (exteriorFace (S := S) allowed)) U where
  apply point := ((exposedMap allowed outside).apply point).apply (point.val.1, genericCube _)
  natural point sub := (evaluate_natural ((exposedMap allowed outside).apply point) point.val.1 sub).trans
    (congrArg (fun cube => cube.apply (S.restrict point.val.1 sub, genericCube _)) ((exposedMap allowed outside).natural point sub))

private theorem exteriorData_named {e : Nat} (site : S.At e) (tick : CubeSub d e)
    (active : (exteriorFace (S := S) allowed).Holds (site, Quot.mk _ tick)) :
    (exteriorData allowed outside).apply ⟨(site, Quot.mk _ tick), active⟩ =
      (outside.value tick ((exterior_clock allowed (site, Quot.mk _ tick)).mp active)).apply (site, genericCube e) := by
  exact congrArg (fun cube => cube.apply (site, genericCube e))
    (outside.asMap_mk (fun sub => Classical.propDecidable _) tick ((exterior_clock allowed (site, Quot.mk _ tick)).mp active))

variable (seen : CubeLifting.OnCube (corner face f) goal outside)

private theorem sourceData_over :
    (sourceData face f goal).thenMap f = (inclusion (sourceFace face d)).thenMap (whole face f goal) :=
  Map.equal_of_apply_eq fun point => congrArg (fun name : Cube (faceContext face) D d =>
    name.apply ((sourceFaceNames face d).apply point)) goal.property

private theorem eval_restrict_named {P V : Presheaf.{u}} {d e : Nat}
    (map : Cube P V d) (sub : CubeSub d e) (point : P.At e) :
    (restrict map sub).apply (point, genericCube e) = map.apply (point, Quot.mk _ sub) :=
  congrArg (fun name => map.apply (point, Quot.mk _ name)) (cube_right_identity sub)

include seen in
private theorem exteriorData_over :
    (exteriorData allowed outside).thenMap f = (inclusion (exteriorFace (S := S) allowed)).thenMap (whole face f goal) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨⟨site, tick⟩, active⟩
  induction tick using Quot.ind with
  | mk tick =>
    let visible : extent.holds tick := (exterior_clock allowed (site, Quot.mk _ tick)).mp active
    exact (congrArg f.apply (exteriorData_named allowed outside site tick active)).trans
      ((congrArg (fun value : (Goal face f).At e => (whole face f value).apply (site, genericCube e))
        (seen tick visible)).trans (eval_restrict_named (whole face f goal) tick site))

include seen in
private theorem data_overlap {e : Nat} (point : (Parameters S d).At e) (inside : (sourceFace face d).Holds point)
    (active : (exteriorFace (S := S) allowed).Holds point) :
    (sourceData face f goal).apply ⟨point, inside⟩ = (exteriorData allowed outside).apply ⟨point, active⟩ := by
  rcases point with ⟨site, tick⟩
  induction tick using Quot.ind with
  | mk tick =>
    let visible : extent.holds tick := (exterior_clock allowed (site, Quot.mk _ tick)).mp active
    let guarded : (faceContext face).At e := ⟨site, inside⟩
    exact (eval_restrict_named (guard face f goal) tick guarded).symm.trans
      ((congrArg (fun value : (Goal face f).At e => (guard face f value).apply (guarded, genericCube e))
        (seen tick visible).symm).trans (exteriorData_named allowed outside site tick active).symm)

private def boundaryOf : Map (faceContext (cellFace face allowed)) U :=
  glue (sourceFace face d) (exteriorFace allowed) (sourceData face f goal) (exteriorData allowed outside)
    (data_overlap face f allowed goal outside seen)

private theorem boundaryOf_guard {e : Nat} (point : (faceContext (cellFace face allowed)).At e)
    (here : (sourceFace face d).Holds point.val) :
    (boundaryOf face f allowed goal outside seen).apply point = (sourceData face f goal).apply ⟨point.val, here⟩ :=
  glue_left (sourceFace face d) (exteriorFace allowed) (sourceData face f goal) (exteriorData allowed outside)
    (data_overlap face f allowed goal outside seen) point here

private theorem boundaryOf_exterior {e : Nat} (point : (faceContext (cellFace face allowed)).At e)
    (there : (exteriorFace (S := S) allowed).Holds point.val) :
    (boundaryOf face f allowed goal outside seen).apply point = (exteriorData allowed outside).apply ⟨point.val, there⟩ :=
  glue_right (sourceFace face d) (exteriorFace allowed) (sourceData face f goal) (exteriorData allowed outside)
    (data_overlap face f allowed goal outside seen) point there

private theorem boundaryOf_over :
    (boundaryOf face f allowed goal outside seen).thenMap f =
      (inclusion (cellFace face allowed)).thenMap (whole face f goal) := by
  apply Map.equal_of_apply_eq
  intro e point
  rcases point.property with here | there
  · exact (congrArg f.apply (boundaryOf_guard face f allowed goal outside seen point here)).trans
      (congrArg (fun name => name.apply ⟨point.val, here⟩) (sourceData_over face f goal))
  · exact (congrArg f.apply (boundaryOf_exterior face f allowed goal outside seen point there)).trans
      (congrArg (fun name => name.apply ⟨point.val, there⟩) (exteriorData_over face f allowed goal outside seen))

variable (uniform : UniformFillers (over := f) Cofibrations.original)

/-- Fill the original union of the checked source guard and the exterior face. -/
def fill : Cube S U d :=
  extend (cellFace face allowed) uniform (whole face f goal) (boundaryOf face f allowed goal outside seen)
    (boundaryOf_over face f allowed goal outside seen)

private theorem fill_at_boundary {e : Nat} (point : (faceContext (cellFace face allowed)).At e) :
    (fill face f allowed goal outside seen uniform).apply point.val = (boundaryOf face f allowed goal outside seen).apply point :=
  congrArg (fun map => map.apply point)
    (extend_on_face (cellFace face allowed) uniform (whole face f goal) (boundaryOf face f allowed goal outside seen)
      (boundaryOf_over face f allowed goal outside seen))

theorem fill_whole : (fill face f allowed goal outside seen uniform).thenMap f = whole face f goal :=
  extend_over (cellFace face allowed) uniform (whole face f goal) (boundaryOf face f allowed goal outside seen)
    (boundaryOf_over face f allowed goal outside seen)

theorem fill_guard :
    (precompose (inclusion face) U).apply (fill face f allowed goal outside seen uniform) = guard face f goal := by
  apply Map.equal_of_apply_eq
  intro e point
  let included : (faceContext (cellFace face allowed)).At e := ⟨(point.1.val, point.2), Or.inl point.1.property⟩
  exact (fill_at_boundary face f allowed goal outside seen uniform included).trans
    (boundaryOf_guard face f allowed goal outside seen included point.1.property)

theorem fill_over : (corner face f).apply (fill face f allowed goal outside seen uniform) = goal :=
  Subtype.ext (Prod.ext (fill_whole face f allowed goal outside seen uniform) (fill_guard face f allowed goal outside seen uniform))

theorem fill_agrees {e : Nat} (sub : CubeSub d e) (active : extent.holds sub) :
    restrict (fill face f allowed goal outside seen uniform) sub = outside.value sub active := by
  apply Map.equal_of_apply_eq
  rintro n ⟨site, tick⟩
  induction tick using Quot.ind with
  | mk tick =>
    let probe : (Parameters S d).At n := (site, Quot.mk _ (sub.thenDo tick))
    let visible : (exteriorFace (S := S) allowed).Holds probe :=
      (exterior_clock allowed probe).mpr (extent.stable active tick)
    let included : (faceContext (cellFace face allowed)).At n := ⟨probe, Or.inr visible⟩
    exact (fill_at_boundary face f allowed goal outside seen uniform included).trans
      ((boundaryOf_exterior face f allowed goal outside seen included visible).trans
        ((exteriorData_named allowed outside site (sub.thenDo tick) visible).trans
          ((congrArg (fun cube => cube.apply (site, genericCube n)) (outside.natural sub tick active _).symm).trans
            (eval_restrict_named (outside.value sub active) tick site))))

private theorem parameterFace_ext {P : Presheaf.{u}} {one two : CofibrantParameterFace Cofibrations.original P}
    (same : ∀ {d} (point : P.At d), one.extent point = two.extent point) : one = two := by
  have extentEq : @one.extent = @two.extent := funext fun _ => funext same
  cases one with
  | mk oneExtent onePull oneAllowed oneTest =>
    cases two with
    | mk twoExtent twoPull twoAllowed twoTest =>
      cases extentEq
      have tests : @oneTest = @twoTest := funext fun _ => funext fun _ => funext fun _ =>
        funext fun _ => Subsingleton.elim _ _
      cases tests
      rfl

private theorem cellFace_restrict {e : Nat} (sub : CubeSub d e) :
    pullFace (cellFace face allowed) (time S sub) = cellFace face (Cofibrations.original.pull allowed sub) := by
  apply parameterFace_ext
  rintro rank ⟨site, tick⟩
  induction tick using Quot.ind with
  | mk tick =>
    change (face.extent site).union (extent.pull (sub.thenDo tick)) =
      (face.extent site).union ((extent.pull sub).pull tick)
    exact congrArg (face.extent site).union (extent.pull_compose_extent sub tick).symm

private theorem exteriorData_pull {e n : Nat} (front : CubeSub d e) (point : (Parameters S e).At n)
    (old : (exteriorFace (S := S) allowed).Holds ((time S front).apply point))
    (new : (exteriorFace (S := S) (Cofibrations.original.pull allowed front)).Holds point) :
    (exteriorData allowed outside).apply ⟨(time S front).apply point, old⟩ =
      (exteriorData (Cofibrations.original.pull allowed front) (outside.pull front)).apply ⟨point, new⟩ := by
  rcases point with ⟨site, tick⟩
  induction tick using Quot.ind with
  | mk tick =>
    exact (exteriorData_named allowed outside site (front.thenDo tick) old).trans
      (exteriorData_named (Cofibrations.original.pull allowed front) (outside.pull front) site tick new).symm

private theorem extend_matches {P : Presheaf.{u}} (uniform : UniformFillers (over := f) Cofibrations.original)
    (r : Map P D) {first next : CofibrantParameterFace Cofibrations.original P}
    (eq : first = next) (left : Map (faceContext first) U) (right : Map (faceContext next) U)
    (leftOver : left.thenMap f = (inclusion first).thenMap r)
    (rightOver : right.thenMap f = (inclusion next).thenMap r)
    (values : ∀ {d} (point : P.At d) (old : first.Holds point) (new : next.Holds point),
      left.apply ⟨point, old⟩ = right.apply ⟨point, new⟩) :
    extend first uniform r left leftOver = extend next uniform r right rightOver := by
  cases eq
  have same : left = right := Map.equal_of_apply_eq fun point => values point.val point.property point.property
  cases same
  rfl

private theorem boundaryOf_pull {e n : Nat} (front : CubeSub d e)
    (moved : CubeLifting.OnCube (corner face f) ((Goal face f).restrict goal front) (outside.pull front))
    (point : (Parameters S e).At n)
    (old : (pullFace (cellFace face allowed) (time S front)).Holds point)
    (new : (cellFace face (Cofibrations.original.pull allowed front)).Holds point) :
    (pullBoundary (cellFace face allowed) (time S front) (boundaryOf face f allowed goal outside seen)).apply ⟨point, old⟩ =
      (boundaryOf face f (Cofibrations.original.pull allowed front) ((Goal face f).restrict goal front)
        (outside.pull front) moved).apply ⟨point, new⟩ := by
  let raw := (time S front).apply point
  let previous : (faceContext (cellFace face allowed)).At n := ⟨raw, old⟩
  let nextAllowed := Cofibrations.original.pull allowed front
  let following : (faceContext (cellFace face nextAllowed)).At n := ⟨point, new⟩
  by_cases active : face.Holds point.1
  · exact (boundaryOf_guard face f allowed goal outside seen previous active).trans
      (boundaryOf_guard face f nextAllowed ((Goal face f).restrict goal front) (outside.pull front) moved following active).symm
  · have left : (exteriorFace (S := S) allowed).Holds raw := old.resolve_left active
    have right : (exteriorFace (S := S) nextAllowed).Holds point := new.resolve_left active
    exact (boundaryOf_exterior face f allowed goal outside seen previous left).trans
      ((exteriorData_pull allowed outside front point left right).trans
        (boundaryOf_exterior face f nextAllowed ((Goal face f).restrict goal front) (outside.pull front) moved following right).symm)

theorem fill_natural {e : Nat} (front : CubeSub d e)
    (moved : CubeLifting.OnCube (corner face f) ((Goal face f).restrict goal front) (outside.pull front)) :
    restrict (fill face f allowed goal outside seen uniform) front =
      fill face f (Cofibrations.original.pull allowed front) ((Goal face f).restrict goal front)
        (outside.pull front) moved uniform := by
  let prescribed := boundaryOf face f allowed goal outside seen
  let proof := boundaryOf_over face f allowed goal outside seen
  refine (extend_pull (cellFace face allowed) (time S front) (whole face f goal) prescribed proof uniform).trans ?_
  exact extend_matches f uniform (whole face f ((Goal face f).restrict goal front))
    (cellFace_restrict face allowed front)
    (pullBoundary (cellFace face allowed) (time S front) prescribed)
    (boundaryOf face f (Cofibrations.original.pull allowed front) ((Goal face f).restrict goal front) (outside.pull front) moved)
    (pull_agrees (cellFace face allowed) (time S front) (whole face f goal) prescribed proof)
    (boundaryOf_over face f (Cofibrations.original.pull allowed front) ((Goal face f).restrict goal front) (outside.pull front) moved)
    (boundaryOf_pull face f allowed goal outside seen front moved)

end Requests

/-- Uniform original-face lifts fill the raw mapping corner, retaining the
complete guard and exterior boundary data at every rank. -/
def cornerUniform (uniform : UniformFillers (over := f) Cofibrations.original) :
    UniformFillers (over := corner face f) Cofibrations.original where
  lifts _ allowed goal outside seen :=
    ⟨fill face f allowed goal outside seen uniform, fill_over face f allowed goal outside seen uniform,
      fill_agrees face f allowed goal outside seen uniform⟩
  natural allowed goal outside seen front moved :=
    fill_natural face f allowed goal outside seen uniform front moved

section Choices

variable {P : Presheaf.{u}} (request : Map P (Goal face f))

/-- The literal family of choices with both coordinates of the corner fixed. -/
abbrev choices := (corner face f).pullback request

abbrev choiceProjection := (corner face f).pullbackProjection request

abbrev readChoice {d : Nat} (chosen : (choices face f request).At d) : Cube S U d :=
  chosen.val.2

theorem choice_whole {d : Nat} (chosen : (choices face f request).At d) :
    (readChoice face f request chosen).thenMap f = whole face f (request.apply chosen.val.1) :=
  congrArg (fun value : (Goal face f).At d => value.val.1) chosen.property

theorem choice_guard {d : Nat} (chosen : (choices face f request).At d) :
    (precompose (inclusion face) U).apply (readChoice face f request chosen) = guard face f (request.apply chosen.val.1) :=
  congrArg (fun value : (Goal face f).At d => value.val.2) chosen.property

def choiceUniform (uniform : UniformFillers (over := f) Cofibrations.original) :
    UniformFillers (over := choiceProjection face f request) Cofibrations.original :=
  (cornerUniform face f uniform).pullback request

def choiceContracted (uniform : UniformFillers (over := f) Cofibrations.original) :
    ContractedFibres (choiceProjection face f request) :=
  (choiceUniform face f request uniform).contractedFibres

end Choices

section Fixed

def onePoint : Presheaf.{u} where
  At _ := PUnit.{u+1}
  restrict _ _ := PUnit.unit
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl

variable (r : Map S D) (prescribed : Map (faceContext face) U)
  (agrees : prescribed.thenMap f = (inclusion face).thenMap r)

/-- Feed a fixed base map and its prescribed guard into the original corner at every rank. -/
def fixedRequest : Map onePoint (Goal face f) where
  apply {d} _ := ⟨((forget S d).thenMap r, (forget (faceContext face) d).thenMap prescribed),
    congrArg (forget (faceContext face) d).thenMap agrees⟩
  natural _ _ := Subtype.ext (Prod.ext rfl rfl)

abbrev fixedChoices := choices face f (fixedRequest face f r prescribed agrees)

def fixedContracted (uniform : UniformFillers (over := f) Cofibrations.original) :
    ContractedFibres (choiceProjection face f (fixedRequest face f r prescribed agrees)) :=
  choiceContracted face f (fixedRequest face f r prescribed agrees) uniform

end Fixed

section Paths

open BrownMappingPaths (paths)
open BrownMappingPathFibration (relativeEnds relativeEndsMap)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)

abbrev relativeCornerTarget := Goal face (relativeEndsMap f)

abbrev relativeCorner : Map (maps S (paths U)) (relativeCornerTarget face f) :=
  corner face (relativeEndsMap f)

/-- An input path lift keeps its two chosen ends, its entire projected
base path, and the full prescribed guard. -/
def relativeCornerUniform (uniform : UniformFillers (over := f) Cofibrations.original) :
    UniformFillers (over := relativeCorner face f) Cofibrations.original :=
  cornerUniform face (relativeEndsMap f) (relativeEndsUniform f uniform)

def relativeCornerContracted {P : Presheaf.{u}} (request : Map P (relativeCornerTarget face f))
    (uniform : UniformFillers (over := f) Cofibrations.original) :
    ContractedFibres (choiceProjection face (relativeEndsMap f) request) :=
  choiceContracted face (relativeEndsMap f) request (relativeEndsUniform f uniform)

end Paths

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCellCorners
