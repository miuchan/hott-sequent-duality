import CubicalSignatureRepresentableSeedCubes

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RelativeSeedCylinders

open BoundSides (CubeSub Dimension)
open ProfileCompiler.Independent.PrefixLimits.CoverModels
open RepresentableSeedCubes (cubeParameters)

universe m

variable {A B : Presheaf.{m}} {d e f : Nat}

private abbrev weakenAt (d : Nat) : CubeSub d (d+1) := CubeSub.weaken

private def restrictPartial (cube : A.At d) (extent : Extent d) : Partial A extent where
  value sub _ := A.restrict cube sub
  natural sub next _ _ := A.compose cube sub next
  congruent same _ _ := A.congruent cube same

variable (left right : A.At d) (side : Extent d)

def agreesOn : Prop :=
  ∀ {e} (sub : CubeSub d e), side.holds sub → A.restrict left sub = A.restrict right sub

def ends (d : Nat) : Extent (d+1) := (Extent.newest d false).union (Extent.newest d true)

def cylinderFace (side : Extent d) : Extent (d+1) := (ends d).union (side.pull (weakenAt d))

private def endPart : Partial A (ends d) :=
  letI {e} (sub : CubeSub (d+1) e) := Extent.newestDecidable false sub
  (restrictPartial (A.restrict left (weakenAt d)) (Extent.newest d false)).union
    (restrictPartial (A.restrict right (weakenAt d)) (Extent.newest d true))
    (fun sub lower upper => (Extent.newest_disjoint sub lower upper).elim)

private theorem endPart_value (which : Bool) (sub : CubeSub (d+1) e)
    (visible : (Extent.newest d which).holds sub) :
    (endPart left right).value sub
      (show (ends d).holds sub from by cases which; exact Or.inl visible; exact Or.inr visible) =
      A.restrict (A.restrict (if which then right else left) (weakenAt d)) sub := by
  letI {f} (next : CubeSub (d+1) f) := Extent.newestDecidable false next
  cases which
  · exact Partial.union_left (restrictPartial (A.restrict left (weakenAt d)) (Extent.newest d false))
      (restrictPartial (A.restrict right (weakenAt d)) (Extent.newest d true))
      (fun sub lower upper => (Extent.newest_disjoint sub lower upper).elim) sub visible
  · exact Partial.union_right (restrictPartial (A.restrict left (weakenAt d)) (Extent.newest d false))
      (restrictPartial (A.restrict right (weakenAt d)) (Extent.newest d true))
      (fun sub lower upper => (Extent.newest_disjoint sub lower upper).elim) sub visible

variable (same : agreesOn left right side)

include same in
private theorem lateralAgrees (sub : CubeSub (d+1) e)
    (endFace : (ends d).holds sub) (visible : (side.pull (weakenAt d)).holds sub) :
    (endPart left right).value sub endFace =
      (restrictPartial (A.restrict left (weakenAt d)) (side.pull (weakenAt d))).value sub visible := by
  rcases endFace with lower | upper
  · exact endPart_value left right false sub lower
  · exact (endPart_value left right true sub upper).trans
      ((A.compose right (weakenAt d) sub).trans
        (((same ((weakenAt d).thenDo sub) visible).symm).trans (A.compose left (weakenAt d) sub).symm))

private noncomputable def boundary : Partial A (cylinderFace side) := by
  classical
  exact (endPart left right).union (restrictPartial (A.restrict left (weakenAt d)) (side.pull (weakenAt d)))
    (lateralAgrees left right side same)

private theorem boundary_end (which : Bool) (sub : CubeSub (d+1) e)
    (visible : (Extent.newest d which).holds sub) (support : (cylinderFace side).holds sub) :
    (boundary left right side same).value sub support =
      A.restrict (A.restrict (if which then right else left) (weakenAt d)) sub := by
  have active : (ends d).holds sub := by cases which; exact Or.inl visible; exact Or.inr visible
  classical
  have named := Partial.union_left (endPart left right)
    (restrictPartial (A.restrict left (weakenAt d)) (side.pull (weakenAt d)))
    (lateralAgrees left right side same) sub active
  exact named.trans (endPart_value left right which sub visible)

private theorem boundary_side (sub : CubeSub (d+1) e) (visible : (side.pull (weakenAt d)).holds sub) :
    (boundary left right side same).value sub (.inr visible) = A.restrict left ((weakenAt d).thenDo sub) := by
  classical
  exact (Partial.union_right (endPart left right)
    (restrictPartial (A.restrict left (weakenAt d)) (side.pull (weakenAt d)))
    (lateralAgrees left right side same) sub visible).trans (A.compose left (weakenAt d) sub)

variable (over : Map A B) (parameter : B.At d)

private theorem degenerate_parameter (cube : A.At d) (actual : over.apply cube = parameter) :
    over.apply (A.restrict cube (weakenAt d)) = B.restrict parameter (weakenAt d) :=
  (over.natural cube (weakenAt d)).symm.trans (congrArg (fun value => B.restrict value (weakenAt d)) actual)

private theorem boundary_onCube (leftParameter : over.apply left = parameter) (rightParameter : over.apply right = parameter) :
    CubeLifting.OnCube over (B.restrict parameter (weakenAt d)) (boundary left right side same) := by
  intro e sub visible
  have liesOver (cube : A.At d) (exactParameter : over.apply cube = parameter) :
      over.apply (A.restrict (A.restrict cube (weakenAt d)) sub) =
        B.restrict (B.restrict parameter (weakenAt d)) sub :=
    (over.natural _ sub).symm.trans
      (congrArg (fun value => B.restrict value sub) (degenerate_parameter over parameter cube exactParameter))
  rcases visible with (lower | upper) | sideActive
  · exact (congrArg over.apply (boundary_end left right side same false sub lower (.inl (.inl lower)))).trans
      (liesOver left leftParameter)
  · exact (congrArg over.apply (boundary_end left right side same true sub upper (.inl (.inr upper)))).trans
      (liesOver right rightParameter)
  · exact (congrArg over.apply ((boundary_side left right side same sub sideActive).trans
      (A.compose left (weakenAt d) sub).symm)).trans (liesOver left leftParameter)

/-- A generalized cubical homotopy over a degenerate target parameter,
    with both exact endpoints and the entire fixed lateral face. -/
structure RelativeLine where
  value : A.At (d+1)
  overCube : over.apply value = B.restrict parameter (weakenAt d)
  lower : A.restrict value (CubeSub.close false) = left
  upper : A.restrict value (CubeSub.close true) = right
  fixedSide : ∀ {e} (sub : CubeSub (d+1) e), (side.pull (weakenAt d)).holds sub →
    A.restrict value sub = A.restrict left ((weakenAt d).thenDo sub)

noncomputable def fillLine {cof : Cofibrations}
    (lifts : CubeLifting.HasFillers over cof)
    (lowerAllowed : cof.allows (Extent.newest d false)) (upperAllowed : cof.allows (Extent.newest d true))
    (sideAllowed : cof.allows side)
    (leftParameter : over.apply left = parameter) (rightParameter : over.apply right = parameter) :
    RelativeLine left right side over parameter := by
  let allowed := cof.union (cof.union lowerAllowed upperAllowed) (cof.pull sideAllowed (weakenAt d))
  let chosen := lifts (cylinderFace side) allowed (B.restrict parameter (weakenAt d)) (boundary left right side same)
    (boundary_onCube left right side same over parameter leftParameter rightParameter)
  have endpoint (which : Bool) :
      A.restrict chosen.value (CubeSub.close which) = (if which then right else left) := by
    let active := Extent.newest_close_active d which
    have supports : (cylinderFace side).holds (CubeSub.close which) := by
      apply Or.inl
      cases which
      · exact Or.inl active
      · exact Or.inr active
    exact (chosen.agrees (CubeSub.close which) supports).trans
      ((boundary_end left right side same which (CubeSub.close which) active supports).trans
        (restrict_weaken_close A _ which))
  exact ⟨chosen.value, chosen.over, endpoint false, endpoint true,
    fun sub visible => (chosen.agrees sub (.inr visible)).trans (boundary_side left right side same sub visible)⟩

noncomputable def fillOriginalLine (lifts : CubeLifting.HasFillers over Cofibrations.original)
    (allowed : Cofibrations.original.allows side)
    (leftParameter : over.apply left = parameter) (rightParameter : over.apply right = parameter) :
    RelativeLine left right side over parameter :=
  fillLine left right side same over parameter lifts (Extent.newest_allowed d false) (Extent.newest_allowed d true)
    allowed leftParameter rightParameter

namespace RelativeLine

variable {left right side over parameter}

private theorem lateral_comp (change : CubeSub d e) (sub : CubeSub (e+1) f) :
    (weakenAt d).thenDo (change.lift.thenDo sub) = change.thenDo ((weakenAt e).thenDo sub) := by
  rw [← cube_compose, weaken_lift, cube_compose]

/-- Restrict an actual returned witness along any signed substitution,
    leaving the additional homotopy dimension untouched. -/
def pull (line : RelativeLine left right side over parameter) (change : CubeSub d e) :
    RelativeLine (A.restrict left change) (A.restrict right change) (side.pull change) over (B.restrict parameter change) where
  value := A.restrict line.value change.lift
  overCube := (over.natural line.value change.lift).symm.trans
    ((congrArg (fun value => B.restrict value change.lift) line.overCube).trans (restrict_weaken_lift B parameter change))
  lower := (Box.end_restrict (context := A) line.value change false).symm.trans
    (congrArg (fun value => A.restrict value change) line.lower)
  upper := (Box.end_restrict (context := A) line.value change true).symm.trans
    (congrArg (fun value => A.restrict value change) line.upper)
  fixedSide sub visible := by
    have visibleOriginal : (side.pull (weakenAt d)).holds (change.lift.thenDo sub) := by
      change side.holds ((weakenAt d).thenDo (change.lift.thenDo sub))
      rw [lateral_comp]
      exact visible
    exact (A.compose line.value change.lift sub).trans
      ((line.fixedSide (change.lift.thenDo sub) visibleOriginal).trans
        ((congrArg (A.restrict left) (lateral_comp change sub)).trans (A.compose left change ((weakenAt e).thenDo sub)).symm))

private theorem named_map {d : Nat} (point : A.At d) (f : Map A B) :
    (nameMap point).thenMap f = nameMap (f.apply point) := by
  apply Map.equal_of_apply_eq
  intro e value
  induction value using Quot.ind with
  | mk sub => exact (f.natural point sub).symm

/-- The homotopy also gives an actual map on the represented
    cylinder. Its base and endpoints are literal equalities of maps. -/
def represented (line : RelativeLine left right side over parameter) : Map (representable (d+1)) A :=
  nameMap line.value

theorem represented_over (line : RelativeLine left right side over parameter) :
    line.represented.thenMap over = (cubeMap (weakenAt d)).thenMap (nameMap parameter) :=
  (named_map line.value over).trans ((congrArg nameMap line.overCube).trans (nameMap_restrict parameter (weakenAt d)))

theorem represented_endpoint (line : RelativeLine left right side over parameter) (which : Bool) :
    (cubeMap (CubeSub.close which)).thenMap line.represented = nameMap (if which then right else left) :=
  (nameMap_restrict line.value (CubeSub.close which)).symm.trans
    (congrArg nameMap (show A.restrict line.value (CubeSub.close which) = (if which then right else left) from by
      cases which
      · exact line.lower
      · exact line.upper))

end RelativeLine

section SectionOfRepresentable

private theorem emptyFace {d e : Nat} (probe : CubeSub d e) :
    ¬ (Extent.formula (.bottom : Dimension d)).holds probe := by
  intro h
  have empty := (Extent.formula_holds (.bottom : Dimension d) probe).mp h
  cases empty

private def emptyPartial (A : Presheaf.{m}) (d : Nat) :
    Partial A (Extent.formula (.bottom : Dimension d)) where
  value probe h := (emptyFace probe h).elim
  natural probe _ h _ := (emptyFace probe h).elim
  congruent {_e} {first} {_next} _ h _ := (emptyFace first h).elim

private def ofGeneric (A : Presheaf.{m}) {d : Nat} (point : A.At d) : Map (cubeParameters.{m} d) A where
  apply probe := (nameMap point).apply probe.down
  natural probe sub := (nameMap point).natural probe.down sub

/-- Choosing a lift of the generic parameter supplies a natural
    section on the actual representable, with a literal right inverse. -/
structure SectionOver (projection : Map A (cubeParameters.{m} d)) where
  value : Map (cubeParameters.{m} d) A
  over : value.thenMap projection = Map.identityMap (cubeParameters.{m} d)

def chooseSection {projection : Map A (cubeParameters.{m} d)} {cof : Cofibrations}
    (lifts : CubeLifting.HasFillers projection cof)
    (allowed : cof.allows (Extent.formula (.bottom : Dimension d))) : SectionOver projection := by
  let generic : (cubeParameters.{m} d).At d := ⟨genericCube d⟩
  let point := lifts (Extent.formula .bottom) allowed generic (emptyPartial A d)
    (fun probe h => (emptyFace probe h).elim)
  refine ⟨ofGeneric A point.value, ?_⟩
  apply Map.equal_of_apply_eq
  intro e parameter
  rcases parameter with ⟨name⟩
  induction name using Quot.ind with
  | mk probe =>
    change projection.apply (A.restrict point.value probe) = (⟨Quot.mk _ probe⟩ : (cubeParameters.{m} d).At e)
    exact (projection.natural point.value probe).symm.trans
      ((congrArg (fun value => (cubeParameters.{m} d).restrict value probe) point.over).trans
        (congrArg ULift.up (congrArg (Quot.mk _) (cube_left_identity probe))))

end SectionOfRepresentable

namespace SectionOver

variable {projection : Map A (cubeParameters.{m} d)}

theorem atBase (sectionMap : SectionOver projection) {e : Nat} (point : (cubeParameters.{m} d).At e) :
    projection.apply (sectionMap.value.apply point) = point :=
  congrArg (fun map : Map (cubeParameters.{m} d) (cubeParameters.{m} d) => map.apply point) sectionMap.over

def center (sectionMap : SectionOver projection) {e : Nat} (point : A.At e) : A.At e :=
  sectionMap.value.apply (projection.apply point)

theorem center_restrict (sectionMap : SectionOver projection) (point : A.At e) (sub : CubeSub e f) :
    A.restrict (sectionMap.center point) sub = sectionMap.center (A.restrict point sub) :=
  (sectionMap.value.natural (projection.apply point) sub).trans
    (congrArg sectionMap.value.apply (projection.natural point sub))

/-- Contract an individual generalized lift to the pullback of the
    chosen section, relative to an allowed face already at the center. -/
noncomputable def contractCube (sectionMap : SectionOver projection)
    (lifts : CubeLifting.HasFillers projection Cofibrations.original)
    {e : Nat} (point : A.At e) (face : Extent e) (allowed : Cofibrations.original.allows face)
    (fixed : agreesOn point (sectionMap.center point) face) :
    RelativeLine point (sectionMap.center point) face projection (projection.apply point) :=
  fillOriginalLine point (sectionMap.center point) face fixed projection (projection.apply point) lifts allowed
    rfl (sectionMap.atBase _)

end SectionOver

section RepresentedFaces

private def faceMember (extent : Extent d) : (cubeParameters.{m} d).At e → Prop :=
  fun candidate => Quot.lift (fun probe : CubeSub d e => extent.holds probe)
    (fun _ _ same => propext (extent.congruent same)) candidate.down

private theorem member_restrict (extent : Extent d) (candidate : (cubeParameters.{m} d).At e)
    (holds : faceMember extent candidate) (sub : CubeSub e f) :
    faceMember extent ((cubeParameters.{m} d).restrict candidate sub) := by
  rcases candidate with ⟨q⟩
  induction q using Quot.ind with
  | mk probe => exact extent.stable holds sub

/-- The actual subpresheaf of the represented cube cut out by an
    allowed extent. Its points are invariant under cube equivalence. -/
abbrev representedFace (extent : Extent d) : Presheaf.{m} where
  At e := {candidate : (cubeParameters.{m} d).At e // faceMember extent candidate}
  restrict point sub := ⟨(cubeParameters.{m} d).restrict point.val sub,
    member_restrict extent point.val point.property sub⟩
  identity point := Subtype.ext ((cubeParameters.{m} d).identity point.val)
  compose point first next := Subtype.ext ((cubeParameters.{m} d).compose point.val first next)
  congruent := by
    intro e f point first next same
    exact Subtype.ext ((cubeParameters.{m} d).congruent point.val same)

def faceInclusion (extent : Extent d) : Map (representedFace.{m} extent) (cubeParameters.{m} d) :=
  ⟨Subtype.val, fun _ _ => rfl⟩

private def namedFace (extent : Extent d) (probe : CubeSub d e) (holds : extent.holds probe) :
    (representedFace.{m} extent).At e :=
  ⟨⟨Quot.mk _ probe⟩, holds⟩

private def fromFaceMap (extent : Extent d) (side : Map (representedFace.{m} extent) A) :
    Partial A extent where
  value probe active := side.apply (namedFace extent probe active)
  natural probe sub active _later := side.natural (namedFace extent probe active) sub
  congruent same _ _ := congrArg side.apply (Subtype.ext (congrArg ULift.up (Quot.sound same)))

/-- A literal diagonal in a represented-face square of presheaf maps. -/
structure RepresentedFill (over : Map A B) (extent : Extent d)
    (side : Map (representedFace.{m} extent) A) (base : Map (cubeParameters.{m} d) B) where
  value : Map (cubeParameters.{m} d) A
  onFace : (faceInclusion extent).thenMap value = side
  onBase : value.thenMap over = base

/-- The chosen cube fillers give diagonals against actual represented
    face inclusions. Both triangles are natural equalities of maps. -/
def fillRepresented {cof : Cofibrations} (over : Map A B) (lifts : CubeLifting.HasFillers over cof)
    (extent : Extent d) (allowed : cof.allows extent)
    (side : Map (representedFace.{m} extent) A) (base : Map (cubeParameters.{m} d) B)
    (square : side.thenMap over = (faceInclusion extent).thenMap base) : RepresentedFill over extent side base := by
  let generic : (cubeParameters.{m} d).At d := ⟨genericCube d⟩
  have readGeneric {e} (probe : CubeSub d e) :
      (cubeParameters.{m} d).restrict generic probe = (⟨Quot.mk _ probe⟩ : (cubeParameters.{m} d).At e) :=
    congrArg ULift.up (congrArg (Quot.mk _) (cube_left_identity probe))
  have onCube : CubeLifting.OnCube over (base.apply generic) (fromFaceMap extent side) := by
    intro e probe active
    exact (congrArg (fun arrow : Map (representedFace.{m} extent) B =>
        arrow.apply (namedFace extent probe active)) square).trans
      ((congrArg base.apply (readGeneric probe).symm).trans (base.natural generic probe).symm)
  let chosen := lifts extent allowed (base.apply generic) (fromFaceMap extent side) onCube
  refine ⟨ofGeneric A chosen.value, ?_, ?_⟩
  · apply Map.equal_of_apply_eq
    intro e point
    rcases point with ⟨⟨name⟩, active⟩
    induction name using Quot.ind with
    | mk probe => exact chosen.agrees probe active
  · apply Map.equal_of_apply_eq
    intro e point
    rcases point with ⟨name⟩
    induction name using Quot.ind with
    | mk probe =>
      exact (over.natural chosen.value probe).symm.trans
        ((congrArg (fun data => B.restrict data probe) chosen.over).trans
          ((base.natural generic probe).trans (congrArg base.apply (readGeneric probe))))

end RepresentedFaces

section RepresentedSections

def representedChange (sub : CubeSub d e) : Map (cubeParameters.{m} e) (cubeParameters.{m} d) where
  apply name := ⟨(cubeMap sub).apply name.down⟩
  natural name probe := congrArg ULift.up ((cubeMap sub).natural name.down probe)

private theorem named_restriction {d e : Nat} (probe : CubeSub d e) :
    (cubeParameters.{m} d).restrict ⟨genericCube d⟩ probe =
      (⟨Quot.mk _ probe⟩ : (cubeParameters.{m} d).At e) :=
  congrArg ULift.up (congrArg (Quot.mk _) (cube_left_identity probe))

private theorem map_value_named (map : Map (cubeParameters.{m} d) A) (probe : CubeSub d e) :
    A.restrict (map.apply ⟨genericCube d⟩) probe = map.apply ⟨Quot.mk _ probe⟩ :=
  (map.natural ⟨genericCube d⟩ probe).trans (congrArg map.apply (named_restriction probe))

variable {projection : Map A (cubeParameters.{m} d)}

/-- Relative homotopy of natural sections, expressed on the actual
    represented cylinder and its lateral subpresheaf. -/
structure SectionLine (left right : SectionOver projection) (extent : Extent d) where
  value : Map (cubeParameters.{m} (d+1)) A
  over : value.thenMap projection = representedChange (weakenAt d)
  lower : (representedChange (CubeSub.close false)).thenMap value = left.value
  upper : (representedChange (CubeSub.close true)).thenMap value = right.value
  fixedFace : (faceInclusion (extent.pull (weakenAt d))).thenMap value =
    (faceInclusion (extent.pull (weakenAt d))).thenMap ((representedChange (weakenAt d)).thenMap left.value)

/-- Two natural sections over a representable admit an actual relative
    homotopy when they already agree on the prescribed face. -/
noncomputable def joinSections (lifts : CubeLifting.HasFillers projection Cofibrations.original)
    (left right : SectionOver projection) (extent : Extent d) (allowed : Cofibrations.original.allows extent)
    (fixed : (faceInclusion extent).thenMap left.value = (faceInclusion extent).thenMap right.value) :
    SectionLine left right extent := by
  let generic : (cubeParameters.{m} d).At d := ⟨genericCube d⟩
  let rawLeft := left.value.apply generic
  let rawRight := right.value.apply generic
  have side : agreesOn rawLeft rawRight extent := by
    intro e probe visible
    have values := congrArg (fun arrow : Map (representedFace.{m} extent) A =>
      arrow.apply (namedFace extent probe visible)) fixed
    exact (map_value_named left.value probe).trans (values.trans (map_value_named right.value probe).symm)
  let line := fillOriginalLine rawLeft rawRight extent side projection generic lifts allowed
    (left.atBase generic) (right.atBase generic)
  refine ⟨ofGeneric A line.value, ?_, ?_, ?_, ?_⟩
  · apply Map.equal_of_apply_eq
    intro e point
    rcases point with ⟨name⟩
    induction name using Quot.ind with
    | mk probe =>
      exact (projection.natural line.value probe).symm.trans
        ((congrArg (fun value => (cubeParameters.{m} d).restrict value probe) line.overCube).trans
          (((cubeParameters.{m} d).compose generic (weakenAt d) probe).trans
            (named_restriction ((weakenAt d).thenDo probe))))
  · apply Map.equal_of_apply_eq
    intro e point
    rcases point with ⟨name⟩
    induction name using Quot.ind with
    | mk probe =>
      exact (A.compose line.value (CubeSub.close false) probe).symm.trans
        ((congrArg (fun value => A.restrict value probe) line.lower).trans (map_value_named left.value probe))
  · apply Map.equal_of_apply_eq
    intro e point
    rcases point with ⟨name⟩
    induction name using Quot.ind with
    | mk probe =>
      exact (A.compose line.value (CubeSub.close true) probe).symm.trans
        ((congrArg (fun value => A.restrict value probe) line.upper).trans (map_value_named right.value probe))
  · apply Map.equal_of_apply_eq
    intro e point
    rcases point with ⟨⟨name⟩, shown⟩
    induction name using Quot.ind with
    | mk probe =>
      exact (line.fixedSide probe shown).trans (map_value_named left.value ((weakenAt d).thenDo probe))

end RepresentedSections

namespace ActualAssignments

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RepresentableSeedCubes
open RowImage (Strict)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig)
  (typed : ConsequentLaws.Typed (C := C) written) (sort : J.Obj)
  {source target : Model C written} (maps : Strict source.rows target.rows)

set_option hygiene false in
local notation "Assign(" model ")" => assignments written typed sort model
set_option hygiene false in
local notation "Post" => postcompose written typed sort maps

/-- Combine two actual strict assignments with a common target into
    a signed cubical homotopy, retaining any prescribed lateral face. -/
noncomputable def assignmentLine
    (certified : LeftLeg Cofibrations.original maps.1) {e : Nat}
    (left right : (Assign(source)).At e) (selected : (Assign(target)).At e) (face : Extent e)
    (allowed : Cofibrations.original.allows face) (same : agreesOn left right face)
    (first : (Post).apply left = selected) (second : (Post).apply right = selected) :
    RelativeLine left right face (Post) selected :=
  fillOriginalLine left right face same (Post) selected
    (assignmentFillers written typed sort maps (certified sort)) allowed first second

set_option hygiene false in
local notation "Lift(" selected ")" => liftFamily written typed sort maps selected
set_option hygiene false in
local notation "Projection(" selected ")" => liftProjection written typed sort maps selected

/-- A section on the whole representable parameter of the fixed
    assignment. Its projection is the literal identity. -/
noncomputable def relativeSection (certified : LeftLeg Cofibrations.original maps.1)
    {d : Nat} (selected : (Assign(target)).At d) :
    SectionOver (Projection(selected)) :=
  chooseSection (liftFamilyFillers written typed sort maps (certified sort) selected) ⟨.bottom,rfl⟩

noncomputable def relativeCenter (certified : LeftLeg Cofibrations.original maps.1)
    {d e : Nat} (selected : (Assign(target)).At d) (point : (Lift(selected)).At e) :
    (Lift(selected)).At e :=
  (relativeSection written typed sort maps certified selected).center point

/-- Every generalized relative lift contracts over its own parameter,
    by a cube fixing the whole prescribed face of strict assignments. -/
noncomputable def relativeContraction (certified : LeftLeg Cofibrations.original maps.1)
    {d e : Nat} (selected : (Assign(target)).At d)
    (point : (Lift(selected)).At e) (face : Extent e)
    (allowed : Cofibrations.original.allows face)
    (fixed : agreesOn point (relativeCenter written typed sort maps certified selected point) face) :
    RelativeLine point (relativeCenter written typed sort maps certified selected point) face
      (Projection(selected)) ((Projection(selected)).apply point) :=
  (relativeSection written typed sort maps certified selected).contractCube
    (liftFamilyFillers written typed sort maps (certified sort) selected) point face allowed fixed

/-- Contract a natural strict lift of the fixed assignment on its
    entire representable parameter, holding the prescribed face fixed. -/
noncomputable def relativeSectionContraction (certified : LeftLeg Cofibrations.original maps.1)
    {d : Nat} (selected : (Assign(target)).At d) (sectionMap : SectionOver (Projection(selected)))
    (face : Extent d) (allowed : Cofibrations.original.allows face)
    (fixed : (faceInclusion face).thenMap sectionMap.value =
      (faceInclusion face).thenMap (relativeSection written typed sort maps certified selected).value) :
    SectionLine sectionMap (relativeSection written typed sort maps certified selected) face :=
  joinSections (liftFamilyFillers written typed sort maps (certified sort) selected)
    sectionMap (relativeSection written typed sort maps certified selected) face allowed fixed

/-- The same certified leg lifts actual natural maps on represented
    faces of the strict relative assignment family. -/
noncomputable def relativeFaceFill (certified : LeftLeg Cofibrations.original maps.1)
    {d e : Nat} (selected : (Assign(target)).At d) (face : Extent e)
    (allowed : Cofibrations.original.allows face)
    (side : Map (representedFace.{m} face) (Lift(selected)))
    (base : Map (cubeParameters.{m} e) (cubeParameters.{m} d))
    (square : side.thenMap (Projection(selected)) = (faceInclusion face).thenMap base) :
    RepresentedFill (Projection(selected)) face side base :=
  fillRepresented (Projection(selected)) (liftFamilyFillers written typed sort maps (certified sort) selected)
    face allowed side base square

end ActualAssignments

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RelativeSeedCylinders
