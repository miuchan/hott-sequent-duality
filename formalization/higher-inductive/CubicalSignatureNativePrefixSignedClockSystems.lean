import CubicalSignatureNativePrefixBoundaryGeometry
import CubicalSignatureNativeClockEndpoints
import CubicalSignatureRepresentableSeedCubes

namespace NatCubical.Glue.Sections.SignatureNativePrefixSignedClockSystems

open BoundSides (CubeSub Dimension)
open RelativeMapHomotopy (endPosition)
open SignatureIdentityCompiler (Context)
open SignatureNativePathInputRule (Clock)
open SignatureNativeClockEndpoints (readSign readSign_end)
open PrincipalMatching.DecodedConstructors.RepresentableSeedCubes (cubeParameters)
open SignatureNativeGuardedCellFilling (pullFace)
open SignatureNativePrefixExpressions (Shape Morphism external indices)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixBoundarySystems (Piece Patch active Agree Compatible Assembled)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

abbrev ClockCube (n : Nat) : Context.{u} := cubeParameters.{u+1} n

private abbrev ClockFace (K : Context.{u}) := CofibrantParameterFace Cofibrations.original K

private def oneName : Map Clock.{u} (representable 1) :=
  ⟨ULift.down, fun _ _ => rfl⟩

/-- A coordinate reads the entire quotient cube along one selected axis. -/
def clockAt {n : Nat} (axis : Fin n) : Map (ClockCube.{u} n) Clock.{u} where
  apply point := ⟨Quot.lift (fun move : CubeSub n _ => (Quot.mk _ (fun _ : Fin 1 => move axis) : (representable 1).At _))
    (fun _ _ same => Quot.sound (fun _ valuation => same axis valuation)) point.down⟩
  natural point sub := by
    rcases point with ⟨point⟩
    induction point using Quot.ind with
    | mk names => rfl

/-- A single signed face on the representable interval. -/
def single (side : Bool) : ClockFace Clock.{u} :=
  CofibrantParameterFace.ofExtent (Extent.newest 0 side) (Extent.newest_allowed 0 side) oneName.{u}

theorem single_holds {d : Nat} (side : Bool) (tick : Clock.{u}.At d) :
    (single side).Holds tick ↔ tick.down = endPosition side := by
  constructor
  · rcases tick with ⟨tick⟩
    induction tick using Quot.ind with
    | mk raw =>
      intro active
      have selected := (CofibrantParameterFace.ofExtent_holds_name (Extent.newest 0 side)
        (Extent.newest_allowed 0 side) oneName.{u} ⟨Quot.mk _ raw⟩ raw rfl).mp active
      apply Quot.sound
      intro axis valuation
      have axis_zero : axis = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ axis.isLt))
      subst axis
      cases side
      · exact Extent.newest_evaluates false raw selected valuation
      · exact Extent.newest_evaluates true raw selected valuation
  · rcases tick with ⟨tick⟩
    change tick = endPosition side → _
    rintro rfl
    apply (CofibrantParameterFace.ofExtent_holds_name (Extent.newest 0 side)
      (Extent.newest_allowed 0 side) oneName.{u} ⟨endPosition side⟩
      (fun _ => if side then .top else .bottom) rfl).mpr
    cases side <;> rfl

/-- The coordinate face is the actual pullback of the signed clock face. -/
def face {n : Nat} (axis : Fin n) (side : Bool) : ClockFace (ClockCube.{u} n) :=
  pullFace (single side) (clockAt axis)

theorem face_holds {n d : Nat} (axis : Fin n) (side : Bool) (point : (ClockCube.{u} n).At d) :
    (face axis side).Holds point ↔ ((clockAt axis).apply point).down = endPosition side :=
  single_holds side ((clockAt axis).apply point)

/-- This also tests the actual face after every generalized probe. -/
theorem face_probe {n d e : Nat} (axis : Fin n) (side : Bool) (point : (ClockCube.{u} n).At d)
    (sub : CubeSub d e) :
    ((face axis side).extent point).holds sub ↔
      ((Clock.{u}).restrict ((clockAt axis).apply point) sub).down = endPosition side := by
  rw [← (face axis side).restriction_holds point sub, face_holds]
  exact Iff.of_eq (congrArg (fun time : Clock.{u}.At e => time.down = endPosition side)
    ((clockAt axis).natural point sub).symm)

theorem faces_disjoint {n d : Nat} (axis : Fin n) (point : (ClockCube.{u} n).At d)
    (lower : (face axis false).Holds point) (upper : (face axis true).Holds point) : False := by
  have same := ((face_holds axis false point).mp lower).symm.trans ((face_holds axis true point).mp upper)
  exact Bool.noConfusion ((readSign_end false).symm.trans ((congrArg readSign same).trans (readSign_end true)))

abbrev Clause (n : Nat) := Fin n × Bool

/-- Enumerate the two signed faces of each coordinate once. -/
def clauses (n : Nat) : List (Clause n) :=
  (List.finRange n).flatMap (fun axis => [(axis, false), (axis, true)])

theorem mem_clauses {n : Nat} (clause : Clause n) : clause ∈ clauses n := by
  rcases clause with ⟨axis, side⟩
  apply List.mem_flatMap.mpr
  refine ⟨axis, List.mem_finRange axis, ?_⟩
  cases side <;> simp

theorem clauses_length (n : Nat) : (clauses n).length = 2 * n := by
  have paired (axes : List (Fin n)) :
      (axes.flatMap (fun axis => [(axis, false), (axis, true)])).length = 2 * axes.length := by
    induction axes with
    | nil => rfl
    | cons axis rest induction =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        Nat.zero_add, induction, Nat.mul_add, Nat.mul_one]
      omega
  simpa [clauses] using paired (List.finRange n)

private def unionClauses {n : Nat} : List (Clause n) → ClockFace (ClockCube.{u} n)
  | [] => SignatureNativePrefixBoundarySystems.empty _
  | clause :: rest => (face clause.1 clause.2).union (unionClauses rest)

/-- The full signed boundary, including the empty boundary in rank zero. -/
def boundary (n : Nat) : ClockFace (ClockCube.{u} n) :=
  unionClauses (clauses n)

private theorem unionClause_holds {n d : Nat} (ids : List (Clause n)) (point : (ClockCube.{u} n).At d) :
    (unionClauses ids).Holds point ↔
      ∃ clause ∈ ids, ((clockAt clause.1).apply point).down = endPosition clause.2 := by
  induction ids with
  | nil =>
    exact ⟨fun live => (Extent.empty_elim live).elim, fun ⟨_, found, _⟩ => (List.not_mem_nil found).elim⟩
  | cons clause rest induction =>
    change ((face clause.1 clause.2).Holds point ∨ (unionClauses rest).Holds point) ↔ _
    rw [face_holds, induction]
    constructor
    · rintro (first | ⟨id, listed, read⟩)
      · exact ⟨clause, List.mem_cons_self, first⟩
      · exact ⟨id, List.mem_cons_of_mem clause listed, read⟩
    · rintro ⟨id, listed, read⟩
      rcases List.mem_cons.mp listed with rfl | tail
      · exact .inl read
      · exact .inr ⟨id, tail, read⟩

theorem boundary_holds {n d : Nat} (point : (ClockCube.{u} n).At d) :
    (boundary n).Holds point ↔ ∃ (axis : Fin n) (side : Bool), ((clockAt axis).apply point).down = endPosition side := by
  change (unionClauses (clauses n)).Holds point ↔ _
  rw [unionClause_holds]
  exact ⟨fun ⟨⟨axis, side⟩, _, found⟩ => ⟨axis, side, found⟩,
    fun ⟨axis, side, found⟩ => ⟨(axis, side), mem_clauses (axis, side), found⟩⟩

theorem boundary_probe {n d e : Nat} (point : (ClockCube.{u} n).At d) (sub : CubeSub d e) :
    ((boundary n).extent point).holds sub ↔
      ∃ (axis : Fin n) (side : Bool), ((Clock.{u}).restrict ((clockAt axis).apply point) sub).down = endPosition side := by
  rw [← (boundary n).restriction_holds point sub, boundary_holds]
  constructor
  · rintro ⟨axis, side, read⟩
    exact ⟨axis, side, (congrArg ULift.down ((clockAt axis).natural point sub)).trans read⟩
  · rintro ⟨axis, side, read⟩
    exact ⟨axis, side, (congrArg ULift.down ((clockAt axis).natural point sub)).symm.trans read⟩

section Assembly

variable {n : Nat} {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {input : Shape P} {parameter : Morphism input (external P (ClockCube.{u} n))}
  {result : Morphism input (indices P)}

abbrev Pieces (parameter : Morphism input (external P (ClockCube.{u} n))) (result : Morphism input (indices P)) :=
  (id : Clause n) → Piece parameter result (face id.1 id.2)

variable (pieces : Pieces parameter result)

def patch (id : Clause n) : Patch parameter result :=
  ⟨face id.1 id.2, pieces id⟩

def patches : List (Patch parameter result) :=
  (clauses n).map (patch pieces)

theorem mem_patches (id : Clause n) : patch pieces id ∈ patches pieces :=
  List.mem_map.mpr ⟨id, mem_clauses id, rfl⟩

/-- Intersection data are needed only between distinct axes. Opposite
    signs of the same axis have no shared generalized probes. -/
abbrev DifferentAxisAgreement :=
  ∀ first next : Clause n, first.1 ≠ next.1 → Agree (pieces first) (pieces next)

variable (overlap : DifferentAxisAgreement pieces)

include overlap in
theorem piece_agrees (first next : Clause n) : Agree (pieces first) (pieces next) := by
  intro X d point visibleFirst visibleNext
  by_cases different : first.1 ≠ next.1
  · exact overlap first next different X point visibleFirst visibleNext
  · let profile := (parameter.map X).apply point
    have sameAxis : first.1 = next.1 := Classical.byContradiction different
    have firstName := (face_holds first.1 first.2 profile).mp visibleFirst
    have nextName := (face_holds next.1 next.2 profile).mp visibleNext
    have sameClock : endPosition (e := d) first.2 = endPosition next.2 :=
      firstName.symm.trans ((congrArg (fun axis => ((clockAt axis).apply profile).down) sameAxis).trans nextName)
    have sameSign := (readSign_end first.2).symm.trans ((congrArg readSign sameClock).trans (readSign_end next.2))
    have sameClause : first = next := Prod.ext sameAxis sameSign
    cases sameClause
    rfl

include overlap in
theorem compatible : Compatible (patches pieces) := by
  apply List.pairwise_map.mpr
  have build (ids : List (Clause n)) : ids.Pairwise
      (fun first next => Agree (pieces first) (pieces next)) := by
    induction ids with
    | nil => exact .nil
    | cons first rest induction =>
      exact .cons (fun next _ => piece_agrees pieces overlap first next) induction
  exact build _

theorem union_patches : SignatureNativePrefixBoundarySystems.union (patches pieces) = boundary n := by
  have build (ids : List (Clause n)) :
      SignatureNativePrefixBoundarySystems.union (ids.map (patch pieces)) = unionClauses ids := by
    induction ids with
    | nil => rfl
    | cons first rest induction =>
      exact congrArg ((face first.1 first.2).union) induction
  exact build _

/-- The checked pieces form the actual boundary system of the indexed cube. -/
def assemble : Assembled (patches pieces) :=
  SignatureNativePrefixBoundarySystems.assemble _ (compatible pieces overlap)

theorem assemble_reads (id : Clause n) (X : C.Obj) {d : Nat} (point : (input.space X).At d)
    (visible : active parameter (face id.1 id.2) X point) :
    (assemble pieces overlap).piece.read X point
      (SignatureNativePrefixBoundarySystems.covered (mem_patches pieces id) X point visible) =
      (pieces id).read X point visible :=
  (assemble pieces overlap).reads _ (mem_patches pieces id) X point visible

/-- Regard the assembled value on the fixed canonical boundary face. -/
def onBoundary : Piece parameter result (boundary n) :=
  (union_patches pieces) ▸ (assemble pieces overlap).piece

private theorem read_cast {before after : ClockFace (ClockCube.{u} n)}
    (same : before = after) (part : Piece parameter result before) (X : C.Obj) {d : Nat}
    (point : (input.space X).At d) (seen : active parameter before X point) :
    (same ▸ part : Piece parameter result after).read X point
      ((congrArg (fun face => active parameter face X point) same) ▸ seen) =
      part.read X point seen := by
  cases same
  rfl

theorem onBoundary_reads (id : Clause n) (X : C.Obj) {d : Nat} (point : (input.space X).At d)
    (visible : active parameter (face id.1 id.2) X point)
    (atBoundary : active parameter (boundary n) X point) :
    (onBoundary pieces overlap).read X point atBoundary = (pieces id).read X point visible :=
  (read_cast (union_patches pieces) (assemble pieces overlap).piece X point
    (SignatureNativePrefixBoundarySystems.covered (mem_patches pieces id) X point visible)).trans
    (assemble_reads pieces overlap id X point visible)

end Assembly

section OmitAxis

open SignatureNativeGuardedCellFilling (faceContext inclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

private def skip {n : Nat} (axis : Fin (n+1)) (name : Fin n) : Fin (n+1) :=
  if before : name.val < axis.val then ⟨name.val, by omega⟩ else ⟨name.val + 1, by omega⟩

private theorem skip_ne {n : Nat} (axis : Fin (n+1)) (name : Fin n) : skip axis name ≠ axis := by
  intro same
  have read := congrArg Fin.val same
  unfold skip at read
  split at read
  · change name.val = axis.val at read
    omega
  · change name.val + 1 = axis.val at read
    omega

private def unskip {n : Nat} (axis name : Fin (n+1)) (other : name ≠ axis) : Fin n :=
  if before : name.val < axis.val then ⟨name.val, by omega⟩
  else ⟨name.val-1, by
    have distinct : name.val ≠ axis.val := fun same => other (Fin.ext same)
    omega⟩

private theorem unskip_skip {n : Nat} (axis : Fin (n+1)) (name : Fin n) :
    unskip axis (skip axis name) (skip_ne axis name) = name := by
  apply Fin.ext
  unfold unskip
  by_cases before : name.val < axis.val
  · have read : (skip axis name).val = name.val := by simp [skip, before]
    rw [dite_eq_left (read.symm ▸ before)]
    exact read
  · have read : (skip axis name).val = name.val + 1 := by simp [skip, before]
    rw [dite_eq_right (by omega : ¬ (skip axis name).val < axis.val)]
    change (skip axis name).val - 1 = name.val
    omega

private theorem skip_unskip {n : Nat} (axis name : Fin (n+1)) (other : name ≠ axis) :
    skip axis (unskip axis name other) = name := by
  apply Fin.ext
  unfold skip
  by_cases before : name.val < axis.val
  · have read : (unskip axis name other).val = name.val := by simp [unskip, before]
    rw [dite_eq_left (read.symm ▸ before)]
    exact read
  · have read : (unskip axis name other).val = name.val-1 := by simp [unskip, before]
    have distinct : name.val ≠ axis.val := fun same => other (Fin.ext same)
    rw [dite_eq_right (by omega : ¬ (unskip axis name other).val < axis.val)]
    change (unskip axis name other).val + 1 = name.val
    omega

private def forgetCoordinate {n : Nat} (axis : Fin (n+1)) : CubeSub n (n+1) :=
  fun name => .literal (skip axis name) true

private def insertCoordinate {n : Nat} (axis : Fin (n+1)) (side : Bool) : CubeSub (n+1) n :=
  fun name => if same : name = axis then (if side then .top else .bottom)
    else .literal (unskip axis name same) true

private def precompose {m n : Nat} (fixed : CubeSub m n) : Map (ClockCube.{u} n) (ClockCube.{u} m) where
  apply point := ⟨Quot.lift (fun move : CubeSub n _ => Quot.mk _ (fixed.thenDo move))
    (fun _ _ same => Quot.sound (same.before fixed)) point.down⟩
  natural {d e} point sub := by
    rcases point with ⟨point⟩
    induction point using Quot.ind with
    | mk raw =>
      exact congrArg (fun move : CubeSub m e => (⟨Quot.mk _ move⟩ : (ClockCube.{u} m).At e))
        (cube_compose fixed raw sub)

def deleteAxis {n : Nat} (axis : Fin (n+1)) : Map (ClockCube.{u} (n+1)) (ClockCube.{u} n) :=
  precompose (forgetCoordinate axis)

def insert {n : Nat} (axis : Fin (n+1)) (side : Bool) : Map (ClockCube.{u} n) (ClockCube.{u} (n+1)) :=
  precompose (insertCoordinate axis side)

theorem omit_insert {n : Nat} (axis : Fin (n+1)) (side : Bool) :
    (insert axis side).thenMap (deleteAxis axis) = Map.identityMap (ClockCube.{u} n) := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point with ⟨point⟩
  induction point using Quot.ind with
  | mk raw =>
    have same : (forgetCoordinate axis).thenDo (insertCoordinate axis side) = CubeSub.identity := by
      funext name
      change insertCoordinate axis side (skip axis name) = .literal name true
      unfold insertCoordinate
      rw [dite_eq_right (skip_ne axis name), unskip_skip]
    exact congrArg (fun move : CubeSub n d => (⟨Quot.mk _ move⟩ : (ClockCube.{u} n).At d))
      ((cube_compose (forgetCoordinate axis) (insertCoordinate axis side) raw).symm.trans
        ((congrArg (fun move : CubeSub n n => move.thenDo raw) same).trans (cube_left_identity raw)))

theorem insert_signed {n d : Nat} (axis : Fin (n+1)) (side : Bool) (point : (ClockCube.{u} n).At d) :
    (face axis side).Holds ((insert axis side).apply point) := by
  apply (face_holds axis side _).mpr
  rcases point with ⟨point⟩
  induction point using Quot.ind with
  | mk raw =>
    apply Quot.sound
    intro axisName valuation
    change (((insertCoordinate axis side axis).subst raw).erase.eval valuation) =
      ((if side then Dimension.top else Dimension.bottom) : Dimension d).erase.eval valuation
    unfold insertCoordinate
    rw [dite_eq_left rfl]
    cases side <;> rfl

private def evalClock {d : Nat} (valuation : CCHMGeometry.Literal → Bool) : (representable 1).At d → Bool :=
  Quot.lift (fun clock : CubeSub 1 d => (clock 0).erase.eval valuation)
    (fun _ _ same => same 0 valuation)

theorem insert_omit_on_face {n d : Nat} (axis : Fin (n+1)) (side : Bool)
    (point : (ClockCube.{u} (n+1)).At d) (visible : (face axis side).Holds point) :
    (insert axis side).apply ((deleteAxis axis).apply point) = point := by
  have named := (face_holds axis side point).mp visible
  clear visible
  rcases point with ⟨point⟩
  induction point using Quot.ind with
  | mk raw =>
    apply congrArg ULift.up
    apply Quot.sound
    intro name valuation
    by_cases selected : name = axis
    · subst name
      have coordinate := congrArg (evalClock valuation) named
      change ((insertCoordinate axis side axis).subst ((forgetCoordinate axis).thenDo raw)).erase.eval valuation =
        (raw axis).erase.eval valuation
      unfold insertCoordinate
      rw [dite_eq_left rfl]
      cases side <;> exact coordinate.symm
    · change ((insertCoordinate axis side name).subst ((forgetCoordinate axis).thenDo raw)).erase.eval valuation =
        (raw name).erase.eval valuation
      unfold insertCoordinate
      rw [dite_eq_right selected]
      change (raw (skip axis (unskip axis name selected))).erase.eval valuation = (raw name).erase.eval valuation
      rw [skip_unskip]

/-- A signed face of a rank-((n+1)) cube has exactly the remaining (n) clocks. -/
def remainingClocks {n : Nat} (axis : Fin (n+1)) (side : Bool) :
    Iso (ClockCube.{u} n) (faceContext (face axis side)) where
  forward := ⟨fun point => ⟨(insert axis side).apply point, insert_signed axis side point⟩,
    fun point sub => Subtype.ext ((insert axis side).natural point sub)⟩
  backward := (inclusion (face axis side)).thenMap (deleteAxis axis)
  backward_forward point := congrArg (fun (move : Map (ClockCube.{u} n) (ClockCube.{u} n)) => move.apply point)
    (omit_insert axis side)
  forward_backward point := Subtype.ext (insert_omit_on_face axis side point.val point.property)

theorem remainingClocks_inclusion {n : Nat} (axis : Fin (n+1)) (side : Bool) :
    (remainingClocks axis side).forward.thenMap (inclusion (face axis side)) =
      (insert axis side : Map (ClockCube.{u} n) (ClockCube.{u} (n+1))) :=
  rfl

section RetainParameters

open SignatureAlgebraMapCubes (Parameters forget)

/-- Read the fixed clock block while retaining the arbitrary other parameter
    in the source product. -/
def profile (A : Context.{u}) (n : Nat) : Map (Parameters A n) (ClockCube.{u} n) :=
  ⟨fun point => ⟨point.2⟩, fun _ _ => rfl⟩

abbrev ProductFace (A : Context.{u}) {n : Nat} (axis : Fin (n+1)) (side : Bool) :=
  pullFace (face axis side) (profile A (n+1))

/-- The signed guard of a product with arbitrary parameters is the original
    parameter paired with precisely the remaining independent clocks. -/
def remainingOver (A : Context.{u}) {n : Nat} (axis : Fin (n+1)) (side : Bool) :
    Iso (Parameters A n) (faceContext (ProductFace A axis side)) where
  forward := ⟨fun point => ⟨(point.1, ((insert axis side : Map (ClockCube.{u} n) _).apply ⟨point.2⟩).down),
      insert_signed.{u} axis side ⟨point.2⟩⟩, fun point sub => Subtype.ext (Prod.ext rfl
        (congrArg ULift.down ((insert axis side : Map (ClockCube.{u} n) _).natural ⟨point.2⟩ sub)))⟩
  backward := ⟨fun point => (point.val.1, ((deleteAxis axis : Map _ (ClockCube.{u} n)).apply ⟨point.val.2⟩).down),
    fun point sub => Prod.ext rfl (congrArg ULift.down
      ((deleteAxis axis : Map _ (ClockCube.{u} n)).natural ⟨point.val.2⟩ sub))⟩
  backward_forward point := Prod.ext rfl (congrArg ULift.down ((remainingClocks.{u} axis side).backward_forward ⟨point.2⟩))
  forward_backward {d} point := Subtype.ext (Prod.ext rfl
    (congrArg (fun facePoint : (faceContext (face.{u} axis side)).At d => facePoint.val.down)
      ((remainingClocks.{u} axis side).forward_backward ⟨⟨point.val.2⟩, point.property⟩)))

theorem remainingOver_parameter (A : Context.{u}) {n : Nat} (axis : Fin (n+1)) (side : Bool) :
    ((remainingOver A axis side).forward.thenMap (inclusion (ProductFace A axis side))).thenMap (forget A (n+1)) =
      forget A n :=
  Map.equal_of_apply_eq fun _ => rfl

theorem remainingOver_clock (A : Context.{u}) {n : Nat} (axis : Fin (n+1)) (side : Bool) :
    ((remainingOver A axis side).forward.thenMap (inclusion (ProductFace A axis side))).thenMap (profile A (n+1)) =
      (profile A n).thenMap (insert axis side) :=
  Map.equal_of_apply_eq fun _ => rfl

end RetainParameters

end OmitAxis

end
end NatCubical.Glue.Sections.SignatureNativePrefixSignedClockSystems
