import CubicalSignatureNativePointedChoiceFilling
import CubicalSignatureBrownMappingPaths
import CubicalSignatureNativeUniverseCotensors
import CubicalSignatureRepresentableSeedCubes
import CubicalPresheafLineNaturality

namespace NatCubical.Glue.Sections.SignatureNativeTorusSquareCubeChart

open BoundSides (CubeSub Dimension)
open SquareAxes (dropBoth closeJ onK onJ kBoundary jBoundary)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths)
open SignatureAlgebraMapCubes (Parameters)
open SignatureNativePointedChoiceFilling (Cube restrict)
open SignatureNativeUniverseCotensors (exterior clocks join join_after join_congruent exterior_join clocks_join join_split
  extend extend_join extend_lift)
open PrincipalMatching.DecodedConstructors.RepresentableSeedCubes (cubeParameters)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u v

/-- Fuse the tick block first and the exterior block second. Each
    actual name is quotiented by the original De Morgan equality. -/
def fuse {n d e : Nat} (tick : (representable n).At e) (outer : (representable d).At e) :
    (representable (d+n)).At e :=
  Quot.liftOn tick
    (fun tick => Quot.liftOn outer (fun outer => Quot.mk _ (join (n := d) tick outer))
      (fun _ _ same => Quot.sound (join_congruent (fun _ _ => rfl) same)))
    (fun _ _ same => Quot.inductionOn outer fun _ => Quot.sound (join_congruent same (fun _ _ => rfl)))

theorem fuse_restrict {n d e r : Nat} (tick : (representable n).At e) (outer : (representable d).At e)
    (sub : CubeSub e r) :
    (representable (d+n)).restrict (fuse tick outer) sub =
      fuse ((representable n).restrict tick sub) ((representable d).restrict outer sub) :=
  Quot.inductionOn tick fun tick => Quot.inductionOn outer fun outer =>
    congrArg (Quot.mk _) (join_after tick outer sub)

theorem fuse_tick {n d e : Nat} (tick : (representable n).At e) (outer : (representable d).At e) :
    (cubeMap (exterior d n)).apply (fuse tick outer) = tick :=
  Quot.inductionOn tick fun tick => Quot.inductionOn outer fun outer =>
    congrArg (Quot.mk _) (exterior_join tick outer)

theorem fuse_exterior {n d e : Nat} (tick : (representable n).At e) (outer : (representable d).At e) :
    (cubeMap (clocks d n)).apply (fuse tick outer) = outer :=
  Quot.inductionOn tick fun tick => Quot.inductionOn outer fun outer =>
    congrArg (Quot.mk _) (clocks_join tick outer)

theorem fuse_split {n d e : Nat} (value : (representable (d+n)).At e) :
    fuse ((cubeMap (exterior d n)).apply value) ((cubeMap (clocks d n)).apply value) = value :=
  Quot.inductionOn value fun sub => congrArg (Quot.mk _) (join_split sub)

abbrev tickName (n d : Nat) : (representable n).At (d+n) := Quot.mk _ (exterior d n)
abbrev exteriorName (n d : Nat) : (representable d).At (d+n) := Quot.mk _ (clocks d n)

abbrev ClockCube (n : Nat) := cubeParameters.{u} n
abbrev ClockSquare := ClockCube.{u} 2

def fuseMap (n d : Nat) : Map (Parameters (ClockCube.{u} n) d) (representable (d+n)) where
  apply point := fuse point.1.down point.2
  natural point sub := fuse_restrict point.1.down point.2 sub

/-- The external square clocks and the exterior parameters have
    the exact joint representable chart. -/
def fusedIso (n d : Nat) : Iso (Parameters (ClockCube.{u} n) d) (representable (d+n)) where
  forward := fuseMap n d
  backward := ⟨fun input => (⟨(cubeMap (exterior d n)).apply input⟩, (cubeMap (clocks d n)).apply input),
    fun input sub => Prod.ext (congrArg ULift.up ((cubeMap (exterior d n)).natural input sub))
      ((cubeMap (clocks d n)).natural input sub)⟩
  backward_forward point := Prod.ext (congrArg ULift.up (fuse_tick point.1.down point.2))
    (fuse_exterior point.1.down point.2)
  forward_backward point := fuse_split point

/-- Read only the original exterior parameter in a fused chart. -/
def outerParameter (n d : Nat) : Map (Parameters (ClockCube.{u} n) d) (representable d) :=
  ⟨Prod.snd, fun _ _ => rfl⟩

variable (f : Presheaf.{u})

/-- Represent a whole scalar cube by its genuinely natural parameterized
    map on the fixed clock block. -/
def nameBlock {n d : Nat} (value : f.At (d+n)) : Cube (ClockCube.{u} n) f d :=
  (fuseMap n d).thenMap (NatCubical.Glue.Sections.nameMap value)

def readBlock {n d : Nat} (value : Cube (ClockCube.{u} n) f d) : f.At (d+n) :=
  value.apply (⟨tickName n d⟩, exteriorName n d)

theorem nameBlock_mk {n d e : Nat} (value : f.At (d+n)) (tick : CubeSub n e) (outer : CubeSub d e) :
    (nameBlock f value).apply (⟨Quot.mk _ tick⟩, Quot.mk _ outer) = f.restrict value (join tick outer) := rfl

private theorem join_tick_exterior (n d : Nat) : join (exterior d n) (clocks d n) = CubeSub.identity := by
  simpa only [cube_right_identity] using (join_split (n := d) (d := n) (CubeSub.identity : CubeSub (d+n) (d+n)))

theorem readBlock_nameBlock {n d : Nat} (value : f.At (d+n)) :
    readBlock f (nameBlock f value) = value :=
  (congrArg (f.restrict value) (join_tick_exterior n d)).trans (f.identity value)

theorem nameBlock_readBlock {n d : Nat} (value : Cube (ClockCube.{u} n) f d) :
    nameBlock f (readBlock f value) = value := by
  apply Map.equal_of_apply_eq
  rintro e ⟨⟨tick⟩, outer⟩
  induction tick using Quot.ind with
  | mk tick =>
    induction outer using Quot.ind with
    | mk outer =>
      exact (value.natural (⟨tickName n d⟩, exteriorName n d) (join tick outer)).trans
        (congrArg value.apply (Prod.ext (congrArg (fun sub => ULift.up (Quot.mk _ sub)) (exterior_join tick outer))
          (congrArg (Quot.mk _) (clocks_join tick outer))))

abbrev name {d : Nat} (value : f.At ((d+1)+1)) : Cube ClockSquare.{u} f d := nameBlock f (n := 2) (d := d) value
abbrev read {d : Nat} (value : Cube ClockSquare.{u} f d) : f.At ((d+1)+1) := readBlock f (n := 2) (d := d) value

theorem read_name {d : Nat} (value : f.At ((d+1)+1)) : read f (name f value) = value := readBlock_nameBlock f (n := 2) (d := d) value
theorem name_read {d : Nat} (value : Cube ClockSquare.{u} f d) : name f (read f value) = value := nameBlock_readBlock f (n := 2) (d := d) value

/-- The small-universe form uses the literal representable 2-cube
    without an auxiliary universe lift. -/
def nameSmall (f : Presheaf.{0}) {d : Nat} (value : f.At ((d+1)+1)) : Cube (representable 2) f d where
  apply point := (name f value).apply (⟨point.1⟩, point.2)
  natural point sub := (name f value).natural (⟨point.1⟩, point.2) sub

def readSmall (f : Presheaf.{0}) {d : Nat} (value : Cube (representable 2) f d) : f.At ((d+1)+1) :=
  value.apply (tickName 2 d, exteriorName 2 d)

theorem readSmall_nameSmall (f : Presheaf.{0}) {d : Nat} (value : f.At ((d+1)+1)) :
    readSmall f (nameSmall f value) = value := read_name f value

theorem nameSmall_readSmall (f : Presheaf.{0}) {d : Nat} (value : Cube (representable 2) f d) :
    nameSmall f (readSmall f value) = value := by
  let lifted : Cube ClockSquare.{0} f d :=
    ⟨fun point => value.apply (point.1.down, point.2), fun point sub => value.natural (point.1.down, point.2) sub⟩
  exact Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply (ULift.up point.1, point.2)) (name_read f lifted)

theorem onK_join {d e : Nat} (side : Bool) (tick : CubeSub 2 e) (outer : CubeSub d e) :
    (onK d side).holds (join (n := d) tick outer) ↔ (onK 0 side).holds tick :=
  (Extent.newest_holds side (join (n := d) (d := 2) tick outer)).trans (Extent.newest_holds side tick).symm

theorem onJ_join {d e : Nat} (side : Bool) (tick : CubeSub 2 e) (outer : CubeSub d e) :
    (onJ d side).holds (join (n := d) tick outer) ↔ (onJ 0 side).holds tick :=
  (Extent.newest_holds side (CubeSub.weaken.thenDo (join (n := d) (d := 2) tick outer))).trans
    (Extent.newest_holds side (CubeSub.weaken.thenDo tick)).symm

/-- Detect the original signed newest face by reading only the fixed
    clock block, even on a mixed substitution. -/
theorem onK_projection {d e : Nat} (side : Bool) (sub : CubeSub ((d+1)+1) e) :
    (onK d side).holds sub ↔ (onK 0 side).holds ((exterior d 2).thenDo sub) := by
  have atNames := onK_join side ((exterior d 2).thenDo sub) ((clocks d 2).thenDo sub)
  rwa [join_split] at atNames

/-- The other signed face keeps its own original clock coordinate. -/
theorem onJ_projection {d e : Nat} (side : Bool) (sub : CubeSub ((d+1)+1) e) :
    (onJ d side).holds sub ↔ (onJ 0 side).holds ((exterior d 2).thenDo sub) := by
  have atNames := onJ_join side ((exterior d 2).thenDo sub) ((clocks d 2).thenDo sub)
  rwa [join_split] at atNames

/-- The complete original four-face boundary depends only on its
    fixed two clock names, not on the exterior parameter names. -/
abbrev boundaryExtent (d : Nat) := (kBoundary d).union (jBoundary d)

theorem boundary_join {d e : Nat} (tick : CubeSub 2 e) (outer : CubeSub d e) :
    (boundaryExtent d).holds (join (n := d) (d := 2) tick outer) ↔ (boundaryExtent 0).holds tick :=
  or_congr (or_congr (onK_join false tick outer) (onK_join true tick outer))
    (or_congr (onJ_join false tick outer) (onJ_join true tick outer))

theorem boundary_projection {d e : Nat} (sub : CubeSub ((d+1)+1) e) :
    (boundaryExtent d).holds sub ↔ (boundaryExtent 0).holds ((exterior d 2).thenDo sub) := by
  have actual := boundary_join ((exterior d 2).thenDo sub) ((clocks d 2).thenDo sub)
  rwa [join_split] at actual

section Exterior

/-- Apply the raw substitution to just the exterior names while
    retaining the two newest clocks in their original order. -/
def liftExterior (n : Nat) {d e : Nat} (sub : CubeSub d e) : CubeSub (d+n) (e+n) :=
  join (n := d) (d := n) (exterior e n) (sub.thenDo (clocks e n))

theorem liftExterior_zero {d e : Nat} (sub : CubeSub d e) : liftExterior 0 sub = sub :=
  cube_right_identity sub

theorem liftExterior_succ (n : Nat) {d e : Nat} (sub : CubeSub d e) :
    liftExterior (n+1) sub = (liftExterior n sub).lift := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change join (n := d) (d := n) ((exterior e n).thenDo CubeSub.weaken)
    (sub.thenDo ((clocks e n).thenDo CubeSub.weaken)) old =
      ((join (n := d) (d := n) (exterior e n) (sub.thenDo (clocks e n))) old).subst CubeSub.weaken
  rw [← cube_compose]
  exact congrFun (join_after (exterior e n) (sub.thenDo (clocks e n)) CubeSub.weaken).symm old

theorem liftExterior_two {d e : Nat} (sub : CubeSub d e) : liftExterior 2 sub = sub.lift.lift := by
  rw [liftExterior_succ, liftExterior_succ, liftExterior_zero]

theorem liftExterior_join {n d e a : Nat} (sub : CubeSub d e) (tick : CubeSub n a) (outer : CubeSub e a) :
    (liftExterior n sub).thenDo (join (n := e) (d := n) tick outer) =
      join (n := d) (d := n) tick (sub.thenDo outer) := by
  unfold liftExterior
  rw [join_after, exterior_join, cube_compose, clocks_join]

/-- The original exterior cube substitution becomes cartesian
    reindexing of the whole parameterized map. -/
theorem nameBlock_restrict {n d e : Nat} (value : f.At (d+n)) (sub : CubeSub d e) :
    restrict (nameBlock f (n := n) (d := d) value) sub =
      nameBlock f (n := n) (d := e) (f.restrict value (liftExterior n sub)) := by
  apply Map.equal_of_apply_eq
  rintro a ⟨⟨tick⟩, outer⟩
  induction tick using Quot.ind with
  | mk tick =>
    induction outer using Quot.ind with
    | mk outer =>
      change f.restrict value (join (n := d) (d := n) tick (sub.thenDo outer)) =
        f.restrict (f.restrict value (liftExterior n sub)) (join (n := e) (d := n) tick outer)
      exact (congrArg (f.restrict value) (liftExterior_join sub tick outer).symm).trans
        (f.compose value (liftExterior n sub) (join (n := e) (d := n) tick outer)).symm

theorem name_restrict {d e : Nat} (value : f.At ((d+1)+1)) (sub : CubeSub d e) :
    restrict (name f value) sub = name f (f.restrict value sub.lift.lift) := by
  simpa only [liftExterior_two] using nameBlock_restrict f (n := 2) (d := d) value sub

theorem read_restrict {d e : Nat} (value : Cube ClockSquare.{u} f d) (sub : CubeSub d e) :
    read f (restrict value sub) = f.restrict (read f value) sub.lift.lift := by
  rw [← name_read f value, name_restrict]
  rw [read_name, read_name]

/-- The scalar square presheaf and the whole cube mapping
    presheaf agree, including each exterior restriction. -/
def cubeIso : Iso (paths (paths f)) (SignatureNativePointedChoiceFilling.maps ClockSquare.{u} f) where
  forward := ⟨name f, fun value sub => name_restrict f value sub⟩
  backward := ⟨read f, fun value sub => (read_restrict f value sub).symm⟩
  backward_forward := read_name f
  forward_backward := name_read f

theorem nameSmall_restrict (f : Presheaf.{0}) {d e : Nat} (value : f.At ((d+1)+1)) (sub : CubeSub d e) :
    restrict (nameSmall f value) sub = nameSmall f (f.restrict value sub.lift.lift) :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply (ULift.up point.1, point.2)) (name_restrict f value sub)

def smallCubeIso (f : Presheaf.{0}) :
    Iso (paths (paths f)) (SignatureNativePointedChoiceFilling.maps (representable 2) f) where
  forward := ⟨nameSmall f, fun value sub => nameSmall_restrict f value sub⟩
  backward := ⟨readSmall f, fun value sub => by
    have named : restrict value sub = nameSmall f (f.restrict (readSmall f value) sub.lift.lift) :=
      (congrArg (fun cube => restrict cube sub) (nameSmall_readSmall f value).symm).trans (nameSmall_restrict f _ sub)
    exact (readSmall_nameSmall f _).symm.trans (congrArg (readSmall f) named).symm⟩
  backward_forward := readSmall_nameSmall f
  forward_backward := nameSmall_readSmall f

end Exterior

section Clock

/-- Precompose the fixed clock without altering the exterior coordinates. -/
def clockParameter (d : Nat) {n m : Nat} (axis : CubeSub n m) :
    Map (Parameters (ClockCube.{u} m) d) (Parameters (ClockCube.{u} n) d) where
  apply point := (⟨(cubeMap axis).apply point.1.down⟩, point.2)
  natural point sub := Prod.ext (congrArg ULift.up ((cubeMap axis).natural point.1.down sub)) rfl

theorem nameBlock_clock {n m d : Nat} (value : f.At (d+n)) (axis : CubeSub n m) :
    (clockParameter d axis).thenMap (nameBlock f (n := n) (d := d) value) =
      nameBlock f (n := m) (d := d) (f.restrict value (extend d axis)) := by
  apply Map.equal_of_apply_eq
  rintro a ⟨⟨tick⟩, outer⟩
  induction tick using Quot.ind with
  | mk tick =>
    induction outer using Quot.ind with
    | mk outer =>
      change f.restrict value (join (n := d) (d := n) (axis.thenDo tick) outer) =
        f.restrict (f.restrict value (extend d axis)) (join (n := d) (d := m) tick outer)
      exact (congrArg (f.restrict value) (extend_join axis tick outer).symm).trans
        (f.compose value (extend d axis) (join (n := d) (d := m) tick outer)).symm

theorem extend_close (d : Nat) {n : Nat} (side : Bool) :
    extend d (CubeSub.close side : CubeSub (n+1) n) = (CubeSub.close side : CubeSub (d+n+1) (d+n)) := by
  funext axis
  refine Fin.cases ?_ (fun previous => ?_) axis
  · cases side <;> rfl
  · exact congrFun (join_tick_exterior n d) previous

theorem extend_closeJ (d : Nat) (side : Bool) : extend d (closeJ 0 side) = closeJ d side := by
  apply (extend_lift d (CubeSub.close side : CubeSub 1 0)).trans
  exact congrArg CubeSub.lift (extend_close d (n := 0) side)

/-- Closing the newest signed square clock exactly names the scalar
    k-face, including its original orientation. -/
theorem name_kEnd {d : Nat} (value : f.At ((d+1)+1)) (side : Bool) :
    (clockParameter d (CubeSub.close side : CubeSub 2 1)).thenMap (name f value) =
      nameBlock f (n := 1) (d := d) (f.restrict value (CubeSub.close side)) := by
  simpa only [extend_close] using nameBlock_clock f (n := 2) (m := 1) (d := d) value (CubeSub.close side)

/-- Closing the older signed square clock exactly names the scalar
    j-face. Its direction is not transposed. -/
theorem name_jEnd {d : Nat} (value : f.At ((d+1)+1)) (side : Bool) :
    (clockParameter d (closeJ 0 side)).thenMap (name f value) =
      nameBlock f (n := 1) (d := d) (f.restrict value (closeJ d side)) := by
  simpa only [extend_closeJ] using nameBlock_clock f (n := 2) (m := 1) (d := d) value (closeJ 0 side)

theorem read_kEnd {d : Nat} (value : Cube ClockSquare.{u} f d) (side : Bool) :
    readBlock f (n := 1) (d := d) ((clockParameter d (CubeSub.close side : CubeSub 2 1)).thenMap value) =
      f.restrict (read f value) (CubeSub.close side) := by
  have named := (congrArg (clockParameter d (CubeSub.close side : CubeSub 2 1)).thenMap (name_read f value).symm).trans
    (name_kEnd f (read f value) side)
  exact (congrArg (readBlock f (n := 1) (d := d)) named).trans (readBlock_nameBlock f (n := 1) (d := d) _)

theorem read_jEnd {d : Nat} (value : Cube ClockSquare.{u} f d) (side : Bool) :
    readBlock f (n := 1) (d := d) ((clockParameter d (closeJ 0 side)).thenMap value) =
      f.restrict (read f value) (closeJ d side) := by
  have named := (congrArg (clockParameter d (closeJ 0 side)).thenMap (name_read f value).symm).trans
    (name_jEnd f (read f value) side)
  exact (congrArg (readBlock f (n := 1) (d := d)) named).trans (readBlock_nameBlock f (n := 1) (d := d) _)

end Clock

section Index

variable {B : Presheaf.{v}} (over : Map f B)

theorem clocks_two (d : Nat) : clocks d 2 = dropBoth d := by
  funext coordinate
  rfl

/-- The named whole cube has the precise original exterior index,
    independent of the two fixed clock coordinates. -/
theorem name_projects {d : Nat} (value : f.At ((d+1)+1)) (base : B.At d)
    (atBase : over.apply value = B.restrict base (dropBoth d)) :
    (name f value).thenMap over = (outerParameter 2 d).thenMap (NatCubical.Glue.Sections.nameMap base) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨⟨tick⟩, outer⟩
  induction tick using Quot.ind with
  | mk tick =>
    induction outer using Quot.ind with
    | mk outer =>
      have composed : (dropBoth d).thenDo (join (n := d) (d := 2) tick outer) = outer :=
        (congrArg (fun map => map.thenDo (join (n := d) (d := 2) tick outer)) (clocks_two d).symm).trans
          (clocks_join tick outer)
      exact (over.natural value (join (n := d) (d := 2) tick outer)).symm.trans
        ((congrArg (fun index => B.restrict index (join (n := d) (d := 2) tick outer)) atBase).trans
          ((B.compose base (dropBoth d) (join (n := d) (d := 2) tick outer)).trans
            (congrArg (B.restrict base) composed)))

theorem read_projects {d : Nat} (value : Cube ClockSquare.{u} f d) (base : B.At d)
    (atBase : value.thenMap over = (outerParameter 2 d).thenMap (NatCubical.Glue.Sections.nameMap base)) :
    over.apply (read f value) = B.restrict base (dropBoth d) :=
  (congrArg (fun map => map.apply (ULift.up (tickName 2 d), exteriorName 2 d)) atBase).trans
    (congrArg (B.restrict base) (clocks_two d))

end Index
end NatCubical.Glue.Sections.SignatureNativeTorusSquareCubeChart
