import CubicalSignatureNativeUniverseRoofs
import CubicalSignatureNativeUniverseCotensors
import CubicalSignatureNativeUniverseCotensorRoofs

namespace NatCubical.Glue.Sections.SignatureNativeUniverseRelativeCotensor

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureNativeUniverseCotensors (exterior clocks join extend exterior_extend clocks_extend extend_identity extend_compose
  extend_congruent join_after join_split join_congruent extend_join)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

section Lifts

variable {U A : Presheaf.{u}} {w : Map U A} {cof : Cofibrations}

/-- The exterior probe varies while the whole finite parameter block is retained. -/
def block (family : Presheaf.{u}) (n : Nat) : Presheaf.{u} where
  At d := family.At (n+d)
  restrict value sub := family.restrict value (extend n sub)
  identity value := (congrArg (family.restrict value) (extend_identity n _)).trans (family.identity value)
  compose value sub next := (family.compose value (extend n sub) (extend n next)).trans
    (congrArg (family.restrict value) (extend_compose n sub next))
  congruent value _ _ eq := family.congruent value (extend_congruent eq)

def blockMap (w : Map U A) (n : Nat) : Map (block U n) (block A n) where
  apply := w.apply
  natural value sub := w.natural value (extend n sub)

private theorem subst_eq {d e : Nat} {a b : CubeSub d e} (same : a = b) : CubeEquivalent a b := by
  cases same
  exact fun _ _ => rfl

private abbrev specialize {n e : Nat} (ticks : CubeSub n e) := join (CubeSub.identity : CubeSub e e) ticks

private theorem specialize_after {n e f : Nat} (ticks : CubeSub n e) (sub : CubeSub e f) :
    (specialize ticks).thenDo sub = (extend n sub).thenDo (specialize (ticks.thenDo sub)) := by
  rw [join_after, cube_left_identity, extend_join, cube_right_identity]

private theorem specialized_identity (n e : Nat) :
    (extend n (exterior n e)).thenDo (specialize (clocks n e)) = CubeSub.identity := by
  rw [extend_join, cube_right_identity]
  simpa only [cube_right_identity] using (join_split (n := n) (d := e) (CubeSub.identity : CubeSub (n+e) (n+e)))

/-- A wall element of the shifted carrier gives a whole wall
    value on the face pulled to the enlarged cube. -/
private def expanded {n d : Nat} {face : Extent d} (wall : Partial (block U n) face) :
    Partial U (face.pull (exterior n d)) where
  value sub active := U.restrict (wall.value ((exterior n d).thenDo sub) active) (specialize ((clocks n d).thenDo sub))
  natural {e f} sub next active after := by
    let outer := (exterior n d).thenDo sub
    let ticks := (clocks n d).thenDo sub
    let value : U.At (n+e) := wall.value outer active
    let evaluation := specialize (ticks.thenDo next)
    have same : outer.thenDo next = (exterior n d).thenDo (sub.thenDo next) := cube_compose _ _ _
    exact (U.compose value (specialize ticks) next).trans
      ((congrArg (U.restrict value) (specialize_after ticks next)).trans
        ((U.compose value (extend n next) evaluation).symm.trans
          ((congrArg (fun cube => U.restrict cube evaluation)
            ((wall.natural outer next active (face.stable active next)).trans
              (wall.congruent (subst_eq same) (face.stable active next) after))).trans
            (congrArg (fun clock => U.restrict (wall.value ((exterior n d).thenDo (sub.thenDo next)) after) (specialize clock))
              (cube_compose (clocks n d) sub next)))))
  congruent same active after :=
    (U.congruent _ (join_congruent (fun _ _ => rfl) (same.before (clocks n d)))).trans
      (congrArg (fun value => U.restrict value (specialize _)) (wall.congruent (same.before (exterior n d)) active after))

private theorem expanded_visible {n d e : Nat} {face : Extent d} (sub : CubeSub d e) (visible : face.holds sub) :
    (face.pull (exterior n d)).holds (extend n sub) := by
  change face.holds ((exterior n d).thenDo (extend n sub))
  rw [exterior_extend]
  exact face.stable visible (exterior n e)

private theorem expanded_reads {n d e : Nat} {face : Extent d} (wall : Partial (block U n) face)
    (sub : CubeSub d e) (visible : face.holds sub) :
    (expanded wall).value (extend n sub) (expanded_visible sub visible) = wall.value sub visible := by
  let crossed := extend n sub
  let ticks := (clocks n d).thenDo crossed
  have input := (wall.congruent (subst_eq (exterior_extend n sub)) (expanded_visible sub visible)
    (face.stable visible (exterior n e))).trans
      (wall.natural sub (exterior n e) visible (face.stable visible (exterior n e))).symm
  exact (congrArg (fun value => U.restrict value (specialize ticks)) input).trans
    ((U.compose _ _ _).trans
      ((congrArg (fun name => U.restrict (wall.value sub visible) ((extend n (exterior n e)).thenDo (specialize name)))
        (clocks_extend n sub)).trans
        ((congrArg (U.restrict (wall.value sub visible)) (specialized_identity n e)).trans (U.identity _))))

private theorem expanded_over {n d : Nat} {face : Extent d} {base : (block A n).At d}
    {wall : Partial (block U n) face} (over : CubeLifting.OnCube (blockMap w n) base wall) :
    CubeLifting.OnCube w base (expanded wall) := by
  intro e sub visible
  let outer := (exterior n d).thenDo sub
  let ticks := (clocks n d).thenDo sub
  let value : U.At (n+e) := wall.value outer visible
  have chosen : w.apply value = A.restrict base (extend n outer) := over outer visible
  have rebuilt : (extend n outer).thenDo (specialize ticks) = sub := by
    rw [extend_join, cube_right_identity]
    exact join_split sub
  exact (w.natural value (specialize ticks)).symm.trans
    ((congrArg (fun cube => A.restrict cube (specialize ticks)) chosen).trans
      ((A.compose _ _ _).trans (congrArg (A.restrict base) rebuilt)))

private theorem exterior_pull {n d e : Nat} (sub : CubeSub d e) (face : Extent d) :
    (face.pull (exterior n d)).pull (extend n sub) = (face.pull sub).pull (exterior n e) := by
  apply Extent.ext_holds
  intro f next
  change face.holds ((exterior n d).thenDo ((extend n sub).thenDo next)) ↔
    face.holds (sub.thenDo ((exterior n e).thenDo next))
  rw [← cube_compose, exterior_extend, cube_compose]

private theorem expanded_pull {n d e : Nat} {face : Extent d}
    (boundary : Partial (block U n) face) (sub : CubeSub d e) :
    HEq ((expanded boundary).pull (extend n sub)) (expanded (boundary.pull sub)) := by
  apply Partial.values_heq (exterior_pull sub face)
  intro f next before after
  have outer : (exterior n d).thenDo ((extend n sub).thenDo next) = sub.thenDo ((exterior n e).thenDo next) := by
    rw [← cube_compose, exterior_extend, cube_compose]
  have ticks : (clocks n d).thenDo ((extend n sub).thenDo next) = (clocks n e).thenDo next := by
    rw [← cube_compose, clocks_extend]
  exact (congrArg (fun clock => U.restrict (boundary.value _ before) (specialize clock)) ticks).trans
    (congrArg (fun value => U.restrict value (specialize ((clocks n e).thenDo next)))
      (boundary.congruent (subst_eq outer) before after))

private theorem fills_equal (uniform : UniformFillers (over := w) cof) {d : Nat} {base otherBase : A.At d}
    {face other : Extent d} {a : Partial U face} {b : Partial U other}
    (bases : base = otherBase) (faces : face = other) (walls : HEq a b) (firstAllowed : cof.allows face) (nextAllowed : cof.allows other)
    (firstOver : CubeLifting.OnCube w base a) (nextOver : CubeLifting.OnCube w otherBase b) :
    (uniform.lifts face firstAllowed base a firstOver).value = (uniform.lifts other nextAllowed otherBase b nextOver).value := by
  cases bases
  cases faces
  cases walls
  rfl

/-- Pull a face to the entire finite parameter block before filling.
    This chosen operation is uniform in every exterior substitution. -/
def blockUniform (uniform : UniformFillers (over := w) cof) (n : Nat) :
    UniformFillers (over := blockMap w n) cof where
  lifts {d} face allowed base boundary onBase := by
    let filled := uniform.lifts (face.pull (exterior n d)) (cof.pull allowed (exterior n d)) base
      (expanded boundary) (expanded_over onBase)
    exact ⟨filled.value, filled.over, fun sub visible =>
      (filled.agrees (extend n sub) (expanded_visible sub visible)).trans (expanded_reads boundary sub visible)⟩
  natural {d e face} allowed base boundary onBase sub nextOver := by
    let enlarged := expanded boundary
    have fits : CubeLifting.OnCube w base enlarged := expanded_over onBase
    have restricted : CubeLifting.OnCube w (A.restrict base (extend n sub)) (enlarged.pull (extend n sub)) :=
      fun move visible => (fits ((extend n sub).thenDo move) visible).trans (A.compose base (extend n sub) move).symm
    exact (uniform.natural (cof.pull allowed (exterior n d)) base enlarged fits (extend n sub) restricted).trans
      (fills_equal uniform rfl (exterior_pull sub face) (expanded_pull boundary sub) _ _ restricted (expanded_over nextOver))

end Lifts

section Cotensor

open SignatureNativeUniverseCotensors (displayed asCube ofCube asCube_of asCube_restrict asCube_injective element)
open SignatureNativeUniverseRoofs (Model Arrow)

variable {B : Context.{u}} {U A : Model B} (w : Arrow U A) (n : Nat)

private def blockRead (U : Model B) (n : Nat) : Map (displayed U n).total (block U.family.total n) :=
  ⟨asCube U n, asCube_restrict U n⟩

private def postAt {d : Nat} (point : (displayed U n).total.At d) : (displayed A n).total.At d :=
  ofCube A n point.1 (w.value.apply (asCube U n point)) (w.over (asCube U n point))

private theorem postAt_block {d : Nat} (point : (displayed U n).total.At d) :
    asCube A n (postAt w n point) = w.value.apply (asCube U n point) :=
  asCube_of A n point.1 (w.value.apply (asCube U n point)) (w.over (asCube U n point))

/-- Apply the native arrow to the entire block cube, without requiring
    preservation of its chosen composition operations. -/
def postcompose : FamilyMap (displayed U n).projection (displayed A n).projection (Map.identityMap B) where
  value := {
    apply := postAt w n
    natural point sub := by
      apply asCube_injective A n
      exact (asCube_restrict A n (postAt w n point) sub).symm.trans
        ((congrArg (fun cube => A.family.total.restrict cube (extend n sub)) (postAt_block w n point)).trans
          ((w.value.natural (asCube U n point) (extend n sub)).trans
            ((congrArg w.value.apply (asCube_restrict U n point sub)).trans
              (postAt_block w n ((displayed U n).total.restrict point sub)).symm))) }
  over _ := rfl

theorem postcompose_block {d : Nat} (point : (displayed U n).total.At d) :
    asCube A n ((postcompose w n).value.apply point) = w.value.apply (asCube U n point) :=
  postAt_block w n point

theorem postcompose_element {d : Nat} (point : (displayed U n).total.At d) (ticks : CubeSub n d) :
    element A n ((postcompose w n).value.apply point) ticks = w.value.apply (element U n point ticks) :=
  (congrArg (fun cube => A.family.total.restrict cube (specialize ticks)) (postcompose_block w n point)).trans
    (w.value.natural (asCube U n point) (specialize ticks))

variable (uniform : UniformFillers (over := w.value) Cofibrations.original)

private abbrev codedWall {d : Nat} {face : Extent d} (boundary : Partial (displayed U n).total face) :=
  CubeLifting.mapPartial (blockRead U n) boundary

private theorem coded_wall_over {d : Nat} {face : Extent d} {base : (displayed A n).total.At d}
    {boundary : Partial (displayed U n).total face} (checked : CubeLifting.OnCube (postcompose w n).value base boundary) :
    CubeLifting.OnCube (blockMap w.value n) (asCube A n base) (codedWall n boundary) := by
  intro e sub visible
  exact (postcompose_block w n (boundary.value sub visible)).symm.trans
    ((congrArg (asCube A n) (checked sub visible)).trans (asCube_restrict A n base sub).symm)

private def filledBlock {d : Nat} {face : Extent d} (allowed : Cofibrations.original.allows face)
    (base : (displayed A n).total.At d) (boundary : Partial (displayed U n).total face)
    (checked : CubeLifting.OnCube (postcompose w n).value base boundary) :=
  (blockUniform uniform n).lifts face allowed (asCube A n base) (codedWall n boundary) (coded_wall_over w n checked)

private def filledRelative {d : Nat} {face : Extent d} (allowed : Cofibrations.original.allows face)
    (base : (displayed A n).total.At d) (boundary : Partial (displayed U n).total face)
    (checked : CubeLifting.OnCube (postcompose w n).value base boundary) :
    CubeLifting.Fill (postcompose w n).value base boundary := by
  let original := filledBlock w n uniform allowed base boundary checked
  have stays : original.value.1 = B.restrict base.1 (exterior n d) :=
    (w.over original.value).symm.trans (congrArg A.family.projection.apply original.over)
  let output := ofCube U n base.1 original.value stays
  have payload : asCube U n output = original.value := asCube_of U n _ _ _
  refine ⟨output, asCube_injective A n ?_, ?_⟩
  · exact (postcompose_block w n output).trans ((congrArg w.value.apply payload).trans original.over)
  · intro e sub visible
    apply asCube_injective U n
    exact (asCube_restrict U n output sub).symm.trans
      ((congrArg (fun cube => U.family.total.restrict cube (extend n sub)) payload).trans (original.agrees sub visible))

private theorem filledRelative_block {d : Nat} {face : Extent d} (allowed : Cofibrations.original.allows face)
    (base : (displayed A n).total.At d) (boundary : Partial (displayed U n).total face)
    (checked : CubeLifting.OnCube (postcompose w n).value base boundary) :
    asCube U n (filledRelative w n uniform allowed base boundary checked).value =
      (filledBlock w n uniform allowed base boundary checked).value :=
  let original := filledBlock w n uniform allowed base boundary checked
  asCube_of U n base.1 original.value ((w.over original.value).symm.trans (congrArg A.family.projection.apply original.over))

/-- Uniform marking survives postcomposition on the small, literal cotensor. -/
def postcomposeUniform : UniformFillers (over := (postcompose w n).value) Cofibrations.original where
  lifts _ allowed base boundary checked := filledRelative w n uniform allowed base boundary checked
  natural allowed base boundary checked sub shifted := by
    apply asCube_injective U n
    let chosen := blockUniform uniform n
    let enlarged := codedWall n boundary
    let named := asCube A n base
    have fits : CubeLifting.OnCube (blockMap w.value n) named enlarged := coded_wall_over w n checked
    have nextFits : CubeLifting.OnCube (blockMap w.value n) ((block A.family.total n).restrict named sub) (enlarged.pull sub) :=
      fun move visible => (fits (sub.thenDo move) visible).trans ((block A.family.total n).compose named sub move).symm
    have boxes : HEq (enlarged.pull sub) (codedWall n (boundary.pull sub)) :=
      Partial.values_heq rfl fun {_} _ _ _ => rfl
    have thenFill := (chosen.natural allowed named enlarged fits sub nextFits).trans
      (fills_equal chosen (asCube_restrict A n base sub) rfl boxes
        (Cofibrations.original.pull allowed sub) (Cofibrations.original.pull allowed sub) nextFits (coded_wall_over w n shifted))
    refine (asCube_restrict U n _ sub).symm.trans ?_
    exact (congrArg (fun cube => U.family.total.restrict cube (extend n sub)) (filledRelative_block w n uniform allowed base boundary checked)).trans
      (thenFill.trans (filledRelative_block w n uniform _ _ _ shifted).symm)

end Cotensor

section Currying

open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeUniverseEnrichedRoofs (NativeCotensor Cube)
open SignatureNativeUniverseCotensors (cotensor displayed readFamily nameFamily read_name name_read read_precompose)

variable {B : Context.{u}}

/-- The relative roof interface uses the actual small cotensor and its
    two original currying operations. -/
def literalCotensor (B : Context.{u}) (rank : Nat) : NativeCotensor B rank where
  model U := cotensor U rank
  read {A U} := readFamily U rank (over := A.family.projection)
  name {A U} := nameFamily U rank (over := A.family.projection)
  read_name {A U} := read_name U rank (over := A.family.projection)
  name_read {A U} := name_read U rank (over := A.family.projection)
  read_precompose {_ _ U} f g := read_precompose U rank f g

variable {U A T : Model B} (w : Arrow U A) (n : Nat)

private theorem read_postcompose (name : Arrow T (cotensor U n)) :
    (literalCotensor B n).read (name.thenFamily (postcompose w n)) =
      ((literalCotensor B n).read name).thenMap (Cube.constant w) := by
  apply FamilyMap.equal_of_value_eq
  rintro d ⟨argument, stamp⟩
  induction stamp using Quot.ind with
  | mk ticks => exact postcompose_element w n (name.value.apply argument) ticks

/-- Applying a constant cube diagonally is precisely the already verified
    postcomposition on block payloads. -/
theorem diagonal_postcompose :
    (literalCotensor B n).diagonal (Cube.constant w) = (postcompose w n : Arrow (cotensor U n) (cotensor A n)) := by
  apply (literalCotensor B n).read_injective
  exact ((literalCotensor B n).read_name _).trans
    (read_postcompose w n (FamilyMap.identityFamily (cotensor U n).family.projection)).symm

def diagonalUniform (uniform : UniformFillers (over := w.value) Cofibrations.original) :
    UniformFillers (over := ((literalCotensor B n).diagonal (Cube.constant w)).value) Cofibrations.original := by
  rw [diagonal_postcompose]
  exact postcomposeUniform w n uniform

theorem preservesMarking (marked : Marked w) : Marked ((literalCotensor B n).diagonal (Cube.constant w)) :=
  marked.elim fun uniform => ⟨diagonalUniform w n uniform⟩

end Currying

end
end NatCubical.Glue.Sections.SignatureNativeUniverseRelativeCotensor
