import CubicalSignatureNativeRelativePathLiftSpan
import CubicalSignatureNativeUniverseMappingPaths
import CubicalSignatureNativeUniverseRoofs
import CubicalSignatureNativeSourceMappingPaths
import CubicalSignatureNativeMappingPathMarkAction
import CubicalSignatureNativeSquareLiftMoves
import CubicalSignatureNativePairedUniformMoves

namespace NatCubical.Glue.Sections.SignatureNativeForwardPathFusion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeUniverseMappingPaths (triples first last pack unpack pack_unpack unpack_pack trajectory literal)
open SignatureNativeRelativePathLiftSpan (atEnd squareLifts squareUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths constant)
open BrownMappingPathFibration (relativeEnds relativeEndsMap RelativeEnds)
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u
noncomputable section

variable {K : Context.{u}} {X Y Z : Model K} (f : Arrow X Y) (g : Arrow Y Z)

/-- Retain the complete first relative trajectory and the proposed
    final value in the same original profile. -/
abbrev parameters := Z.family.projection.pullback (triples f).family.projection

private abbrev alpha {d : Nat} (x : (parameters f (Z := Z)).At d) := x.val.1
private abbrev z {d : Nat} (x : (parameters f (Z := Z)).At d) := x.val.2
private abbrev profile {d : Nat} (x : (parameters f (Z := Z)).At d) := x.val.1.1

private def base : Map (parameters f (Z := Z)) K :=
  (Z.family.projection.pullbackProjection (triples f).family.projection).thenMap (triples f).family.projection

private abbrev stationary := (base f (Z := Z)).thenMap (constant K)
private abbrev wholeBase := (stationary f (Z := Z)).thenMap (applyPaths (constant K))

private def initial : Map (parameters f (Z := Z)) (paths Z.family.total) where
  apply x := g.value.apply ((trajectory f).line (alpha f x))
  natural _x sub := (g.value.natural _ sub.lift).trans (congrArg g.value.apply ((trajectory f).natural _ sub))

private def final : Map (parameters f (Z := Z)) (paths Z.family.total) :=
  (Z.family.projection.pullbackForget (triples f).family.projection).thenMap (constant Z.family.total)

private theorem boundary_over (side : Bool) {d : Nat} (x : (parameters f (Z := Z)).At d) :
    Z.family.projection.apply (if side then (final f).apply x else (initial f g).apply x) =
      K.restrict ((wholeBase f).apply x) (CubeSub.close side) := by
  cases side
  · exact (g.over ((trajectory f).line (alpha f x))).trans
      (((trajectory f).lineAt (alpha f x)).trans (restrict_weaken_close K _ false).symm)
  · exact (Z.family.projection.natural (z f x) CubeSub.weaken).symm.trans
      ((congrArg (fun k => K.restrict k CubeSub.weaken) x.property).trans
        (restrict_weaken_close K _ true).symm)

/-- The two full prescribed sides of the composition square are the
    image of the first line and the constant final value. -/
def sides : Map (parameters f (Z := Z)) (paths (relativeEnds Z.family.projection)) where
  apply x := ⟨(wholeBase f).apply x, fun side => if side then (final f).apply x else (initial f g).apply x,
    fun side => boundary_over f g side x⟩
  natural x sub := RelativeEnds.ext _ ((wholeBase f).natural x sub) (funext fun side => by
    cases side
    · exact (initial f g).natural x sub
    · exact (final f).natural x sub)

/-- Whole squares over the exact first trajectory and final endpoint. -/
abbrev squares := squareLifts Z.family.projection (sides f g)

abbrev wallSpace (side : Bool) :=
  SignatureNativeRelativePathLiftSpan.endSpace (relativeEndsMap Z.family.projection) (sides f g) side

abbrev wall (side : Bool) := atEnd (relativeEndsMap Z.family.projection) (sides f g) side

def wallUniform (side : Bool) : UniformFillers (over := wall f g side) Cofibrations.original :=
  squareUniform Z.family.projection (sides f g) Z.kan side

private theorem sides_base (side : Bool) {d : Nat} (p : (parameters f (Z := Z)).At d) :
    ((endpoint (relativeEnds Z.family.projection) side).apply ((sides f g).apply p)).named =
      K.restrict (profile f p) CubeSub.weaken :=
  (restrict_weaken_lift K _ (CubeSub.close side)).trans
    (congrArg (fun base => K.restrict base CubeSub.weaken) (restrict_weaken_close K _ side))

private theorem wall_over (side : Bool) {d : Nat} (p : (wallSpace f g side).At d) :
    Z.family.projection.apply p.val.2 = K.restrict (profile f p.val.1) CubeSub.weaken :=
  (congrArg RelativeEnds.named p.property).trans (sides_base f g side p.val.1)

private theorem wall_start (side : Bool) {d : Nat} (p : (wallSpace f g side).At d) :
    (endpoint Z.family.total false).apply p.val.2 =
      (endpoint Z.family.total side).apply ((initial f g).apply p.val.1) :=
  congrArg (fun row => row.point false) p.property

private theorem wall_finish (side : Bool) {d : Nat} (p : (wallSpace f g side).At d) :
    (endpoint Z.family.total true).apply p.val.2 = z f p.val.1 :=
  (congrArg (fun row => row.point true) p.property).trans (restrict_weaken_close Z.family.total _ side)

private theorem initial_end (side : Bool) {d : Nat} (p : (parameters f (Z := Z)).At d) :
    (endpoint Z.family.total side).apply ((initial f g).apply p) =
      g.value.apply ((if side then last f else (first f).thenFamily f).value.apply (alpha f p)) := by
  refine (g.value.natural _ (CubeSub.close side)).trans ?_
  apply congrArg g.value.apply
  cases side
  · exact congrArg (fun row => row.value.apply (alpha f p))
      (SignatureNativeUniverseMappingPaths.trajectory_first f)
  · exact congrArg (fun row => row.value.apply (alpha f p))
      (SignatureNativeUniverseMappingPaths.trajectory_last f)

/-- The same square keeps the first line at the two actual source
    reads, the variable intermediate upper value, and the same final
    value on each remaining boundary. -/
theorem walls_read {d : Nat} (p : (squares f g).At d) :
    (endpoint Z.family.total false).apply ((wall f g false).apply p).val.2 =
      (f.thenFamily g).value.apply ((first f).value.apply (alpha f p.val.1)) ∧
    (endpoint Z.family.total false).apply ((wall f g true).apply p).val.2 =
      g.value.apply ((last f).value.apply (alpha f p.val.1)) ∧
    (endpoint Z.family.total true).apply ((wall f g false).apply p).val.2 =
      (endpoint Z.family.total true).apply ((wall f g true).apply p).val.2 :=
  ⟨(wall_start f g false ((wall f g false).apply p)).trans (initial_end f g false p.val.1),
    (wall_start f g true ((wall f g true).apply p)).trans (initial_end f g true p.val.1),
    (wall_finish f g false ((wall f g false).apply p)).trans
      (wall_finish f g true ((wall f g true).apply p)).symm⟩

/-- At the lower side the source is the first source read followed by
    the composite. At the upper side it is the first target read
    followed by the second original arrow. -/
def start (side : Bool) : Arrow (triples f) Z :=
  if side then (last f).thenFamily g else (first f).thenFamily (f.thenFamily g)

private theorem start_value (side : Bool) {d : Nat} (p : (parameters f (Z := Z)).At d) :
    (endpoint Z.family.total side).apply ((initial f g).apply p) =
      (start f g side).value.apply (alpha f p) := by
  cases side
  · exact initial_end f g false p
  · exact initial_end f g true p

private def toRaw (side : Bool) : Map (wallSpace f g side) (literal (start f g side)) where
  apply p := ⟨(alpha f p.val.1, p.val.2), Subtype.ext (Prod.ext
    ((wall_start f g side p).trans (start_value f g side p.val.1))
    (wall_over f g side p))⟩
  natural _ _ := rfl

private theorem raw_start (side : Bool) {d : Nat} (p : (literal (start f g side)).At d) :
    (endpoint Z.family.total false).apply p.val.2 = (start f g side).value.apply p.val.1 :=
  congrArg (fun value => value.val.1) p.property

private theorem raw_over (side : Bool) {d : Nat} (p : (literal (start f g side)).At d) :
    Z.family.projection.apply p.val.2 = K.restrict p.val.1.1 CubeSub.weaken :=
  congrArg (fun value => value.val.2) p.property

private theorem raw_finish (side : Bool) {d : Nat} (p : (literal (start f g side)).At d) :
    ((endpoint Z.family.total true).apply p.val.2).1 = p.val.1.1 :=
  (Z.family.projection.natural p.val.2 (CubeSub.close true)).symm.trans
    ((congrArg (fun value => K.restrict value (CubeSub.close true)) (raw_over f g side p)).trans
      (restrict_weaken_close K _ true))

private def rawParameters (side : Bool) : Map (literal (start f g side)) (parameters f (Z := Z)) where
  apply p := ⟨(p.val.1, (endpoint Z.family.total true).apply p.val.2), raw_finish f g side p⟩
  natural p sub := Subtype.ext (Prod.ext rfl ((endpoint Z.family.total true).natural p.val.2 sub))

private def ofRaw (side : Bool) : Map (literal (start f g side)) (wallSpace f g side) where
  apply p :=
    let atBase := (rawParameters f g side).apply p
    ⟨(atBase, p.val.2), RelativeEnds.ext _
      ((raw_over f g side p).trans (sides_base f g side atBase).symm)
      (funext fun s => by
        cases s
        · exact (raw_start f g side p).trans (start_value f g side atBase).symm
        · exact (restrict_weaken_close Z.family.total _ side).symm)⟩
  natural p sub := Subtype.ext (Prod.ext ((rawParameters f g side).natural p sub) rfl)

/-- An exact identification of the selected square wall with the
    actual literal mapping path that starts at that wall's source. -/
def wallIso (side : Bool) : Iso (wallSpace f g side) (literal (start f g side)) where
  forward := toRaw f g side
  backward := ofRaw f g side
  backward_forward p := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (wall_finish f g side p))) rfl)
  forward_backward _ := rfl

/-- The chosen actual mapping-path display behind either period of
    the comparison, including the first path parameter. -/
def wallTriples (side : Bool) : Iso (wallSpace f g side) (triples (start f g side)).family.total where
  forward := (wallIso f g side).forward.thenMap (unpack (start f g side))
  backward := (pack (start f g side)).thenMap (wallIso f g side).backward
  backward_forward point :=
    (congrArg (wallIso f g side).backward.apply (pack_unpack (start f g side) _)).trans
      ((wallIso f g side).backward_forward point)
  forward_backward point :=
    (congrArg (unpack (start f g side)).apply ((wallIso f g side).forward_backward _)).trans
      (unpack_pack (start f g side) point)

/-- Both original square-to-wall marks are preserved by the literal
    native mapping-path displays. -/
def wallTriplesUniform (side : Bool) :
    UniformFillers (over := (wall f g side).thenMap (wallTriples f g side).forward) Cofibrations.original :=
  let e := wallTriples f g side
  (wallUniform f g side).compose (UniformFillers.retract (larger := Map.identityMap _)
    { intoDomain := e.forward
      backDomain := e.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare := e.forward_backward
      domainCancel := e.backward_forward
      baseCancel _ := rfl } (UniformFillers.identity _ _))

/-- Forgetting the first trajectory on the composite wall is the
    original source-change map of mapping paths. -/
def composite : Map (squares f g) (triples (f.thenFamily g)).family.total :=
  (wall f g false).thenMap ((wallTriples f g false).forward.thenMap
    (SignatureNativeSourceMappingPaths.map (first f) (rfl : (first f).thenFamily (f.thenFamily g) = start f g false)).value)

def compositeUniform : UniformFillers (over := composite f g) Cofibrations.original :=
  (wallTriplesUniform f g false).compose
    (SignatureNativeSourceMappingPaths.mapUniform (first f)
      (rfl : (first f).thenFamily (f.thenFamily g) = start f g false)
      (SignatureNativeUniverseMappingPaths.firstUniform f))

/-- The other wall is the actual pullback composing the first and
    second mapping-path roofs. The components are the second chosen
    complete path and the first chosen complete path, in this order. -/
def paired : Map (squares f g) ((last f).value.pullback (first g).value) :=
  (wall f g true).thenMap ((wallTriples f g true).forward.thenMap
    (SignatureNativeSourceMappingPaths.sourcePullback (last f)
      (rfl : (last f).thenFamily g = start f g true)).forward)

def pairedUniform : UniformFillers (over := paired f g) Cofibrations.original :=
  let e := SignatureNativeSourceMappingPaths.sourcePullback (last f)
    (rfl : (last f).thenFamily g = start f g true)
  (wallTriplesUniform f g true).compose (UniformFillers.retract (larger := Map.identityMap _)
    { intoDomain := e.forward
      backDomain := e.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare := e.forward_backward
      domainCancel := e.backward_forward
      baseCancel _ := rfl } (UniformFillers.identity _ _))

private theorem triples_first (side : Bool) {d : Nat} (p : (wallSpace f g side).At d) :
    (first (start f g side)).value.apply ((wallTriples f g side).forward.apply p) = alpha f p.val.1 :=
  rfl

private theorem triples_last (side : Bool) {d : Nat} (p : (wallSpace f g side).At d) :
    (last (start f g side)).value.apply ((wallTriples f g side).forward.apply p) = z f p.val.1 := by
  let move := start f g side
  let x := (wallTriples f g side).forward.apply p
  exact (congrArg (fun map => map.value.apply x) (SignatureNativeUniverseMappingPaths.trajectory_last move)).symm.trans
    ((congrArg (fun raw : (literal move).At d => (endpoint Z.family.total true).apply raw.val.2)
      (pack_unpack move ((wallIso f g side).forward.apply p))).trans (wall_finish f g side p))

/-- The fused comparison retains the original starting cube on the
    first path and both presentations have that same exterior read. -/
theorem source_reads {d : Nat} (s : (squares f g).At d) :
    (first (f.thenFamily g)).value.apply ((composite f g).apply s) =
      (first f).value.apply ((paired f g).apply s).val.2 := by
  let point := (wallTriples f g false).forward.apply ((wall f g false).apply s)
  let moved :=
    SignatureNativeSourceMappingPaths.map_first (first f)
      (rfl : (first f).thenFamily (f.thenFamily g) = start f g false)
  exact (congrArg (fun map => map.value.apply point) moved).trans
    ((congrArg (first f).value.apply (triples_first f g false ((wall f g false).apply s))).trans
      (congrArg (first f).value.apply (triples_first f g true ((wall f g true).apply s))).symm)

/-- The fused comparison retains the original final cube on the
    second path, with no comparison path on the exterior endpoint. -/
theorem target_reads {d : Nat} (s : (squares f g).At d) :
    (last (f.thenFamily g)).value.apply ((composite f g).apply s) =
      (last g).value.apply ((paired f g).apply s).val.1 := by
  let lower := (wallTriples f g false).forward.apply ((wall f g false).apply s)
  let upper := (wallTriples f g true).forward.apply ((wall f g true).apply s)
  let closeLower := SignatureNativeSourceMappingPaths.map_last (first f)
    (rfl : (first f).thenFamily (f.thenFamily g) = start f g false)
  let closeUpper := SignatureNativeSourceMappingPaths.map_last (last f)
    (rfl : (last f).thenFamily g = start f g true)
  exact (congrArg (fun map => map.value.apply lower) closeLower).trans
    ((triples_last f g false ((wall f g false).apply s)).trans
      (((triples_last f g true ((wall f g true).apply s)).symm).trans
        (congrArg (fun map => map.value.apply upper) closeUpper).symm))

private theorem selected_path {L R : Model K} {a : Arrow L Z} {b : Arrow R Z}
    (sourceMove : Arrow L R) (read : sourceMove.thenFamily b = a)
    {d : Nat} (x : (triples a).family.total.At d) :
    ((pack b).apply ((SignatureNativeSourceMappingPaths.map sourceMove read).value.apply x)).val.2 =
      ((pack a).apply x).val.2 := by
  unfold SignatureNativeSourceMappingPaths.map
  exact congrArg (fun point : (literal b).At d => point.val.2) (pack_unpack b _)

private theorem lifted_line (side : Bool) {d : Nat} (x : (squares f g).At d) :
    ((pack (start f g side)).apply ((wallTriples f g side).forward.apply ((wall f g side).apply x))).val.2 =
      ((wall f g side).apply x).val.2 :=
  congrArg (fun point : (literal (start f g side)).At d => point.val.2)
    (pack_unpack (start f g side) ((wallIso f g side).forward.apply ((wall f g side).apply x)))

theorem composite_path {d : Nat} (x : (squares f g).At d) :
    ((pack (f.thenFamily g)).apply ((composite f g).apply x)).val.2 = ((wall f g false).apply x).val.2 :=
  (selected_path (first f) (rfl : (first f).thenFamily (f.thenFamily g) = start f g false) _).trans
    (lifted_line f g false x)

theorem paired_path {d : Nat} (x : (squares f g).At d) :
    ((pack g).apply ((paired f g).apply x).val.1).val.2 = ((wall f g true).apply x).val.2 :=
  (selected_path (last f) (rfl : (last f).thenFamily g = start f g true) _).trans
    (lifted_line f g true x)

theorem paired_first {d : Nat} (x : (squares f g).At d) :
    ((paired f g).apply x).val.2 = alpha f x.val.1 :=
  rfl

theorem composite_source {d : Nat} (x : (squares f g).At d) :
    ((pack (f.thenFamily g)).apply ((composite f g).apply x)).val.1 = (first f).value.apply (alpha f x.val.1) :=
  (source_reads f g x).trans (congrArg (first f).value.apply (paired_first f g x))

section Moving

variable {X' Y' Z' : Model K} {f' : Arrow X' Y'} {g' : Arrow Y' Z'}

/-- Both strict squares share the actual original intermediate move. -/
structure Move where
  source : Arrow X X'
  middle : Arrow Y Y'
  target : Arrow Z Z'
  first : source.thenFamily f' = f.thenFamily middle
  next : middle.thenFamily g' = g.thenFamily target

variable (change : Move f g (f' := f') (g' := g'))

open SignatureNativeMappingPathBaseChange (Square mapped packed)

def firstSquare : Square f f' (Map.identityMap K) :=
  ⟨change.source, change.middle, congrArg FamilyMap.value change.first⟩

def secondSquare : Square g g' (Map.identityMap K) :=
  ⟨change.middle, change.target, congrArg FamilyMap.value change.next⟩

def compositeSquare : Square (f.thenFamily g) (f'.thenFamily g') (Map.identityMap K) where
  source := change.source
  target := change.target
  commutes := Map.equal_of_apply_eq fun point => by
    change g'.value.apply (f'.value.apply (change.source.value.apply point)) =
      change.target.value.apply (g.value.apply (f.value.apply point))
    exact (congrArg g'.value.apply (congrArg (fun arrow : Arrow X Y' => arrow.value.apply point) change.first)).trans
      (congrArg (fun arrow : Arrow Y Z' => arrow.value.apply (f.value.apply point)) change.next)

private abbrev movedFirst := mapped (firstSquare f g change)

private theorem keepFirst :
    (movedFirst f g change).value.thenMap (triples f').family.projection = (triples f).family.projection :=
  Map.equal_of_apply_eq (movedFirst f g change).over

private theorem keepTarget :
    change.target.value.thenMap Z'.family.projection = Z.family.projection :=
  Map.equal_of_apply_eq change.target.over

def parametersMap : Map (parameters f (Z := Z)) (parameters f' (Z := Z')) :=
  SignatureNativePairedUniformMoves.map (movedFirst f g change).value change.target.value
    (keepFirst f g change) (keepTarget f g change)

private theorem sides_move :
    (sides f g).thenMap
      (applyPaths (SignatureNativeSquareLiftMoves.ends Z.family.projection Z'.family.projection change.target.value
        (keepTarget f g change))) = (parametersMap f g change).thenMap (sides f' g') := by
  apply Map.equal_of_apply_eq
  intro d x
  refine RelativeEnds.ext _
    (congrArg (fun base => K.restrict (K.restrict base CubeSub.weaken) CubeSub.weaken)
      ((movedFirst f g change).over (alpha f x))).symm ?_
  ext side
  cases side
  · change change.target.value.apply (g.value.apply ((trajectory f).line (alpha f x))) =
      g'.value.apply ((trajectory f').line ((movedFirst f g change).value.apply (alpha f x)))
    have whole := congrArg (fun p => p.val.2) (packed (firstSquare f g change) (alpha f x))
    exact (congrArg (fun map => map.value.apply ((trajectory f).line (alpha f x))) change.next).symm.trans
      (congrArg g'.value.apply whole).symm
  · exact (change.target.value.natural (z f x) CubeSub.weaken).symm

/-- The fusion square changes by postcomposing its entire original
    two-dimensional path and applying the exact parameter move. -/
def map : Map (squares f g) (squares f' g') :=
  SignatureNativeSquareLiftMoves.map (sides f g) (sides f' g') (parametersMap f g change) (sides_move f g change)

/-- Both originally marked moving sides retain their exact lifts in
    the common fusion square, with all three old levels changed. -/
def mapUniform
    (first : UniformFillers (over := change.source.value) Cofibrations.original)
    (middle : UniformFillers (over := change.middle.value) Cofibrations.original)
    (final : UniformFillers (over := change.target.value) Cofibrations.original) :
    UniformFillers (over := map f g change) Cofibrations.original :=
  SignatureNativeSquareLiftMoves.uniform (sides f g) (sides f' g') (parametersMap f g change) (sides_move f g change)
    (SignatureNativePairedUniformMoves.uniform (movedFirst f g change).value change.target.value
      (keepFirst f g change) (keepTarget f g change)
      (SignatureNativeMappingPathMarkAction.uniform (firstSquare f g change) first middle.kan) final)
    final

private theorem wall_map (side : Bool) {d : Nat} (x : (squares f g).At d) :
    ((wall f' g' side).apply ((map f g change).apply x)).val.2 =
      change.target.value.apply ((wall f g side).apply x).val.2 :=
  change.target.value.natural x.val.2 (CubeSub.close side).lift

private theorem beta_source {d : Nat} (x : (squares f g).At d) :
    ((pack g).apply ((paired f g).apply x).val.1).val.1 = (last f).value.apply (alpha f x.val.1) :=
  rfl

private theorem gamma_source {d : Nat} (x : (squares f g).At d) :
    ((pack (f'.thenFamily g')).apply ((composite f' g').apply ((map f g change).apply x))).val.1 =
      change.source.value.apply ((pack (f.thenFamily g)).apply ((composite f g).apply x)).val.1 :=
  (composite_source f' g' ((map f g change).apply x)).trans
    ((congrArg (fun m => m.apply (alpha f x.val.1))
      (SignatureNativeMappingPathBaseChange.first_reads (firstSquare f g change))).trans
      (congrArg change.source.value.apply (composite_source f g x)).symm)

/-- Both original routes agree on the entire selected composite path,
    under any strict moving square of the two composable maps. -/
theorem composite_natural :
    (map f g change).thenMap (composite f' g') =
      (composite f g).thenMap (mapped (compositeSquare f g change)).value := by
  apply Map.equal_of_apply_eq
  intro d x
  let compare := pack (f'.thenFamily g')
  have forward := packed (compositeSquare f g change) ((composite f g).apply x)
  have agree : compare.apply ((composite f' g').apply ((map f g change).apply x)) =
      compare.apply ((mapped (compositeSquare f g change)).value.apply ((composite f g).apply x)) := by
    refine (Subtype.ext (Prod.ext (gamma_source f g change x) ?_)).trans forward.symm
    exact (composite_path f' g' ((map f g change).apply x)).trans
      ((wall_map f g change false x).trans (congrArg change.target.value.apply (composite_path f g x)).symm)
  exact (unpack_pack (f'.thenFamily g') _).symm.trans
    ((congrArg (unpack (f'.thenFamily g')).apply agree).trans (unpack_pack (f'.thenFamily g') _))

private theorem beta_source_move {d : Nat} (x : (squares f g).At d) :
    ((pack g').apply ((paired f' g').apply ((map f g change).apply x)).val.1).val.1 =
      change.middle.value.apply ((pack g).apply ((paired f g).apply x).val.1).val.1 :=
  (beta_source f' g' ((map f g change).apply x)).trans
    ((congrArg (fun m => m.apply (alpha f x.val.1))
      (SignatureNativeMappingPathBaseChange.last_reads (firstSquare f g change))).trans
      (congrArg change.middle.value.apply (beta_source f g x)).symm)

/-- Both original components of the two-path pullback commute with
    the moving comparison, including their chosen entire paths. -/
theorem paired_natural {d : Nat} (x : (squares f g).At d) :
    ((paired f' g').apply ((map f g change).apply x)).val.1 =
      (mapped (secondSquare f g change)).value.apply ((paired f g).apply x).val.1 ∧
    ((paired f' g').apply ((map f g change).apply x)).val.2 =
      (mapped (firstSquare f g change)).value.apply ((paired f g).apply x).val.2 := by
  refine ⟨?_, rfl⟩
  let compare := pack g'
  have forward := packed (secondSquare f g change) ((paired f g).apply x).val.1
  have agree : compare.apply ((paired f' g').apply ((map f g change).apply x)).val.1 =
      compare.apply ((mapped (secondSquare f g change)).value.apply ((paired f g).apply x).val.1) := by
    refine (Subtype.ext (Prod.ext (beta_source_move f g change x) ?_)).trans forward.symm
    exact (paired_path f' g' ((map f g change).apply x)).trans
      ((wall_map f g change true x).trans (congrArg change.target.value.apply (paired_path f g x)).symm)
  exact (unpack_pack g' _).symm.trans ((congrArg (unpack g').apply agree).trans (unpack_pack g' _))

/-- The original stationary motion of two strict composable maps. -/
def Move.identity : Move f g (f' := f) (g' := g) where
  source := FamilyMap.identityFamily _
  middle := FamilyMap.identityFamily _
  target := FamilyMap.identityFamily _
  first := FamilyMap.equal_of_value_eq fun _ => rfl
  next := FamilyMap.equal_of_value_eq fun _ => rfl

variable {X'' Y'' Z'' : Model K} {f'' : Arrow X'' Y''} {g'' : Arrow Y'' Z''}
  (next : Move f' g' (f' := f'') (g' := g''))

/-- Pasting uses the actual three endpoint maps and both actual
    commuting squares. -/
def Move.thenMove : Move f g (f' := f'') (g' := g'') where
  source := change.source.thenFamily next.source
  middle := change.middle.thenFamily next.middle
  target := change.target.thenFamily next.target
  first := FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun a : Arrow X' Y'' => a.value.apply (change.source.value.apply point)) next.first).trans
      (congrArg (fun a : Arrow X Y' => next.middle.value.apply (a.value.apply point)) change.first)
  next := FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun a : Arrow Y' Z'' => a.value.apply (change.middle.value.apply point)) next.next).trans
      (congrArg (fun a : Arrow Y Z' => next.target.value.apply (a.value.apply point)) change.next)

theorem map_identity : map f g (Move.identity f g) = Map.identityMap (squares f g) := by
  apply Map.equal_of_apply_eq
  intro d x
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun m => m.apply (alpha f x.val.1))
        (SignatureNativeMappingPathBaseChange.mapped_identity (firstSquare f g (Move.identity f g)) rfl rfl)
    · rfl
  · rfl

/-- The complete fusion-square action is strictly functorial before
    any choice of lifts on marked arrows. -/
theorem map_comp :
    map f g (Move.thenMove f g change next) = (map f g change).thenMap (map f' g' next) := by
  apply Map.equal_of_apply_eq
  intro d x
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun m => m.apply (alpha f x.val.1))
        (SignatureNativeMappingPathBaseChange.mapped_trans
          (firstSquare f g change) (firstSquare f' g' next)
          (firstSquare f g (Move.thenMove f g change next)) rfl rfl)
    · rfl
  · rfl

end Moving

end
end NatCubical.Glue.Sections.SignatureNativeForwardPathFusion
