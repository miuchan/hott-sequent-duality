import CubicalSignatureNativePointwiseMovingPathFactorization
import CubicalSignatureNativeUniversePathNames

namespace NatCubical.Glue.Sections.SignatureNativePrefixPointwiseMovingPath

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow)
open SignatureNativePrefixUniversePaths (apex left right graph apex_ext trajectory trajectory_projects trajectory_lower trajectory_upper trajectory_graph graph_left)
open SignatureNativeUniversePathNames (Name name name_base name_source name_whole)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths endpoint constant)
open CubicalMaps (Iso)

universe u x y

noncomputable section

variable {K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : RoofLocalization.Functor C (SignatureNativeDependentSorts.category K)} {P : Paths carrier}
  {arity : Shape P} {X Y : Model arity} (f : Arrow X Y)

private abbrev base := arity.change (P f.old).left
private abbrev motion := arity.motion f.old
private abbrev lower := arity.motion_lower f.old

abbrev compatible := SignatureNativePointwiseMovingPathFactorization.Total f.value (base f) (motion f) (lower f)
private abbrev pairedProject := SignatureNativePointwiseMovingPathFactorization.project f.value (base f) (motion f) (lower f)
private abbrev pairedSource := SignatureNativePointwiseMovingPathFactorization.first f.value (base f) (motion f) (lower f)
private abbrev pairedTrace := SignatureNativePointwiseMovingPathFactorization.trajectory f.value (base f) (motion f) (lower f)
private abbrev pairedEnd := SignatureNativePointwiseMovingPathFactorization.last f.value (base f) (motion f) (lower f)

private def pack : Map (apex f).total (compatible f) where
  apply point := ⟨(⟨((apex f).projection.apply point, (left f).value.value.apply point), (left f).value.over point⟩,
    ⟨((apex f).projection.apply point, (trajectory f).apply point),
      congrArg (fun map => map.apply point) (trajectory_projects f)⟩),
    Subtype.ext (Prod.ext rfl (congrArg (fun map => map.apply point) (trajectory_lower f)))⟩
  natural point sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext ((apex f).projection.natural point sub) ((left f).value.value.natural point sub)))
    (Subtype.ext (Prod.ext ((apex f).projection.natural point sub) ((trajectory f).natural point sub))))

private def request : Name f (compatible f) where
  base := pairedProject f
  source := (pairedSource f).value
  whole := (pairedTrace f).value
  source_over := Map.equal_of_apply_eq fun point => point.val.1.property
  whole_over := Map.equal_of_apply_eq fun point => point.val.2.property.trans
    (congrArg (motion f).apply (congrArg (fun value => value.val.1) point.property))
  starts := Map.equal_of_apply_eq fun point => congrArg (fun value => value.val.2) point.property

/-- The original small universe path display is exactly the compatible
    source value and whole moving target path, over its original arity. -/
def chart : Iso (apex f).total (compatible f) where
  forward := pack f
  backward := name f (request f)
  backward_forward point := apex_ext f
    (congrArg (fun move => move.apply ((pack f).apply point)) (name_base f (request f)))
    (congrArg (fun move => move.apply ((pack f).apply point)) (name_source f (request f)))
    (congrArg (fun move => move.apply ((pack f).apply point)) (name_whole f (request f)))
  forward_backward point := SignatureNativePointwiseMovingPathFactorization.relative_joint f.value (base f) (motion f) (lower f)
    (congrArg (fun move => move.apply point) (name_base f (request f)))
    (congrArg (fun move => move.apply point) (name_source f (request f)))
    (congrArg (fun move => move.apply point) (name_whole f (request f)))

private def toPair : FamilyMap (apex f).projection (pairedProject f) (Map.identityMap _) := ⟨(chart f).forward, fun _ => rfl⟩

private def liftPair : (toPair f).Lift where
  lift _ point _ := (chart f).backward.apply point
  lift_parameter _ point reads :=
    (congrArg (fun move => move.apply point) (name_base f (request f))).trans reads
  lift_value _ point _ := (chart f).forward_backward point
  ext _ same := ((chart f).backward_forward _).symm.trans
    ((congrArg (chart f).backward.apply same).trans ((chart f).backward_forward _))

variable (keeps : f.value.Preserves X.family.kan Y.family.kan)

private abbrev pairedKan := SignatureNativePointwiseMovingPathFactorization.chosen f.value (base f) (motion f) (lower f)
  X.family.kan Y.family.kan keeps

/-- The moving apex uses the original small display, with the chosen
    operation that reads both full components. -/
def chosen : Kan Cofibrations.original (apex f).projection := (liftPair f).liftKan (pairedKan f keeps)

/-- The same native path carrier with only its chosen Kan operation replaced. -/
def model : Model arity := ⟨(apex f).old, ⟨(apex f).family.family, chosen f keeps⟩⟩

private theorem toPairKeeps : (toPair f).Preserves (chosen f keeps) (pairedKan f keeps) :=
  (liftPair f).liftKan_preserves (pairedKan f keeps)

/-- The original left projection of the moving path factor preserves
    the original source Kan operation. -/
theorem left_preserves : (left f).value.Preserves (chosen f keeps) X.family.kan :=
  let same : (toPair f).thenFamily (pairedSource f) = (left f).value := FamilyMap.equal_of_value_eq fun _ => rfl
  no_implicit_lambda% (same ▸ (FamilyMap.Preserves.thenFamily (toPairKeeps f keeps)
    (SignatureNativePointwiseMovingPathFactorization.first_preserves f.value (base f) (motion f) (lower f)
      X.family.kan Y.family.kan keeps)))

/-- The whole target trace over the real exterior arity motion. -/
def trace : FamilyMap (apex f).projection (applyPaths Y.projection) (motion f) :=
  ⟨trajectory f, fun point => congrArg (fun map => map.apply point) (trajectory_projects f)⟩

/-- The moving path choice preserves the whole target trace, including
    every time probe beyond the two endpoint evaluations. -/
theorem trace_preserves : (trace f).Preserves (chosen f keeps)
    (SignatureNativePointwiseWholePathKan.chosen Y.projection Y.family.kan) :=
  let same : (toPair f).thenFamily (pairedTrace f) = trace f := FamilyMap.equal_of_value_eq fun _ => rfl
  no_implicit_lambda% (same ▸ (FamilyMap.Preserves.thenFamily (toPairKeeps f keeps)
    (SignatureNativePointwiseMovingPathFactorization.trajectory_preserves f.value (base f) (motion f) (lower f)
      X.family.kan Y.family.kan keeps)))

/-- The original right projection is preserving for the pointwise choice. -/
theorem right_preserves : (right f).value.Preserves (chosen f keeps) Y.family.kan := by
  intro d box allowed
  let upper := SignatureNativePointwiseWholePathKan.evaluate Y.projection true
  have composite : ((trace f).thenFamily upper).Preserves (chosen f keeps) Y.family.kan :=
    FamilyMap.Preserves.thenFamily (trace_preserves f keeps)
      (SignatureNativePointwiseWholePathKan.evaluate_preserves Y.projection Y.family.kan true)
  have boxes : ((trace f).thenFamily upper).mapBox box = (right f).value.mapBox box :=
    Box.ext_components (congrArg (fun move => move.apply box.parameter) (arity.motion_upper f.old)) rfl
      (congrArg (fun move => move.apply box.cap) (trajectory_upper f))
      (fun sub active _ => congrArg (fun move => move.apply (box.side.value sub active)) (trajectory_upper f))
  exact (congrArg (fun move => move.apply ((chosen f keeps).compose box allowed)) (trajectory_upper f)).symm.trans
    ((composite box allowed).trans (Y.family.kan.compose_equal boxes _ _))

private theorem change_preserves {E F A B : Presheaf.{u}} {p : Map E A} {q : Map F B} {a b : Map A B}
    {first : FamilyMap p q a} {next : FamilyMap p q b} (base : a = b) (value : first.value = next.value)
    {pKan : Kan Cofibrations.original p} {qKan : Kan Cofibrations.original q}
    (keeps : first.Preserves pKan qKan) : next.Preserves pKan qKan := by
  cases base
  have equal : first = next := FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) value
  cases equal
  intro d box allowed
  exact keeps box allowed

private abbrev throughPair := (graph f).value.thenFamily (toPair f)

private theorem graph_first : ((throughPair f).thenFamily (pairedSource f)).Preserves X.family.kan X.family.kan := by
  have baseReads : Map.identityMap (arity.space X.old) = (arity.change (P f.old).graph).thenMap (base f) :=
    ((arity.change_id X.old).symm.trans
      ((congrArg (fun arrow : C.Hom X.old X.old => arity.change arrow) (P f.old).graph_left).symm.trans
        (arity.change_comp (P f.old).graph (P f.old).left)))
  have valueReads : Map.identityMap X.total = ((throughPair f).thenFamily (pairedSource f)).value :=
    (congrArg (fun arrow : Arrow X X => arrow.value.value) (graph_left f)).symm
  intro d box allowed
  exact change_preserves baseReads valueReads (FamilyMap.identity_preserves X.family.kan) box allowed

include keeps in
private theorem graph_trace : ((throughPair f).thenFamily (pairedTrace f)).Preserves X.family.kan
    (SignatureNativePointwiseWholePathKan.chosen Y.projection Y.family.kan) := by
  have baseReads : (arity.change f.old).thenMap (constant (arity.space Y.old)) =
      (arity.change (P f.old).graph).thenMap (motion f) := (arity.motion_graph f.old).symm
  have valueReads : f.value.value.thenMap (constant Y.total) = ((throughPair f).thenFamily (pairedTrace f)).value :=
    (trajectory_graph f).symm
  intro d box allowed
  exact change_preserves baseReads valueReads (FamilyMap.Preserves.thenFamily keeps
    (SignatureNativePointwiseWholePathKan.constant_preserves Y.projection Y.family.kan)) box allowed

/-- The original constant graph preserves the newly chosen operation.
    The source and full target path are read before identifying the atlas. -/
theorem graph_preserves : (graph f).value.Preserves X.family.kan (chosen f keeps) := by
  intro d box allowed
  apply (liftPair f).ext
  · exact ((graph f).value.over _).trans ((congrArg (arity.change (P f.old).graph).apply
      (X.family.kan.atUpper box allowed)).trans (((graph f).value.mapBox_upper box).trans
        ((chosen f keeps).atUpper _ allowed).symm))
  · have preservePair := SignatureNativePointwiseMovingPathFactorization.jointly_preserves f.value (base f) (motion f)
      (lower f) X.family.kan Y.family.kan keeps (throughPair f) X.family.kan (graph_first f) (graph_trace f keeps) box allowed
    exact preservePair.trans ((pairedKan f keeps).compose_equal (FamilyMap.mapBox_then (graph f).value (toPair f) box).symm _ _)
      |>.trans (toPairKeeps f keeps ((graph f).value.mapBox box) allowed).symm

end
end NatCubical.Glue.Sections.SignatureNativePrefixPointwiseMovingPath
