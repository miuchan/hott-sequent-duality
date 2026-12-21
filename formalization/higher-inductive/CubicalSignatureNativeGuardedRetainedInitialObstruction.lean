import CubicalSignatureNativeGuardedEndpointRoofLifting

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRetainedInitialObstruction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow category)
open SignatureNativeGuardedEndpointRoofLifting (FieldRoof)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open SignatureCocycleNerveInitiality (InitialAt ofStrict)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths}
  {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}

section Return

variable {source apex : Model rule} (left : Arrow apex source)
  (back : P.models.Hom source.old apex.old)
  (split : P.models.thenDo back left.old = P.models.id source.old)
  (cartesian : (entry.change left.old).Lift)

include split in
private theorem input_round : (rule.input.change back).thenMap (rule.input.change left.old) =
    Map.identityMap (rule.input.space source.old) :=
  (rule.input.change_comp back left.old).symm.trans
    ((congrArg (fun arrow => rule.input.change arrow) split).trans (rule.input.change_id source.old))

include split in
private theorem result_round : (entry.change back).value.thenMap (entry.change left.old).value =
    Map.identityMap (entry.family source.old).family.total :=
  (entry.map_comp back left.old).symm.trans
    ((congrArg (fun map => (entry.change map).value) split).trans (entry.map_id source.old))

include split in
/-- If a Cartesian left leg has an earlier section, that exact section
    preserves the guarded fields. No singleton assumption is needed. -/
def liftSection : Arrow source apex where
  old := back
  preserves := by
    apply Map.equal_of_apply_eq
    intro d point
    apply cartesian.ext
    · exact ((entry.change back).over (source.value.apply point)).trans
        ((congrArg (D.change back).apply (congrArg (fun map => map.apply point) source.over)).trans
          ((congrArg (fun map => map.apply point) (rule.result.natural back)).trans
            (congrArg (fun map => map.apply ((rule.input.change back).apply point)) apex.over).symm))
    · exact (congrArg (fun map => map.apply (source.value.apply point)) (result_round left back split)).trans
        ((congrArg source.value.apply (congrArg (fun map => map.apply point) (input_round left back split))).symm.trans
          (left.preserves_at ((rule.input.change back).apply point)).symm)

end Return

variable (source target : Model rule) (earlier : Initial (D := P.models) source.old)
  (roof : FieldRoof rule source target) (cartesian : (entry.change roof.left.old).Lift)

/-- Every outgoing roof at the retained strictly initial model admits a
    genuine strict representative if the left result comparison is
    Cartesian. The earlier component is the original initial arrow. -/
def strictFromRoof : Arrow source target :=
  (liftSection roof.left (earlier.arrow roof.apex.old)
    (earlier.unique _ _ |>.trans (earlier.unique _ (P.models.id source.old)).symm) cartesian).thenMap roof.right

theorem strictFromRoof_old : (strictFromRoof source target earlier roof cartesian).old = earlier.arrow target.old :=
  earlier.unique _ _

section Obstruction

private theorem identity_preserves_model {source target : Model rule} (same : source.old = target.old)
    (f : Arrow source target) (old : HEq f.old (P.models.id source.old)) : source = target := by
  cases source with
  | mk first sourceValue sourceOver sourceBoundary =>
    cases target with
    | mk next targetValue targetOver targetBoundary =>
      change first = next at same
      cases same
      have exactly : f.old = P.models.id first := eq_of_heq old
      have values := f.preserves
      rw [exactly, entry.map_id, rule.input.change_id] at values
      change sourceValue = targetValue at values
      cases values
      rfl

include earlier roof cartesian in
/-- Two distinct fields on the same retained strictly initial model
    cannot be related by a roof with a Cartesian left result comparison. -/
theorem roof_endpoints_equal (same : source.old = target.old) : source = target := by
  apply identity_preserves_model same (strictFromRoof source target earlier roof cartesian)
  have equal := strictFromRoof_old source target earlier roof cartesian
  cases source with
  | mk first sourceValue sourceOver sourceBoundary =>
    cases target with
    | mk next targetValue targetOver targetBoundary =>
      change first = next at same
      subst next
      exact heq_of_eq (equal.trans (earlier.unique _ (P.models.id first)).symm)

include earlier in
/-- A fixed retained model with two distinct field choices has no
    outgoing contraction to the other choice when the marked left
    result comparisons are Cartesian. This prevents weakening the
    literal source condition to automatic compatibility of all roofs. -/
theorem no_retained_initial (same : source.old = target.old) (distinct : source ≠ target)
    (leftCartesian : ∀ (roof : FieldRoof rule source target), (entry.change roof.left.old).Lift) :
    ¬ Nonempty (InitialAt (C := category rule) (fun {_ _} move => P.Marked move.old) source) := by
  rintro ⟨contracted⟩
  let roof := (contracted target).center
  exact distinct (roof_endpoints_equal source target earlier roof (leftCartesian roof) same)

end Obstruction

variable {source} in
include earlier in
/-- With Cartesian marked left comparisons, higher initiality over a
    strict earlier initial model is possible exactly when the fields
    extend strictly. Every contraction supplies an actual strict lift. -/
theorem retained_initial_iff_strict
    (cartesianMarked : ∀ {X : P.models.Obj} (f : P.models.Hom X source.old), P.Marked f → (entry.change f).Lift) :
    Nonempty (InitialAt (C := category rule) (fun {_ _} move => P.Marked move.old) source) ↔
      Nonempty (Initial (D := category rule) source) := by
  constructor
  · rintro ⟨contracted⟩
    refine ⟨{ arrow := fun target => ?_, unique := fun target other => ?_ }⟩
    · let roof := (contracted target).center
      exact strictFromRoof source target earlier roof (cartesianMarked roof.left.old roof.cover)
    · apply Arrow.ext
      exact (earlier.unique _ _).trans (earlier.unique _ _).symm
  · rintro ⟨strict⟩
    exact ⟨ofStrict (C := category rule) (fun {_ _} move => P.Marked move.old) strict (P.identityMarked source.old)⟩

end
end NatCubical.Glue.Sections.SignatureNativeGuardedRetainedInitialObstruction
