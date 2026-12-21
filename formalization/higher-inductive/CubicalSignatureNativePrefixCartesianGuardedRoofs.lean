import CubicalSignatureNativePrefixCartesianEndpoints
import CubicalSignatureNativePrefixGuardedRoofComma

namespace NatCubical.Glue.Sections.SignatureNativePrefixCartesianGuardedRoofs

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixGuardedEndpoints
  (Rule Model Arrow EarlierRoof GuardedRoof forgetRoof Apex liftModel liftArrow pulledValue)
open SignatureNativePrefixCartesianEndpoints (matchingUniform)
open SignatureNativePrefixGuardedRoofComma
  (Before After compare compare_faithful reachMonic_of_left liftRefinement liftRefinement_reads contractFromLift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule)

/-- It is the left relative square which matters for uniqueness of a
    guarded roof value. No matching surjectivity of the pair is asserted. -/
abbrev LeftCartesian := ∀ roof : EarlierRoof source target, (entry.change roof.left).Lift

variable (lifts : LeftCartesian source target)

private abbrev leftUniform (roof : EarlierRoof source target) := matchingUniform entry roof.left (lifts roof)

abbrev leftModel (roof : EarlierRoof source target) := liftModel source roof.left (leftUniform source target lifts roof)
abbrev leftArrow (roof : EarlierRoof source target) := liftArrow source roof.left (leftUniform source target lifts roof)

variable (roof : EarlierRoof source target)

/-- Check the right output of the unique strict left lift against the
    desired right section on the actual old arity. -/
abbrev Compatible :=
  (leftModel source target lifts roof).value.thenMap (entry.change roof.right).value = pulledValue target roof.right

section Refinement

variable {source target lifts roof} {first next : EarlierRoof source target}
  (step : (Before source target).Hom first next)

private theorem transported_index :
    ((leftModel source target lifts first).value.thenMap (entry.change step.value).value).thenMap
      (entry.family next.apex).family.projection =
      (rule.input.change step.value).thenMap (rule.result.map next.apex) := by
  apply Map.equal_of_apply_eq
  intro d point
  let value := ((leftModel source target lifts first).value).apply point
  exact ((entry.change step.value).over value).trans
    ((congrArg (D.change step.value).apply
      (congrArg (fun map => map.apply point) (leftModel source target lifts first).over)).trans
        (congrArg (fun map => map.apply point) (rule.result.natural step.value)))

private theorem transported_left :
    ((leftModel source target lifts first).value.thenMap (entry.change step.value).value).thenMap
      (entry.change next.left).value =
      (rule.input.change step.value).thenMap (pulledValue source next.left) :=
  (congrArg (leftModel source target lifts first).value.thenMap (entry.map_comp step.value next.left).symm).trans
    ((congrArg (fun f => (leftModel source target lifts first).value.thenMap (entry.change f).value) step.left).trans
      ((leftArrow source target lifts first).preserves.trans
        ((congrArg (fun f => (rule.input.change f).thenMap source.value) step.left.symm).trans
          (congrArg (fun map => map.thenMap source.value) (rule.input.change_comp step.value next.left)))))

/-- The unique left choice is functorial at each actual earlier
    refinement, with no compatibility requirement on either right leg. -/
def leftRefinement : Arrow (leftModel source target lifts first) (leftModel source target lifts next) where
  old := step.value
  preserves := Map.equal_of_apply_eq fun point =>
    let after := (rule.input.change step.value).apply point
    (lifts next).ext
      ((congrArg (fun map => map.apply point) (transported_index (lifts := lifts) step)).trans
        (congrArg (fun map => map.apply after) (leftModel source target lifts next).over).symm)
      ((congrArg (fun map => map.apply point) (transported_left (lifts := lifts) step)).trans
        (congrArg (fun map => map.apply after) (leftArrow source target lifts next).preserves).symm)

private theorem compares_right :
    (leftModel source target lifts first).value.thenMap (entry.change first.right).value =
      (rule.input.change step.value).thenMap
        ((leftModel source target lifts next).value.thenMap (entry.change next.right).value) :=
  (congrArg (fun f => (leftModel source target lifts first).value.thenMap (entry.change f).value) step.right.symm).trans
    ((congrArg (leftModel source target lifts first).value.thenMap (entry.map_comp step.value next.right)).trans
      (congrArg (fun map => map.thenMap (entry.change next.right).value) (leftRefinement (lifts := lifts) step).preserves))

private theorem compares_target :
    pulledValue target first.right =
      (rule.input.change step.value).thenMap (pulledValue target next.right) :=
  (congrArg (fun f => (rule.input.change f).thenMap target.value) step.right.symm).trans
    (congrArg (fun map => map.thenMap target.value) (rule.input.change_comp step.value next.right))

include step in
theorem compatible_along (chosen : Compatible source target lifts next) : Compatible source target lifts first :=
  (compares_right (lifts := lifts) step).trans
    ((congrArg (rule.input.change step.value).thenMap chosen).trans (compares_target step).symm)

/-- If the actual refinement covers every input probe, the right
    compatibility test descends as well as pulling back. -/
theorem compatible_descends
    (covers : ∀ {d : Nat} (p : (rule.input.space next.apex).At d),
      ∃ q, (rule.input.change step.value).apply q = p)
    (chosen : Compatible source target lifts first) : Compatible source target lifts next := by
  have equality := (compares_right (lifts := lifts) step).symm.trans
    (chosen.trans (compares_target step))
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨probe, atProbe⟩ := covers point
  have read := congrArg (fun map => map.apply probe) equality
  exact (congrArg (fun input => (entry.change next.right).value.apply
    ((leftModel source target lifts next).value.apply input)) atProbe).symm.trans
      (read.trans (congrArg (pulledValue target next.right).apply atProbe))

end Refinement

abbrev CompatibleRoof := {roof : EarlierRoof source target // Compatible source target lifts roof}

private theorem apex_ext {first next : Apex source target roof} (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

section Exact

variable {source target lifts roof} (guarded : GuardedRoof source target)

private theorem recovered_left :
    (leftModel source target lifts (forgetRoof source target guarded)).value = guarded.apex.value :=
  Map.equal_of_apply_eq fun point =>
    (lifts (forgetRoof source target guarded)).ext
      ((congrArg (fun map => map.apply point) (leftModel source target lifts (forgetRoof source target guarded)).over).trans
        (congrArg (fun map => map.apply point) guarded.apex.over).symm)
      ((congrArg (fun map => map.apply point) (leftArrow source target lifts (forgetRoof source target guarded)).preserves).trans
        (congrArg (fun map => map.apply point) guarded.left.preserves).symm)

def readCompatible : CompatibleRoof source target lifts :=
  ⟨forgetRoof source target guarded,
    (congrArg (fun map => map.thenMap (entry.change guarded.right.old).value) (recovered_left (lifts := lifts) guarded)).trans
      guarded.right.preserves⟩

variable (chosen : CompatibleRoof source target lifts)

def chosenApex : Apex source target chosen.val :=
  ⟨(leftModel source target lifts chosen.val).value, (leftModel source target lifts chosen.val).over,
    (leftModel source target lifts chosen.val).onBoundary, (leftArrow source target lifts chosen.val).preserves, chosen.property⟩

def strictRoof : GuardedRoof source target := (chosenApex chosen).strictRoof

theorem strictRoof_earlier : forgetRoof source target (strictRoof chosen) = chosen.val := rfl

theorem strictRoof_read : strictRoof (readCompatible (lifts := lifts) guarded) = guarded :=
  (congrArg Apex.strictRoof
    (apex_ext source target (forgetRoof source target guarded) (recovered_left (lifts := lifts) guarded))).trans
      (Apex.strictRoof_fromStrict guarded)

theorem read_strictRoof : readCompatible (lifts := lifts) (strictRoof chosen) = chosen :=
  Subtype.ext (strictRoof_earlier chosen)

end Exact

/-- Only the earlier roofs passing the actual right section test
    participate in this full subcategory. -/
def compatibleCategory : SortCategory where
  Obj := CompatibleRoof source target lifts
  Hom first next := (Before source target).Hom first.val next.val
  id current := (Before source target).id current.val
  thenDo first next := (Before source target).thenDo first next
  id_then := (Before source target).id_then
  then_id := (Before source target).then_id
  assoc := (Before source target).assoc

def readFunctor : Functor (After source target) (compatibleCategory source target lifts) where
  obj guarded := readCompatible guarded
  map move := (compare source target).map move
  map_id := (compare source target).map_id
  map_comp := (compare source target).map_comp

section Lift

variable {source target lifts} {first next : CompatibleRoof source target lifts}
  (move : (compatibleCategory source target lifts).Hom first next)

def strictMap : (After source target).Hom (strictRoof first) (strictRoof next) :=
  liftRefinement (strictRoof first) (strictRoof next) move (reachMonic_of_left source target next.val (lifts next.val))

theorem strictMap_reads : (compare source target).map (strictMap move) = move :=
  liftRefinement_reads (strictRoof first) (strictRoof next) move (reachMonic_of_left source target next.val (lifts next.val))

end Lift

/-- The exact strict interpretation of the full compatible roof
    category, with the original values and both strict triangles. -/
def strictFunctor : Functor (compatibleCategory source target lifts) (After source target) where
  obj := strictRoof
  map move := strictMap move
  map_id current := compare_faithful source target <|
    (strictMap_reads ((compatibleCategory source target lifts).id current)).trans
      ((compare source target).map_id (strictRoof current)).symm
  map_comp first next := compare_faithful source target <|
    (strictMap_reads ((compatibleCategory source target lifts).thenDo first next)).trans
      ((congrArg (fun f => (Before source target).thenDo f next) (strictMap_reads first).symm).trans
        ((congrArg ((Before source target).thenDo ((compare source target).map (strictMap first)))
          (strictMap_reads next).symm).trans
          ((compare source target).map_comp (strictMap first) (strictMap next)).symm))

section Nerves

private def originalIdentity (chosen : CompatibleRoof source target lifts) :
    (compatibleCategory source target lifts).Hom
      (((strictFunctor source target lifts).comp (readFunctor source target lifts)).obj chosen) chosen :=
  (Before source target).id chosen.val

/-- The actual functors identify the whole nerves, with homotopies in
    every simplex degree over the compatible old roofs. -/
def earlierNerve : Nerve.SimplicialHomotopy
    ((strictFunctor source target lifts).comp (readFunctor source target lifts))
    (Nerve.identity (compatibleCategory source target lifts)) :=
  Nerve.transformationHomotopy {
    component := originalIdentity source target lifts
    natural move :=
      ((Before source target).then_id _).trans
        ((strictMap_reads move).trans ((Before source target).id_then move).symm) }

private def strictIdentity (guarded : GuardedRoof source target) :
    (After source target).Hom (((readFunctor source target lifts).comp (strictFunctor source target lifts)).obj guarded) guarded where
  value := ⟨old.models.id guarded.apex.old,
    (congrArg (leftModel source target lifts (forgetRoof source target guarded)).value.thenMap
      (entry.map_id guarded.apex.old)).trans
        ((recovered_left (lifts := lifts) guarded).trans
          (congrArg (fun map => map.thenMap guarded.apex.value) (rule.input.change_id guarded.apex.old)).symm)⟩
  left := Arrow.ext (old.models.id_then guarded.left.old)
  right := Arrow.ext (old.models.id_then guarded.right.old)

private theorem strictIdentity_reads (guarded : GuardedRoof source target) :
    (compare source target).map (strictIdentity source target lifts guarded) =
      (Before source target).id (forgetRoof source target guarded) :=
  Cocycle.Refinement.ext old.Marked rfl

def strictNerve : Nerve.SimplicialHomotopy
    ((readFunctor source target lifts).comp (strictFunctor source target lifts))
    (Nerve.identity (After source target)) :=
  Nerve.transformationHomotopy {
    component := strictIdentity source target lifts
    natural {first next} move := by
      let F := compare source target
      let image := strictMap ((readFunctor source target lifts).map move)
      let nextIdentity := strictIdentity source target lifts next
      let firstIdentity := strictIdentity source target lifts first
      apply compare_faithful source target
      exact (F.map_comp image nextIdentity).trans
        ((congrArg ((Before source target).thenDo (F.map image)) (strictIdentity_reads source target lifts next)).trans
          (((Before source target).then_id (F.map image)).trans
            ((strictMap_reads ((readFunctor source target lifts).map move)).trans
              (((Before source target).id_then (F.map move)).symm.trans
                ((congrArg (fun oldArrow => (Before source target).thenDo oldArrow (F.map move))
                  (strictIdentity_reads source target lifts first).symm).trans (F.map_comp firstIdentity move).symm))))) }


end Nerves

/-- The actual compatible earlier roof supplies a terminal comparison
    factor without a joint uniform matching premise. -/
def contractCompatible (chosen : CompatibleRoof source target lifts) :=
  contractFromLift source target chosen.val (reachMonic_of_left source target chosen.val (lifts chosen.val))
    (strictRoof chosen) (strictRoof_earlier chosen)

end
end NatCubical.Glue.Sections.SignatureNativePrefixCartesianGuardedRoofs
