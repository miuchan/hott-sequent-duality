import CubicalSignatureNativeRelativeKanCompletionWeak
import CubicalSignatureNativePrefixGuardedCellFree
import CubicalSignatureNativePrefixAttachmentTestMaps

namespace NatCubical.Glue.Sections.SignatureNativeSaturatedGuardedCells

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free chosenKan seedUnit seedUnit_mono seedUnit_weak lift lift_seed)
open SignatureNativePrefixRecursiveCellTower.Directed (WeakLaws)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model)
open SignatureNativePrefixGuardedCellAttachment (attached base includeGuard guardValue oldLeg newLeg seedOver index fits request_seed request_cell)
open SignatureNativePrefixGuardedCellFree (targetFibre pulledRequest pulledRequest_reads)
open SignatureNativeRelativeKanBoxAlgebras (algebra fromKan)
open SignatureNativePrefixRecursiveCellTower (Move)
open SignatureNativePrefixCellFreeComparison (contract)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion pair_lifts)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u x y

noncomputable section

section Display

variable {S T : Context.{u}} (over : Map S T)

private theorem fibre_heq {d : Nat} {first next : T.At d}
    {left : {v : S.At d // over.apply v = first}} {right : {v : S.At d // over.apply v = next}}
    (base : first = next) (values : left.val = right.val) : HEq left right := by
  cases base
  exact heq_of_eq (Subtype.ext values)

private def displayed : Displayed.{u+1,u+1} T where
  fibre parameter := {value // over.apply value = parameter}
  restrict value sub := ⟨S.restrict value.val sub,
    (over.natural value.val sub).symm.trans (congrArg (fun parameter => T.restrict parameter sub) value.property)⟩
  identity value := fibre_heq over (T.identity _) (S.identity value.val)
  compose value first next := fibre_heq over (T.compose _ first next) (S.compose value.val first next)
  congruent := fun {_ _ _} value {_ _} same => fibre_heq over (T.congruent _ same) (S.congruent value.val same)

private def encode : Map S (displayed over).total :=
  ⟨fun value => ⟨over.apply value, ⟨value, rfl⟩⟩,
    fun value sub => Sigma.ext (over.natural value sub) (fibre_heq over (over.natural value sub) rfl)⟩

private def decode : Map (displayed over).total S := ⟨fun value => value.2.val, fun _ _ => rfl⟩

private theorem decode_encode {d : Nat} (value : (displayed over).total.At d) :
    (encode over).apply ((decode over).apply value) = value :=
  Sigma.ext value.2.property (fibre_heq over value.2.property rfl)

private def fibrant (kan : Kan Cofibrations.original over) : Fibrant.{u+1,u+1} T :=
  ⟨displayed over, kan.transfer (decode over) (encode over) (fun value => value.2.property)
    (fun _ => rfl) (decode_encode over)⟩

end Display

section Cells

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion) (X : C.Obj)

abbrev raw : Object (D.space X) := ⟨attached rule X, base rule X⟩

/-- The actual arbitrary guarded cell has a fibrant completion in
    the ambient presheaf slice over its original result base. -/
def family : Fibrant.{u+1,u+1} (D.space X) :=
  fibrant (free (raw rule X)).carrier.project (chosenKan (raw rule X))

abbrev unit := seedUnit (raw rule X)

def displayUnit : FamilyMap (base rule X) (family rule X).family.projection (Map.identityMap _) :=
  ⟨(unit rule X).val.thenMap (encode (free (raw rule X)).carrier.project),
    fun value => congrArg (fun name => name.apply value) (unit rule X).property⟩

abbrev seedName := (oldLeg rule X).thenMap (unit rule X).val
abbrev cellName := (newLeg rule X).thenMap (unit rule X).val

theorem cell_guard : (includeGuard rule X).thenMap (cellName rule X) =
    (guardValue rule X).thenMap (seedName rule X) :=
  congrArg (fun map => map.thenMap (unit rule X).val)
    (SignatureNativePrefixCellAttachment.glue (includeGuard rule X) (guardValue rule X)).symm

theorem cell_meets_seed {d : Nat} (proof : (entry.family X).family.total.At d) (input : (rule.input.space X).At d) :
    (seedName rule X).apply proof = (cellName rule X).apply input ↔
      ∃ onGuard : (rule.guard.space X).At d,
        (includeGuard rule X).apply onGuard = input ∧ (guardValue rule X).apply onGuard = proof := by
  refine ⟨fun agrees => (SignatureNativePrefixGuardedCellAttachment.old_meets_new rule X proof input).mp
    (seedUnit_mono (raw rule X) d agrees), ?_⟩
  intro found
  exact congrArg (unit rule X).val.apply
    ((SignatureNativePrefixGuardedCellAttachment.old_meets_new rule X proof input).mpr found)

variable (target : Model rule) (f : C.Hom X target.old)

private def namedRequest : Move (raw rule X) ⟨(targetFibre rule X target f).family.total,
    (targetFibre rule X target f).family.projection⟩ :=
  ⟨(pulledRequest rule X target f).value, Map.equal_of_apply_eq (pulledRequest rule X target f).over⟩

private abbrev extensionInSlice := lift (raw rule X)
  (target := algebra (fromKan (targetFibre rule X target f).kan)) (namedRequest rule X target f)

private abbrev readTarget := ((entry.family target.old).family.reindexFamilyMap (D.change f)).value

/-- Evaluate the completed output into the actual native target, over
    the prescribed earlier map, using that target's chosen fillers. -/
def extension : FamilyMap (free (raw rule X)).carrier.project (entry.family target.old).family.projection (D.change f) :=
  ⟨(extensionInSlice rule X target f).val.thenMap (readTarget rule X target f),
    fun value => (((entry.family target.old).family.reindexFamilyMap (D.change f)).over
      ((extensionInSlice rule X target f).val.apply value)).trans
      (congrArg (D.change f).apply (congrArg (fun map => map.apply value) (extensionInSlice rule X target f).property))⟩

private theorem maps_request : (unit rule X).val.thenMap (extension rule X target f).value =
    (SignatureNativePrefixGuardedCellAttachment.request rule X target f).value :=
  (congrArg (fun map => map.thenMap (readTarget rule X target f)) (lift_seed (raw rule X)
      (target := algebra (fromKan (targetFibre rule X target f).kan)) (namedRequest rule X target f))).trans
    (pulledRequest_reads rule X target f)

theorem extension_seed : (seedName rule X).thenMap (extension rule X target f).value = (entry.change f).value :=
  (congrArg (oldLeg rule X).thenMap (maps_request rule X target f)).trans (request_seed rule X target f)

theorem extension_cell : (cellName rule X).thenMap (extension rule X target f).value =
    (rule.input.change f).thenMap target.value :=
  (congrArg (newLeg rule X).thenMap (maps_request rule X target f)).trans (request_cell rule X target f)

variable {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
  (weak : test.weak (unit rule X).val)
  (fibrantTarget : test.relative (targetFibre rule X target f).family.projection)

private def relativeUnit : FamilyMap (base rule X) (free (raw rule X)).carrier.project (Map.identityMap _) :=
  ⟨(unit rule X).val, fun point => congrArg (fun map => map.apply point) (unit rule X).property⟩

/-- The constructed unit induces a contraction of the full relative
    extension fibres under the ambient lifting and Cartesian axioms. -/
def coherentComparison :=
  contract (includeGuard rule X) (guardValue rule X) (seedOver (entry := entry) X) (index rule X) (fits rule X)
    (free (raw rule X)).carrier.project (targetFibre rule X target f).family.projection
    (relativeUnit rule X) (seedUnit_mono (raw rule X))
    (pair_lifts (free (raw rule X)).carrier.project (targetFibre rule X target f).family.projection
      (unit rule X).val lifting cartesian (seedUnit_mono (raw rule X)) weak fibrantTarget)

/-- The ambient test laws imply the required weakness of the actual
    completed unit. There is no separate weak replacement premise. -/
def comparisonOfLaws (clock : Laws test) (laws : WeakLaws (fun {_ _} map => test.weak map)) :=
  coherentComparison rule X target f lifting cartesian (seedUnit_weak clock laws (raw rule X)) fibrantTarget

end Cells
end
end NatCubical.Glue.Sections.SignatureNativeSaturatedGuardedCells
