import CubicalSignatureNativeTableProfileHomotopies
import CubicalSignatureNativePrefixRawArityMonos

namespace NatCubical.Glue.Sections.SignatureNativePrefixRawTableHomotopies

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixRawArityMonos (table tableParameter expectedTable)
open SignatureNativePrefixRelativeMapSpaces (Product fst snd)
open SignatureNativeArityMotionTables (mapTables maps_equal mapTables_id mapTables_comp)
open SignatureNativeTableProfileHomotopies (profileHomotopy profileHomotopy_end projectHomotopy)
open SignatureNativePrefixSliceTestHomotopies
  (overMap Inverse Laws pullMap pullHomotopy pullHomotopy_end guardMap guardHomotopy guardHomotopy_end inverse_weak)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixArityMonomorphisms (mapTables_mono)

universe u

noncomputable section

variable {A Q K : Context.{u}} (q : Map Q K) (body : Endofunctor A) (slots : Parameter body Q)

/-- The displayed table remembers the written result index and the actual
    external slot simultaneously. -/
def coordinate (X : Object A) : Map (body.obj X).total (Product A Q) where
  apply point := ((body.obj X).project.apply point, (slots.map X).apply point)
  natural point sub := Prod.ext ((body.obj X).project.natural point sub) ((slots.map X).natural point sub)

private abbrev observed (X : Object A) := mapTables q (coordinate body slots X)
  (show (coordinate body slots X).thenMap (snd A Q) = slots.map X from rfl)

private abbrev expected := expectedTable (A := A) q

private abbrev profile (X : Object A) := (observed q body slots X).pullbackProjection (expected q)

private abbrev input := table q body slots

variable {X Y Z : Object A}

/-- The actual raw body map preserves the enlarged profile. -/
def bodyMove (f : Move X Y) : overMap (coordinate body slots X) (coordinate body slots Y) :=
  ⟨(body.map f).val, Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point) (body.map f).property)
    (congrArg (fun map => map.apply point) (slots.natural f))⟩

private theorem slot_fits (move : overMap (coordinate body slots X) (coordinate body slots Y)) :
    move.val.thenMap (slots.map Y) = slots.map X :=
  Map.equal_of_apply_eq fun point => congrArg Prod.snd (congrArg (fun map => map.apply point) move.property)

private theorem observation_fits (move : overMap (coordinate body slots X) (coordinate body slots Y)) :
    (mapTables q move.val (slot_fits body slots move)).thenMap (observed q body slots Y) = observed q body slots X :=
  (mapTables_comp q move.val (slot_fits body slots move) (coordinate body slots Y) rfl
    (show (move.val.thenMap (coordinate body slots Y)).thenMap (snd A Q) = slots.map X from slot_fits body slots move)).symm.trans
    (maps_equal q move.property)

/-- Map only the old table values in the literal prescribed-profile
    pullback. The chosen result index and external parameter do not move. -/
def along (move : overMap (coordinate body slots X) (coordinate body slots Y)) :
    overMap (profile q body slots X) (profile q body slots Y) :=
  ⟨pullMap (expected q) ⟨mapTables q move.val (slot_fits body slots move), observation_fits q body slots move⟩, rfl⟩

theorem along_raw (f : Move X Y) : (along q body slots (bodyMove body slots f)).val = ((input q body slots).map f).val := rfl

private theorem along_ext {first next : overMap (coordinate body slots X) (coordinate body slots Y)}
    (same : first.val = next.val) : (along q body slots first).val = (along q body slots next).val :=
  congrArg (fun map => (along q body slots map).val) (Subtype.ext same)

private def identityAt (X : Object A) : overMap (coordinate body slots X) (coordinate body slots X) :=
  ⟨Map.identityMap _, rfl⟩

private theorem along_id : (along q body slots (identityAt body slots X)).val =
    Map.identityMap ((input q body slots).obj X).total :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    (congrArg (fun map => map.apply point.val.2) (mapTables_id q)))

private def composed (first : overMap (coordinate body slots X) (coordinate body slots Y))
    (next : overMap (coordinate body slots Y) (coordinate body slots Z)) :
    overMap (coordinate body slots X) (coordinate body slots Z) :=
  ⟨first.val.thenMap next.val, (congrArg first.val.thenMap next.property).trans first.property⟩

private theorem along_comp (first : overMap (coordinate body slots X) (coordinate body slots Y))
    (next : overMap (coordinate body slots Y) (coordinate body slots Z)) :
    (along q body slots (composed body slots first next)).val =
      (along q body slots first).val.thenMap (along q body slots next).val :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl (congrArg (fun map => map.apply point.val.2)
    (mapTables_comp q first.val (slot_fits body slots first) next.val (slot_fits body slots next)
      (slot_fits body slots (composed body slots first next)))))

/-- Take the actual table of the complete body homotopy and restrict it
    to the same prescribed profile in every generalized probe. -/
def relativeLine (hom : RelativeMapHomotopy (coordinate body slots X) (coordinate body slots Y)) :
    RelativeMapHomotopy (profile q body slots X) (profile q body slots Y) :=
  pullHomotopy (profileHomotopy q (snd A Q) hom) (expected q)

/-- The literal raw table homotopy reads the original endpoint table at each sign. -/
theorem relativeLine_end (hom : RelativeMapHomotopy (coordinate body slots X) (coordinate body slots Y)) (side : Bool) :
    ((relativeLine q body slots hom).atEnd side).value =
      (along q body slots ⟨(hom.atEnd side).value, Map.equal_of_apply_eq (hom.atEnd side).over⟩).val :=
  (pullHomotopy_end (profileHomotopy q (snd A Q) hom) (expected q) side).trans
    (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
      (congrArg (fun map => map.apply point.val.2) (profileHomotopy_end q (snd A Q) hom side))))

/-- A fibrewise homotopy inverse for the body induces one for the actual
    raw table comparison, over the result index and chosen external parameter. -/
def tableInverse (f : Move X Y)
    (givenInverse : Inverse (coordinate body slots X) (coordinate body slots Y) (bodyMove body slots f)) :
    Inverse (profile q body slots X) (profile q body slots Y) (along q body slots (bodyMove body slots f)) where
  back := along q body slots givenInverse.back
  source := relativeLine q body slots givenInverse.source
  target := relativeLine q body slots givenInverse.target
  source_lower := (relativeLine_end q body slots givenInverse.source false).trans
    ((along_ext q body slots givenInverse.source_lower).trans (along_comp q body slots (bodyMove body slots f) givenInverse.back))
  source_upper := (relativeLine_end q body slots givenInverse.source true).trans
    ((along_ext q body slots givenInverse.source_upper).trans (along_id q body slots))
  target_lower := (relativeLine_end q body slots givenInverse.target false).trans
    ((along_ext q body slots givenInverse.target_lower).trans (along_comp q body slots givenInverse.back (bodyMove body slots f)))
  target_upper := (relativeLine_end q body slots givenInverse.target true).trans
    ((along_ext q body slots givenInverse.target_upper).trans (along_id q body slots))

section Guard

variable (face : CofibrantParameterFace Cofibrations.original K)

private def forgetIndex {S T : Context.{u}} {a : Map S (Product A K)} {b : Map T (Product A K)}
    (move : overMap a b) : overMap (a.thenMap (snd A K)) (b.thenMap (snd A K)) :=
  ⟨move.val, Map.equal_of_apply_eq fun point => congrArg Prod.snd (congrArg (fun map => map.apply point) move.property)⟩

private abbrev written := guard (input q body slots) (tableParameter q body slots) face

private def guardedInverse (f : Move X Y)
    (givenInverse : Inverse (coordinate body slots X) (coordinate body slots Y) (bodyMove body slots f)) :
    Inverse ((written q body slots face).obj X).project ((written q body slots face).obj Y).project
      ((written q body slots face).map f) := by
  let chosen := tableInverse q body slots f givenInverse
  let backwards := forgetIndex chosen.back
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨guardMap face backwards, Map.equal_of_apply_eq fun point => congrArg Prod.fst
      (congrArg (fun map => map.apply point.val) chosen.back.property)⟩
  · exact projectHomotopy (fst A K) (guardHomotopy chosen.source (SignatureNativeGuardedCellFilling.pullFace face (snd A K)))
  · exact projectHomotopy (fst A K) (guardHomotopy chosen.target (SignatureNativeGuardedCellFilling.pullFace face (snd A K)))
  · exact Map.equal_of_apply_eq fun point => Subtype.ext
      (congrArg (fun map => map.apply point.val) chosen.source_lower)
  · exact Map.equal_of_apply_eq fun point => Subtype.ext
      (congrArg (fun map => map.apply point.val) chosen.source_upper)
  · exact Map.equal_of_apply_eq fun point => Subtype.ext
      (congrArg (fun map => map.apply point.val) chosen.target_lower)
  · exact Map.equal_of_apply_eq fun point => Subtype.ext
      (congrArg (fun map => map.apply point.val) chosen.target_upper)

variable {test : Tests.{u}} (laws : Laws test)

include laws in
/-- Actual raw arity and guard changes are test weak whenever the body
    carries a fibrewise homotopy inverse over its entire written profile. -/
theorem actual_weak (f : Move X Y)
    (givenInverse : Inverse (coordinate body slots X) (coordinate body slots Y) (bodyMove body slots f)) :
    test.weak ((input q body slots).map f).val ∧ test.weak ((written q body slots face).map f).val :=
  ⟨(along_raw q body slots f) ▸ inverse_weak laws (tableInverse q body slots f givenInverse),
    inverse_weak laws (guardedInverse q body slots face f givenInverse)⟩

include laws in
/-- This is the local pair of test trivial-cofibration preservation
    laws, on the actual dependent external branch and its original guard. -/
theorem acyclic (f : Move X Y) (mono : Mono ((body.map f).val))
    (givenInverse : Inverse (coordinate body slots X) (coordinate body slots Y) (bodyMove body slots f)) :
    (Mono ((input q body slots).map f).val ∧ test.weak ((input q body slots).map f).val) ∧
      (Mono ((written q body slots face).map f).val ∧ test.weak ((written q body slots face).map f).val) := by
  have needed := actual_weak q body slots face laws f givenInverse
  have arityMono : Mono ((input q body slots).map f).val :=
    fun d _ _ same => Subtype.ext (Prod.ext (congrArg (fun point => point.val.1) same)
      (mapTables_mono q (body.map f).val (slots.natural f) mono d (congrArg (fun point => point.val.2) same)))
  exact ⟨⟨arityMono, needed.1⟩, ⟨fun d _ _ same => Subtype.ext (arityMono d (congrArg Subtype.val same)), needed.2⟩⟩

end Guard
end
end NatCubical.Glue.Sections.SignatureNativePrefixRawTableHomotopies
