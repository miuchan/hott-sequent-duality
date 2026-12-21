import CubicalSignatureNativeIndexedCotensor
import CubicalSignatureNativeEnrichedFreeAlgebra

namespace NatCubical.Glue.Sections.SignatureNativeEnrichedIndexedExtension

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Signature Move Algebra Preserves)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction pre)
open SignatureNativeIndexedGuardedOperations (signature FamilyAlgebra preserves_iff)
open SignatureNativeIndexedAlgebraExtension (labels joint olderPart base unit unit_preserves extend extend_preserves extend_unit extend_unique)
open SignatureNativeIndexedCotensor (olderAction combinedAction older_operation)
open SignatureNativeGuardedAlgebraCotensor (algebra nameStrict readStrict read_nameStrict)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeRawCotensor (power read_injective read_then name_read read_name)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {I J : Type (u+1)} (older : I → Signature A) (newer : J → Signature A)
  (first : ∀ i, GuardedAction (older i)) (next : ∀ j, GuardedAction (newer j))

private abbrev action := combinedAction older newer first next

private abbrev prior := olderAction older first

private abbrev readOld (target : Algebra (joint older newer)) := (olderPart older newer target).name older

private theorem preservesOld {source target : Algebra (joint older newer)} {move : Move source.carrier target.carrier}
    (strict : Preserves (joint older newer) source target move) :
    Preserves (signature older) (readOld older newer source) (readOld older newer target) move := by
  have each := (preserves_iff (labels older newer) source target move).mp strict
  apply (preserves_iff older (readOld older newer source) (readOld older newer target) move).mpr
  intro i
  exact each (.inl i)

variable (old : FamilyAlgebra older) (target : Algebra (joint older newer))

private theorem power_preserves_iff {rank : Nat} (map : Move old.carrier (power rank target.carrier)) :
    Preserves (signature older) (old.name older) (readOld older newer (algebra (action older newer first next) target rank)) map ↔
      Preserves (signature older) (old.name older) (algebra (prior older first) (readOld older newer target) rank) map := by
  let jointPower := algebra (action older newer first next) target rank
  let full := readOld older newer jointPower
  let part := algebra (prior older first) (readOld older newer target) rank
  have left := preserves_iff older (old.name older) full map
  have right := preserves_iff older (old.name older) part map
  have components (i : I) :
      ((SignatureNativeIndexedGuardedOperations.read older full).operation i).val =
        ((SignatureNativeIndexedGuardedOperations.read older part).operation i).val :=
    congrArg Subtype.val (older_operation older newer first next target rank i)
  exact ⟨fun keep => right.mpr (fun i => (left.mp keep i).trans
      (congrArg ((older i).input.map map).val.thenMap (components i))),
    fun keep => left.mpr (fun i => (right.mp keep i).trans
      (congrArg ((older i).input.map map).val.thenMap (components i).symm))⟩

variable {O : OrdinalShape.{u}} {seed : O.Index} (least : ∀ a, O.atOrBefore seed a)
  (complete : (FromStage.history (O := O) (joint older newer) (base older newer old) seed).Complete)

private abbrev JointMaps := StrictMaps (action older newer first next).input complete.algebra target
private abbrev OldMaps := StrictMaps (prior older first).input (old.name older) (readOld older newer target)

private def restrictNamed {d : Nat} (cube : (JointMaps older newer first next old target complete).At d) :=
  let named := nameStrict (action older newer first next) target d complete.algebra cube
  let map := (unit older newer old least complete).thenDo named.val
  let preserved := (unit_preserves older newer old least complete).thenDo (preservesOld older newer named.property)
  (⟨map, (power_preserves_iff older newer first next old target map).mp preserved⟩ :
    {map : Move old.carrier (algebra (prior older first) (readOld older newer target) d).carrier //
      Preserves (signature older) (old.name older) (algebra (prior older first) (readOld older newer target) d) map})

private def restrictCube {d : Nat} (cube : (JointMaps older newer first next old target complete).At d) :
    (OldMaps older newer first old target).At d :=
  readStrict (prior older first) (readOld older newer target) d (old.name older)
    (restrictNamed older newer first next old target least complete cube)

private theorem restrictCube_reads {d : Nat} (cube : (JointMaps older newer first next old target complete).At d) :
    (restrictCube older newer first next old target least complete cube).val =
      (pre (unit older newer old least complete)).apply cube.val :=
  (read_then d target.carrier _ _).trans (congrArg (pre (unit older newer old least complete)).apply (read_name d target.carrier cube.val))

def restriction : Map (JointMaps older newer first next old target complete) (OldMaps older newer first old target) where
  apply := restrictCube older newer first next old target least complete
  natural cube sub := Subtype.ext
    ((congrArg (fun map => (Space old.carrier.project target.carrier.project).restrict map sub) (restrictCube_reads older newer first next old target least complete cube)).trans
      (((pre (unit older newer old least complete)).natural cube.val sub).trans
        (restrictCube_reads older newer first next old target least complete ((JointMaps older newer first next old target complete).restrict cube sub)).symm))

private def extendNamed {d : Nat} (cube : (OldMaps older newer first old target).At d) :=
  let selected := nameStrict (prior older first) (readOld older newer target) d (old.name older) cube
  let atPower := algebra (action older newer first next) target d
  let keeps := (power_preserves_iff older newer first next old target selected.val).mpr selected.property
  (⟨SignatureNativeIndexedAlgebraExtension.extend older newer old (target := atPower) selected.val keeps least complete,
    SignatureNativeIndexedAlgebraExtension.extend_preserves older newer old (target := atPower) selected.val keeps least complete⟩ :
    {map : Move complete.algebra.carrier atPower.carrier // Preserves (joint older newer) complete.algebra atPower map})

def extendCube {d : Nat} (cube : (OldMaps older newer first old target).At d) :
    (JointMaps older newer first next old target complete).At d :=
  readStrict (action older newer first next) target d complete.algebra (extendNamed older newer first next old target least complete cube)

theorem restrict_extend {d : Nat} (cube : (OldMaps older newer first old target).At d) :
    (restriction older newer first next old target least complete).apply (extendCube older newer first next old target least complete cube) = cube := by
  let selected := nameStrict (prior older first) (readOld older newer target) d (old.name older) cube
  let argument := extendNamed older newer first next old target least complete cube
  let keeps := (power_preserves_iff older newer first next old target selected.val).mpr selected.property
  have onUnit : (unit older newer old least complete).thenDo argument.val = selected.val :=
    Subtype.ext (extend_unit older newer old (target := algebra (action older newer first next) target d)
      selected.val keeps least complete)
  apply Subtype.ext
  exact (restrictCube_reads older newer first next old target least complete _).trans
    ((read_then d target.carrier (unit older newer old least complete) argument.val).symm.trans
      ((congrArg (SignatureNativeRawCotensor.read d target.carrier) onUnit).trans (read_name d target.carrier cube.val)))

theorem extend_restrict {d : Nat} (cube : (JointMaps older newer first next old target complete).At d) :
    extendCube older newer first next old target least complete ((restriction older newer first next old target least complete).apply cube) = cube := by
  let named := nameStrict (action older newer first next) target d complete.algebra cube
  let seed := (restriction older newer first next old target least complete).apply cube
  let selected := nameStrict (prior older first) (readOld older newer target) d (old.name older) seed
  let keeps := (power_preserves_iff older newer first next old target selected.val).mpr selected.property
  have reads : (unit older newer old least complete).thenDo named.val = selected.val := by
    apply read_injective d target.carrier
    exact (read_then d target.carrier (unit older newer old least complete) named.val).trans
      ((congrArg (pre (unit older newer old least complete)).apply (read_name d target.carrier cube.val)).trans
        ((restrictCube_reads older newer first next old target least complete cube).symm.trans
          (read_name d target.carrier seed.val).symm))
  have same := (SignatureNativeIndexedAlgebraExtension.extend_unique older newer old
    (target := algebra (action older newer first next) target d) selected.val keeps least complete named.val named.property (congrArg Subtype.val reads)).symm
  exact (congrArg (readStrict (action older newer first next) target d complete.algebra) (Subtype.ext same)).trans
    (read_nameStrict (action older newer first next) target d complete.algebra cube)

/-- The relative free enlargement along disjoint new labels represents
    the whole strict mapping space under the original operations. -/
def iso : Iso (JointMaps older newer first next old target complete) (OldMaps older newer first old target) where
  forward := restriction older newer first next old target least complete
  backward := ⟨extendCube older newer first next old target least complete, fun cube sub => by
    let firstCube := (JointMaps older newer first next old target complete).restrict
      (extendCube older newer first next old target least complete cube) sub
    have compare := ((restriction older newer first next old target least complete).natural
      (extendCube older newer first next old target least complete cube) sub).symm.trans
      (congrArg (fun f => (OldMaps older newer first old target).restrict f sub)
        (restrict_extend older newer first next old target least complete cube))
    exact (extend_restrict older newer first next old target least complete firstCube).symm.trans
      (congrArg (extendCube older newer first next old target least complete) compare)⟩
  backward_forward := extend_restrict older newer first next old target least complete
  forward_backward := restrict_extend older newer first next old target least complete

end
end NatCubical.Glue.Sections.SignatureNativeEnrichedIndexedExtension
