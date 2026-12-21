import CubicalSignatureNativeRaisedTableSupport

namespace NatCubical.Glue.Sections.SignatureNativeRaisedTableReadback

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised raisedMap)
open SignatureNativeRaisedTableSupport (raiseObject raiseMove WrittenTable)
open SignatureNativePrefixRecursiveCellTower (Object Move first)
open SignatureNativePrefixCellAttachment (Identify)
open SignatureNativePrefixGuardedRawTableRule (input operand operand_index rawSignature)
open SignatureNativePrefixRelativeMapSpaces (snd)
open SignatureNativeArityMotionTables (Tables)
open DependentProduct (Section)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {Q K Z : Context.{u}} (q : Map Q K)

private abbrev oldTable := Tables q (snd Z Q)
private abbrev newTable := Tables (raisedMap q) (snd (raised Z) (raised Q))

private def pack {d : Nat} (pair : Z.At d × Q.At d) : (raised Z).At d × (raised Q).At d :=
  (⟨pair.1⟩, ⟨pair.2⟩)

private def unpack {d : Nat} (pair : (raised Z).At d × (raised Q).At d) : Z.At d × Q.At d :=
  (pair.1.down, pair.2.down)

private def raiseSection {d : Nat} {base : K.At d} (entries : Section q (snd Z Q) base) :
    Section (raisedMap q) (snd (raised Z) (raised Q)) (ULift.up base) where
  apply sub slot fits := pack (entries.apply sub slot.down (congrArg ULift.down fits))
  atArgument sub slot fits := congrArg ULift.up (entries.atArgument sub slot.down (congrArg ULift.down fits))
  natural sub slot fits next later := congrArg pack (entries.natural sub slot.down (congrArg ULift.down fits) next
    (congrArg ULift.down later))
  congruent same slot fits later := congrArg pack
    (entries.congruent same slot.down (congrArg ULift.down fits) (congrArg ULift.down later))

private def readSection {d : Nat} {base : (raised K).At d}
    (entries : Section (raisedMap q) (snd (raised Z) (raised Q)) base) : Section q (snd Z Q) base.down where
  apply sub slot fits := unpack (entries.apply sub (ULift.up slot) (congrArg ULift.up fits))
  atArgument sub slot fits := congrArg ULift.down (entries.atArgument sub ⟨slot⟩ (congrArg ULift.up fits))
  natural sub slot fits next later := congrArg unpack (entries.natural sub ⟨slot⟩ (congrArg ULift.up fits) next
    (congrArg ULift.up later))
  congruent same slot fits later := congrArg unpack
    (entries.congruent same ⟨slot⟩ (congrArg ULift.up fits) (congrArg ULift.up later))

private def raiseEntries : Map (oldTable (Z := Z) q) (newTable (Z := Z) q) where
  apply point := ⟨⟨point.1⟩, raiseSection q point.2⟩
  natural _ _ := Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl))

private def readEntries : Map (newTable (Z := Z) q) (oldTable (Z := Z) q) where
  apply point := ⟨point.1.down, readSection q point.2⟩
  natural _ _ := Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl))

private theorem entries_read_raise {d : Nat} (point : (oldTable (Z := Z) q).At d) :
    (readEntries q).apply ((raiseEntries q).apply point) = point :=
  Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl))

private theorem entries_raise_read {d : Nat} (point : (newTable (Z := Z) q).At d) :
    (raiseEntries q).apply ((readEntries q).apply point) = point :=
  Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl))

variable {A : Context.{u}} (X : Object A)

private abbrev oldInput := (input q).obj X
private abbrev newInput := (input (raisedMap q)).obj (raiseObject X)

private def nameInputAt {d : Nat} (point : (oldInput q X).total.At d) : (newInput q X).total.At d := by
  refine ⟨((⟨point.val.1.1⟩, ⟨point.val.1.2⟩), (raiseEntries q).apply point.val.2), ?_⟩
  have parameter : point.val.2.1 = point.val.1.2 := congrArg Sigma.fst point.property
  apply Sigma.ext (congrArg ULift.up parameter)
  apply Section.dependent_ext (congrArg ULift.up parameter)
  intro e sub slot fits expected
  have original : q.apply slot.down = K.restrict point.val.1.2 sub := congrArg ULift.down expected
  exact Prod.ext (congrArg ULift.up (operand_index q point sub slot.down original))
    (congrArg ULift.up (point.val.2.2.atArgument sub slot.down (congrArg ULift.down fits)))

private def readInputAt {d : Nat} (point : (newInput q X).total.At d) : (oldInput q X).total.At d := by
  refine ⟨((point.val.1.1.down, point.val.1.2.down), (readEntries q).apply point.val.2), ?_⟩
  have parameter : point.val.2.1 = point.val.1.2 := congrArg Sigma.fst point.property
  apply Sigma.ext (congrArg ULift.down parameter)
  apply Section.dependent_ext (congrArg ULift.down parameter)
  intro e sub slot fits expected
  have promoted : (raisedMap q).apply (ULift.up slot) = (raised K).restrict point.val.1.2 sub :=
    congrArg ULift.up expected
  exact Prod.ext (congrArg ULift.down (operand_index (raisedMap q) point sub ⟨slot⟩ promoted))
    (congrArg ULift.down (point.val.2.2.atArgument sub ⟨slot⟩ (congrArg ULift.up fits)))

/-- Re-encode the complete old table at the lifted seed while keeping
the original result coordinate and every generalized external slot. -/
def nameInput : Map (oldInput q X).total (newInput q X).total where
  apply := nameInputAt q X
  natural point sub := Subtype.ext (Prod.ext rfl ((raiseEntries q).natural point.val.2 sub))

def readInput : Map (newInput q X).total (oldInput q X).total where
  apply := readInputAt q X
  natural point sub := Subtype.ext (Prod.ext rfl ((readEntries q).natural point.val.2 sub))

def inputIso : Iso (oldInput q X).total (newInput q X).total where
  forward := nameInput q X
  backward := readInput q X
  backward_forward point := Subtype.ext (Prod.ext rfl (entries_read_raise q point.val.2))
  forward_backward point := Subtype.ext (Prod.ext rfl (entries_raise_read q point.val.2))

theorem name_result : (nameInput q X).thenMap (newInput q X).project =
    (oldInput q X).project.thenMap (⟨ULift.up, fun _ _ => rfl⟩ : Map A (raised A)) := rfl

theorem name_operand {d e : Nat} (point : (oldInput q X).total.At d) (probe : CubeSub d e) (slot : Q.At e)
    (named : q.apply slot = K.restrict point.val.1.2 probe) :
    operand (raisedMap q) ((nameInput q X).apply point) probe ⟨slot⟩ (congrArg ULift.up named) =
      ULift.up (operand q point probe slot named) := rfl

theorem name_natural {Y : Object A} (move : Move X Y) :
    (nameInput q X).thenMap ((input (raisedMap q)).map (raiseMove move)).val =
      ((input q).map move).val.thenMap (nameInput q Y) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Section.ext ?_)))
  exact fun _ _ _ => rfl

section Guard

variable (source : WrittenTable.{u})

def nameGuard : Map ((source.original A).guard.obj X).total ((source.promoted A).guard.obj (raiseObject X)).total :=
  ⟨fun point => ⟨(nameInput source.projection X).apply point.val, point.property⟩,
    fun point sub => Subtype.ext ((nameInput source.projection X).natural point.val sub)⟩

def readGuard : Map ((source.promoted A).guard.obj (raiseObject X)).total ((source.original A).guard.obj X).total :=
  ⟨fun point => ⟨(readInput source.projection X).apply point.val, point.property⟩,
    fun point sub => Subtype.ext ((readInput source.projection X).natural point.val sub)⟩

def guardIso : Iso ((source.original A).guard.obj X).total ((source.promoted A).guard.obj (raiseObject X)).total where
  forward := nameGuard X source
  backward := readGuard X source
  backward_forward point := Subtype.ext ((inputIso source.projection X).backward_forward point.val)
  forward_backward point := Subtype.ext ((inputIso source.projection X).forward_backward point.val)

theorem name_guard :
    (nameGuard X source).thenMap ((source.promoted A).includeGuard (raiseObject X)).val =
      ((source.original A).includeGuard X).val.thenMap (nameInput source.projection X) := rfl

theorem name_boundary :
    (nameGuard X source).thenMap ((source.promoted A).boundary (raiseObject X)).val =
      ((source.original A).boundary X).val.thenMap (⟨ULift.up, fun _ _ => rfl⟩ : Map X.total (raised X.total)) := rfl

private theorem read_boundary :
    (readGuard X source).thenMap ((source.original A).boundary X).val =
      ((source.promoted A).boundary (raiseObject X)).val.thenMap (⟨ULift.down, fun _ _ => rfl⟩ : Map (raised X.total) X.total) := rfl

abbrev oldStage := first (source.original A) X
abbrev newStage := first (source.promoted A) (raiseObject X)

/-- Move the actual original pushout to the upper universe. Its only
identifications are still the very same original guarded reads. -/
def nameStage : Map (oldStage X source).after.total (newStage X source).after.total where
  apply point := Quot.lift (fun cell => match cell with
    | .inl seed => Quot.mk _ (.inl (ULift.up seed))
    | .inr input => Quot.mk _ (.inr ((nameInput source.projection X).apply input)))
    (fun _ _ same => by
      cases same with
      | guard guard =>
        exact Quot.sound (Identify.guard ((nameGuard X source).apply guard))) point
  natural point sub := by
    induction point using Quot.ind with
    | mk value =>
      cases value with
      | inl seed => rfl
      | inr input => exact congrArg (newStage X source).operation.val.apply ((nameInput source.projection X).natural input sub)

def readStage : Map (newStage X source).after.total (oldStage X source).after.total where
  apply point := Quot.lift (fun cell => match cell with
    | .inl seed => Quot.mk _ (.inl seed.down)
    | .inr input => Quot.mk _ (.inr ((readInput source.projection X).apply input)))
    (fun _ _ same => by
      cases same with
      | guard guard =>
        exact Quot.sound (Identify.guard ((readGuard X source).apply guard))) point
  natural point sub := by
    induction point using Quot.ind with
    | mk value =>
      cases value with
      | inl seed => rfl
      | inr input => exact congrArg (oldStage X source).operation.val.apply ((readInput source.projection X).natural input sub)

def stageIso : Iso (oldStage X source).after.total (newStage X source).after.total where
  forward := nameStage X source
  backward := readStage X source
  backward_forward point := by
    induction point using Quot.ind with
    | mk value =>
      cases value with
      | inl seed => rfl
      | inr input => exact congrArg (oldStage X source).operation.val.apply ((inputIso source.projection X).backward_forward input)
  forward_backward point := by
    induction point using Quot.ind with
    | mk value =>
      cases value with
      | inl seed => rfl
      | inr input => exact congrArg (newStage X source).operation.val.apply ((inputIso source.projection X).forward_backward input)

theorem stage_seed : (oldStage X source).inclusion.val.thenMap (nameStage X source) =
    (⟨ULift.up, fun _ _ => rfl⟩ : Map X.total (raised X.total)).thenMap (newStage X source).inclusion.val := rfl

theorem stage_cell : (oldStage X source).operation.val.thenMap (nameStage X source) =
    (nameInput source.projection X).thenMap (newStage X source).operation.val := rfl

theorem stage_result : (nameStage X source).thenMap (newStage X source).after.project =
    (oldStage X source).after.project.thenMap (⟨ULift.up, fun _ _ => rfl⟩ : Map A (raised A)) := by
  apply Map.equal_of_apply_eq
  intro d point
  induction point using Quot.ind with
  | mk value => cases value <;> rfl

end Guard
end
end NatCubical.Glue.Sections.SignatureNativeRaisedTableReadback
