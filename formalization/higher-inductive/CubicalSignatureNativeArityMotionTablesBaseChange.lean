import CubicalPresheafPiBaseChange
import CubicalSignatureNativeArityMotionTables
import CubicalSignatureNativeArityMotionPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeArityMotionTablesBaseChange

open BoundSides (CubeSub)
open DependentProduct (Section productMap productLift mappedSection_apply)
open SignatureNativeArityMotionTables (Tables parameter)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

section Tables

variable {K K' Q A : Presheaf.{u}} (q : Map Q K) (change : Map K' K)

abbrev slots := q.pullback change
abbrev slotBase := q.pullbackProjection change
abbrev oldSlot := q.pullbackForget change

variable (a : Map A Q)

abbrev values := a.pullback (oldSlot q change)
abbrev coordinate := a.pullbackProjection (oldSlot q change)
abbrev oldValue := a.pullbackForget (oldSlot q change)

abbrev source := Tables (slotBase q change) (coordinate q change a)
abbrev target := Tables q a
abbrev pulled := (parameter (a := a) q).pullback change

private abbrev tablesMap := productMap (q.pullbackFamilyMap change)
  (a.pullbackFamilyMap (oldSlot q change)) (q.pullbackLift change)

private abbrev tablesLift := productLift (q.pullbackFamilyMap change)
  (a.pullbackFamilyMap (oldSlot q change)) (q.pullbackLift change) (a.pullbackLift (oldSlot q change))

/-- Forget the extra coordinate of the external slots, retaining the entire
    original table over the changed parameter. -/
def forget : Map (source q change a) (target q a) := (tablesMap q change a).value

theorem forget_parameter :
    (forget q change a).thenMap (parameter q) =
      (parameter (a := coordinate q change a) (slotBase q change)).thenMap change :=
  Map.equal_of_apply_eq ((tablesMap q change a).over)

/-- A generalized old slot over the changed parameter has a canonical
    mate in the actual external pullback. -/
def liftSlot {d e : Nat} (k : K'.At d) (probe : CubeSub d e) (slot : Q.At e)
    (named : q.apply slot = K.restrict (change.apply k) probe) : (slots q change).At e :=
  ⟨(K'.restrict k probe, slot), named.trans (change.natural k probe)⟩

/-- Read each original operand by the exact corresponding generalized slot
    of the table after base change. -/
theorem forget_reads {d e : Nat} (entry : (source q change a).At d)
    (probe : CubeSub d e) (slot : Q.At e) (named : q.apply slot = K.restrict (change.apply entry.1) probe) :
    ((forget q change a).apply entry).2.apply probe slot named =
      (oldValue q change a).apply (entry.2.apply probe (liftSlot q change entry.1 probe slot named) rfl) :=
  mappedSection_apply (q.pullbackFamilyMap change) (a.pullbackFamilyMap (oldSlot q change)) (q.pullbackLift change)
    entry.2 probe (liftSlot q change entry.1 probe slot named) rfl named

private def pack : Map (source q change a) (pulled q change a) where
  apply entry := ⟨(entry.1, (forget q change a).apply entry), (tablesMap q change a).over entry⟩
  natural entry sub := Subtype.ext (Prod.ext rfl ((forget q change a).natural entry sub))

private def unpack : Map (pulled q change a) (source q change a) where
  apply entry := (tablesLift q change a).lift entry.val.1 entry.val.2 entry.property
  natural entry sub := by
    apply (tablesLift q change a).ext
    · exact ((parameter (a := coordinate q change a) (slotBase q change)).natural _ sub).symm.trans
        ((congrArg (fun value => K'.restrict value sub) ((tablesLift q change a).lift_parameter _ _ _)).trans
          ((tablesLift q change a).lift_parameter _ _ _).symm)
    · exact ((forget q change a).natural _ sub).symm.trans
        ((congrArg (fun value => (target q a).restrict value sub) ((tablesLift q change a).lift_value _ _ _)).trans
          ((tablesLift q change a).lift_value _ _ _).symm)

/-- Dependent products along the changed external map are strictly
    Cartesian at the level of the actual generalized tables. -/
def tablesIso : Iso (source q change a) (pulled q change a) where
  forward := pack q change a
  backward := unpack q change a
  backward_forward entry := (tablesLift q change a).ext
    ((tablesLift q change a).lift_parameter entry.1 ((forget q change a).apply entry) ((tablesMap q change a).over entry))
    ((tablesLift q change a).lift_value entry.1 ((forget q change a).apply entry) ((tablesMap q change a).over entry))
  forward_backward _ := Subtype.ext (Prod.ext
    ((tablesLift q change a).lift_parameter _ _ _)
    ((tablesLift q change a).lift_value _ _ _))

theorem iso_parameter :
    (tablesIso q change a).forward.thenMap ((parameter (a := a) q).pullbackProjection change) =
      parameter (a := coordinate q change a) (slotBase q change) := Map.equal_of_apply_eq fun _ => rfl

theorem iso_forget :
    (tablesIso q change a).forward.thenMap ((parameter (a := a) q).pullbackForget change) =
      forget q change a := Map.equal_of_apply_eq fun _ => rfl

end Tables


section Shapes

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeDependentMappingPaths (model)
open SignatureNativeArityMotions (Shape Morphism constant)
open SignatureNativeArityMotionPullbacks (pullback left right lift)
open SignatureNativeArityMotionTables (tabulate tabulateParameter)
open NatCubical.DependentVectors (pathArgument)

variable {B K K' Q : Context.{u}} {S : Shape B}

/-- A map of fixed external shapes preserves the constant trajectory. -/
def external (map : Map K' K) : Morphism (constant B K') (constant B K) where
  map _ := map
  natural _ := rfl
  preserves _ := Map.equal_of_apply_eq fun point => map.natural point CubeSub.weaken

variable (q : Map Q K) (change : Map K' K) (a : Morphism S (constant B Q))

private abbrev forgetSlot := external (B := B) (oldSlot q change)

/-- The moving shape pulled back to the actual new external slots. -/
def reindexShape : Shape B := pullback (forgetSlot q change) a

def reindexCoordinate : Morphism (reindexShape q change a) (constant B (slots q change)) :=
  left (forgetSlot q change) a

def reindexedTables : Shape B := tabulate (slotBase q change) (reindexCoordinate q change a)

def baseChangedTables : Shape B := pullback (external (B := B) change) (tabulateParameter q a)

private theorem lifted_slot_restrict {d e : Nat} (k : K'.At d) (sub : CubeSub d e)
    (probe : CubeSub e f) (s : Q.At f)
    (before : q.apply s = K.restrict (change.apply (K'.restrict k sub)) probe)
    (after : q.apply s = K.restrict (change.apply k) (sub.thenDo probe)) :
    liftSlot q change (K'.restrict k sub) probe s before =
      liftSlot q change k (sub.thenDo probe) s after :=
  Subtype.ext (Prod.ext (K'.compose k sub probe) rfl)

/-- Forgetting slot lifts preserves both the declaration maps and motion
    at every generalized parameter probe of the table. -/
def forgetTables : Morphism (reindexedTables q change a) (tabulate q a) where
  map X := forget q change (a.map X)
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d entry
    refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
    intro e probe s named
    change (S.change f).apply (((forget q change (a.map X)).apply entry).2.apply probe s named) =
      ((forget q change (a.map Y)).apply (((reindexedTables q change a).change f).apply entry)).2.apply probe s named
    let next := ((reindexedTables q change a).change f).apply entry
    have earlier := forget_reads q change (a.map X) entry probe s named
    have later := forget_reads q change (a.map Y) next probe s named
    exact (congrArg (S.change f).apply earlier).trans later.symm
  preserves {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d entry
    have base := change.natural entry.1 CubeSub.weaken
    refine Sigma.ext base (Section.dependent_ext base ?_)
    intro e probe s before after
    let originalProbe := CubeSub.weaken.thenDo probe
    have originalNamed : q.apply s = K.restrict (change.apply entry.1) originalProbe :=
      before.trans (K.compose (change.apply entry.1) CubeSub.weaken probe)
    let originalSlot := liftSlot q change entry.1 originalProbe s originalNamed
    let moved := liftSlot q change (K'.restrict entry.1 CubeSub.weaken) probe s after
    have lifted : moved = originalSlot :=
      lifted_slot_restrict q change entry.1 CubeSub.weaken probe s after originalNamed
    have atMoved : (slotBase q change).apply moved = K'.restrict entry.1 originalProbe :=
      K'.compose entry.1 CubeSub.weaken probe
    let next := ((reindexedTables q change a).motion f).apply entry
    have earlier := forget_reads q change (a.map (model f)) entry originalProbe s originalNamed
    have later := forget_reads q change (a.map Y) next probe s after
    let specialize (value : (S.space (model f)).At e) :=
      (S.space Y).restrict ((S.motion f).apply value) (pathArgument (probe 0))
    exact (congrArg specialize earlier).trans
      ((congrArg (fun value => specialize ((oldValue q change (a.map (model f))).apply value))
        (entry.2.apply_arg_eq originalProbe lifted atMoved rfl).symm).trans later.symm)

private abbrev newParameter := tabulateParameter (slotBase q change) (reindexCoordinate q change a)
private abbrev oldParameter := tabulateParameter q a

/-- The comparison is a genuine morphism to the shape pullback,
    with the entire motion of both projections. -/
def compare : Morphism (reindexedTables q change a) (baseChangedTables q change a) :=
  lift (external change) (oldParameter q a) (newParameter q change a) (forgetTables q change a)
    (fun X => (forget_parameter q change (a.map X)).symm)

theorem compare_exact (X : Model B) :
    (compare q change a).map X = (tablesIso q change (a.map X)).forward :=
  Map.equal_of_apply_eq fun _ => rfl

theorem compare_parameter (X : Model B) :
    ((compare q change a).map X).thenMap ((left (external change) (oldParameter q a)).map X) =
      (newParameter q change a).map X :=
  Map.equal_of_apply_eq fun _ => rfl

theorem compare_forget (X : Model B) :
    ((compare q change a).map X).thenMap ((right (external change) (oldParameter q a)).map X) =
      (forgetTables q change a).map X :=
  Map.equal_of_apply_eq fun _ => rfl

/-- The whole-motion comparison is the forward leg of each actual
    presheaf base-change isomorphism. -/
def comparisonIso (X : Model B) :
    Iso ((reindexedTables q change a).space X) ((baseChangedTables q change a).space X) where
  forward := (compare q change a).map X
  backward := (tablesIso q change (a.map X)).backward
  backward_forward entry :=
    (congrArg ((tablesIso q change (a.map X)).backward).apply
      (congrArg (fun value => value.apply entry) (compare_exact q change a X))).trans
        ((tablesIso q change (a.map X)).backward_forward entry)
  forward_backward entry :=
    (congrArg (fun value => value.apply ((tablesIso q change (a.map X)).backward.apply entry))
      (compare_exact q change a X)).trans ((tablesIso q change (a.map X)).forward_backward entry)

private theorem forward_injective {X : Model B} {d : Nat}
    {first next : ((reindexedTables q change a).space X).At d}
    (equal : ((compare q change a).map X).apply first = ((compare q change a).map X).apply next) :
    first = next :=
  ((comparisonIso q change a X).backward_forward first).symm.trans
    ((congrArg (comparisonIso q change a X).backward.apply equal).trans
      ((comparisonIso q change a X).backward_forward next))

/-- The inverse restores the new parameters of the entire table and
    preserves strict change and motion, by uniqueness of the Cartesian readback. -/
def restore : Morphism (baseChangedTables q change a) (reindexedTables q change a) where
  map X := (comparisonIso q change a X).backward
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d entry
    apply forward_injective q change a
    let old := (comparisonIso q change a X).backward.apply entry
    let shifted := ((baseChangedTables q change a).change f).apply entry
    exact (congrArg (fun value => value.apply old) ((compare q change a).natural f)).symm.trans
      ((congrArg ((baseChangedTables q change a).change f).apply
        ((comparisonIso q change a X).forward_backward entry)).trans
          ((comparisonIso q change a Y).forward_backward shifted).symm)
  preserves {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d entry
    apply forward_injective q change a
    let old := (comparisonIso q change a (model f)).backward.apply entry
    let moved := ((baseChangedTables q change a).motion f).apply entry
    exact (congrArg (fun value => value.apply old) ((compare q change a).preserves f)).symm.trans
      ((congrArg ((baseChangedTables q change a).motion f).apply
        ((comparisonIso q change a (model f)).forward_backward entry)).trans
          ((comparisonIso q change a Y).forward_backward moved).symm)

theorem compare_restore :
    (compare q change a).thenMap (restore q change a) = Morphism.id (reindexedTables q change a) :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq ((comparisonIso q change a X).backward_forward))

theorem restore_compare :
    (restore q change a).thenMap (compare q change a) = Morphism.id (baseChangedTables q change a) :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq ((comparisonIso q change a X).forward_backward))

end Shapes

end NatCubical.Glue.Sections.SignatureNativeArityMotionTablesBaseChange
