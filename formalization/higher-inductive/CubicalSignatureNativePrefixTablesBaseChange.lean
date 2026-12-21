import CubicalSignatureNativeArityMotionTablesBaseChange
import CubicalSignatureNativePrefixTables
import CubicalSignatureNativePrefixArityLimits

namespace NatCubical.Glue.Sections.SignatureNativePrefixTablesBaseChange

open BoundSides (CubeSub)
open DependentProduct (Section)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixArityLimits (pullback left right lift)
open SignatureNativePrefixTables (tabulate tabulateParameter readSlot)
open SignatureNativeArityMotionTables (parameter)
open NatCubical.DependentVectors (pathArgument)

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureNativeArityMotionTablesBaseChange (slots slotBase oldSlot oldValue forget forget_reads liftSlot tablesIso forget_parameter)

universe u x y

noncomputable section

variable {B K K' Q : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : RoofLocalization.Functor C (SignatureNativeDependentSorts.category B)}
  {P : Paths carrier} {S : Shape P}

/-- A map of fixed external shapes preserves the constant trajectory. -/
def externalMap (map : Map K' K) : Morphism (external P K') (external P K) where
  map _ := map
  natural _ := rfl
  preserves _ := Map.equal_of_apply_eq fun point => map.natural point CubeSub.weaken

variable (q : Map Q K) (change : Map K' K) (a : Morphism S (external P Q))

private abbrev forgetSlot := externalMap (P := P) (oldSlot q change)

/-- The moving shape pulled back to the actual new external slots. -/
def reindexShape : Shape P := pullback (forgetSlot q change) a

def reindexCoordinate : Morphism (reindexShape q change a) (external P (slots q change)) :=
  left (forgetSlot q change) a

def reindexedTables : Shape P := tabulate (slotBase q change) (reindexCoordinate q change a)

def baseChangedTables : Shape P := pullback (externalMap (P := P) change) (tabulateParameter q a)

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
    have earlier := forget_reads q change (a.map (P f).apex) entry originalProbe s originalNamed
    have later := forget_reads q change (a.map Y) next probe s after
    let specialize (value : (S.space (P f).apex).At e) :=
      (S.space Y).restrict ((S.motion f).apply value) (pathArgument (probe 0))
    exact (congrArg specialize earlier).trans
      ((congrArg (fun value => specialize ((oldValue q change (a.map (P f).apex)).apply value))
        (entry.2.apply_arg_eq originalProbe lifted atMoved rfl).symm).trans later.symm)

abbrev reindexedParameter := tabulateParameter (slotBase q change) (reindexCoordinate q change a)
private abbrev oldParameter := tabulateParameter q a

/-- The comparison is a genuine morphism to the shape pullback,
    with the entire motion of both projections. -/
def compare : Morphism (reindexedTables q change a) (baseChangedTables q change a) :=
  lift (externalMap change) (oldParameter q a) (reindexedParameter q change a) (forgetTables q change a)
    (fun X => (forget_parameter q change (a.map X)).symm)

theorem compare_exact (X : C.Obj) :
    (compare q change a).map X = (tablesIso q change (a.map X)).forward :=
  Map.equal_of_apply_eq fun _ => rfl

theorem compare_parameter (X : C.Obj) :
    ((compare q change a).map X).thenMap ((left (externalMap change) (oldParameter q a)).map X) =
      (reindexedParameter q change a).map X :=
  Map.equal_of_apply_eq fun _ => rfl

theorem compare_forget (X : C.Obj) :
    ((compare q change a).map X).thenMap ((right (externalMap change) (oldParameter q a)).map X) =
      (forgetTables q change a).map X :=
  Map.equal_of_apply_eq fun _ => rfl

private theorem old_named {X : C.Obj} {d e : Nat} (entry : ((reindexedTables q change a).space X).At d)
    (probe : CubeSub d e) (slot : (slots q change).At e)
    (named : (slotBase q change).apply slot = K'.restrict entry.1 probe) :
    q.apply ((oldSlot q change).apply slot) = K.restrict (change.apply entry.1) probe :=
  slot.property.trans ((congrArg change.apply named).trans (change.natural entry.1 probe).symm)

/-- The original generalized operand reads the exact supplied slot at the
    new parameter, including slots given by an arbitrary incoming cube. -/
theorem compare_reads {X : C.Obj} {d e : Nat} (entry : ((reindexedTables q change a).space X).At d)
    (probe : CubeSub d e) (slot : (slots q change).At e)
    (named : (slotBase q change).apply slot = K'.restrict entry.1 probe) :
    (((compare q change a).map X).apply entry).val.2.2.apply probe ((oldSlot q change).apply slot)
      (old_named q change a entry probe slot named) =
      (oldValue q change (a.map X)).apply (entry.2.apply probe slot named) := by
  let found := old_named q change a entry probe slot named
  let canonical := liftSlot q change entry.1 probe ((oldSlot q change).apply slot) found
  have slots_agree : canonical = slot := Subtype.ext (Prod.ext named.symm rfl)
  exact (forget_reads q change (a.map X) entry probe ((oldSlot q change).apply slot) found).trans
    (congrArg (oldValue q change (a.map X)).apply (entry.2.apply_arg_eq probe slots_agree rfl named))

/-- The whole-motion comparison is the forward leg of each actual
    presheaf base-change isomorphism. -/
def comparisonIso (X : C.Obj) :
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

private theorem forward_injective {X : C.Obj} {d : Nat}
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
    let old := (comparisonIso q change a (P f).apex).backward.apply entry
    let moved := ((baseChangedTables q change a).motion f).apply entry
    exact (congrArg (fun value => value.apply old) ((compare q change a).preserves f)).symm.trans
      ((congrArg ((baseChangedTables q change a).motion f).apply
        ((comparisonIso q change a (P f).apex).forward_backward entry)).trans
          ((comparisonIso q change a Y).forward_backward moved).symm)

theorem compare_restore :
    (compare q change a).thenMap (restore q change a) = Morphism.id (reindexedTables q change a) :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq ((comparisonIso q change a X).backward_forward))

theorem restore_compare :
    (restore q change a).thenMap (compare q change a) = Morphism.id (baseChangedTables q change a) :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq ((comparisonIso q change a X).forward_backward))
section Slots

variable {T : Shape P} (table : Morphism T (reindexedTables q change a))
  (slot : Morphism T (external P (slots q change)))

def originalTable : Morphism T (tabulate q a) := table.thenMap (forgetTables q change a)

def originalSlot : Morphism T (external P Q) := slot.thenMap (forgetSlot q change)

variable (fits : ∀ X, (slot.map X).thenMap (slotBase q change) = (table.map X).thenMap (parameter (slotBase q change)))

include fits in
theorem originalSlot_fits (X : C.Obj) :
    ((originalSlot q change slot).map X).thenMap q = ((originalTable q change a table).map X).thenMap (parameter q) :=
  Map.equal_of_apply_eq fun point =>
    ((slot.map X).apply point).property.trans
      (congrArg change.apply (congrArg (fun value => value.apply point) (fits X)))

/-- Reading a checked slot expression and projecting to the original
    arity commute on the entire native motion. -/
theorem readSlot_compares :
    (readSlot (slotBase q change) (reindexCoordinate q change a) table slot fits).thenMap (right (forgetSlot q change) a) =
      readSlot q a (originalTable q change a table) (originalSlot q change slot)
        (originalSlot_fits q change a table slot fits) :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    let entry := (table.map X).apply point
    let chosen := (slot.map X).apply point
    let proofAt := congrArg (fun value => value.apply point) (fits X)
    (compare_reads q change a entry CubeSub.identity chosen
      (proofAt.trans (K'.identity entry.1).symm)).symm)

end Slots


end
end NatCubical.Glue.Sections.SignatureNativePrefixTablesBaseChange
