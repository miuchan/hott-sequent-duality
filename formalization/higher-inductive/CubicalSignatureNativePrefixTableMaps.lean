import CubicalSignatureNativePrefixTables
import CubicalSignatureNativePrefixTableUniformity

namespace NatCubical.Glue.Sections.SignatureNativePrefixTableMaps

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixTables (tabulate tabulateParameter readSlot)
open SignatureNativeArityMotionTables (Tables mapTables mapTables_id mapTables_comp mapTables_evaluate)
open SignatureNativePrefixTableUniformity (tableUniform)
open NatCubical.DependentVectors (pathArgument)
open DependentProduct (Section evaluate)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B K Q : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (q : Map Q K) {A D T : Shape P}
  (a : Morphism A (external P Q)) (b : Morphism D (external P Q))
  (move : Morphism A D) (over : move.thenMap b = a)

include over in
private theorem overAt (X : C.Obj) : (move.map X).thenMap (b.map X) = a.map X :=
  congrArg (fun (arrow : Morphism A (external P Q)) => arrow.map X) over

/-- Map each original table entry by the supplied evaluated morphism,
    retaining the same external slot in every generalized probe. -/
def map : Morphism (tabulate q a) (tabulate q b) where
  map X := mapTables q (move.map X) (overAt a b move over X)
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d table
    refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
    intro e sub slot named
    exact congrArg (fun arrow => arrow.apply (table.2.apply sub slot named)) (move.natural f)
  preserves {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d table
    refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
    intro e sub slot named
    let X := (P f).apex
    let entry := table.2.apply (CubeSub.weaken.thenDo sub) slot
      (named.trans (K.compose table.1 CubeSub.weaken sub))
    let clock := pathArgument (sub 0)
    change (D.space Y).restrict ((D.motion f).apply ((move.map X).apply entry)) clock =
      (move.map Y).apply ((A.space Y).restrict ((A.motion f).apply entry) clock)
    exact (congrArg (fun cube => (D.space Y).restrict cube clock)
      (congrArg (fun arrow => arrow.apply entry) (move.preserves f))).trans
        ((move.map Y).natural ((A.motion f).apply entry) clock)

theorem map_eq (X : C.Obj) :
    (map q a b move over).map X = mapTables q (move.map X) (overAt a b move over X) := rfl

theorem map_parameter :
    (map q a b move over).thenMap (tabulateParameter q b) = tabulateParameter q a :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem map_apply (X : C.Obj) {d e : Nat} (table : (Tables q (a.map X)).At d)
    (sub : CubeSub d e) (slot : Q.At e) (named : q.apply slot = K.restrict table.1 sub) :
    (((map q a b move over).map X).apply table).2.apply sub slot named =
      (move.map X).apply (table.2.apply sub slot named) := rfl

/-- The underlying table map keeps the original uniform marking,
    using the verified generalized-slot lifts at every model. -/
def uniform (X : C.Obj) {cof : Cofibrations}
    (chosen : UniformFillers (over := move.map X) cof) :
    UniformFillers (over := (map q a b move over).map X) cof :=
  tableUniform q (move.map X) (overAt a b move over X) chosen

theorem id_over : (Morphism.id A).thenMap a = a :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem map_id : map q a a (Morphism.id A) (id_over a) = Morphism.id (tabulate q a) :=
  Morphism.ext (funext fun X => mapTables_id q (a := a.map X))

variable (c : Morphism T (external P Q)) (next : Morphism D T) (nextOver : next.thenMap c = b)

include over nextOver in
theorem then_over : (move.thenMap next).thenMap c = a :=
  (congrArg move.thenMap nextOver).trans over

theorem map_then :
    map q a c (move.thenMap next) (then_over a b move over c next nextOver) =
      (map q a b move over).thenMap (map q b c next nextOver) :=
  Morphism.ext (funext fun X => mapTables_comp q (move.map X) (overAt a b move over X)
    (next.map X) (overAt b c next nextOver X) (overAt a c (move.thenMap next) (then_over a b move over c next nextOver) X))

section Read

variable {V : Shape P} (table : Morphism V (tabulate q a)) (slot : Morphism V (external P Q))
  (named : ∀ X, (slot.map X).thenMap q = (table.map X).thenMap (SignatureNativeArityMotionTables.parameter q))

include named in
theorem mapped_slot (X : C.Obj) :
    (slot.map X).thenMap q =
      ((table.thenMap (map q a b move over)).map X).thenMap (SignatureNativeArityMotionTables.parameter q) :=
  named X

/-- Evaluation at an actual slot commutes strictly with tabulation of the
    map, as a morphism preserving the complete model trajectory. -/
theorem readSlot_map :
    readSlot q b (table.thenMap (map q a b move over)) slot (mapped_slot q a b move over table slot named) =
      (readSlot q a table slot named).thenMap move := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact mapTables_evaluate q (move.map X) (overAt a b move over X) ((table.map X).apply point)
    ((slot.map X).apply point) (congrArg (fun arrow => arrow.apply point) (named X))

end Read

end
end NatCubical.Glue.Sections.SignatureNativePrefixTableMaps
