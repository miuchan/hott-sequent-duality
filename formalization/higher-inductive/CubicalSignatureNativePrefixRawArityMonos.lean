import CubicalSignatureNativePrefixRecursiveFixedGuards
import CubicalSignatureNativePrefixVerticalPathTower
import CubicalSignatureNativePrefixProductBinderSections

namespace NatCubical.Glue.Sections.SignatureNativePrefixRawArityMonos

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (PreservesMonos Parameter)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePathInputExactness (Vertical verticalIndex)
open SignatureNativePrefixVerticalPathTower (verticalMove vertical_mono)
open SignatureNativePrefixRelativeMapSpaces (Product fst snd tensor)

universe u

noncomputable section

variable {A : Context.{u}}

def variableArity (A : Context.{u}) : Endofunctor A where
  obj := id
  map move := move
  map_id _ := rfl
  map_comp _ _ := rfl

theorem variable_mono : PreservesMonos (variableArity A) :=
  fun {_ _} _ mono => mono

def constantArity (fixed : Object A) : Endofunctor A where
  obj _ := fixed
  map _ := Move.id fixed
  map_id _ := rfl
  map_comp _ _ := rfl

theorem constant_mono (fixed : Object A) : PreservesMonos (constantArity fixed) :=
  fun {_ _} _ _ _ _ _ same => same

def compose (inside outside : Endofunctor A) : Endofunctor A where
  obj X := outside.obj (inside.obj X)
  map move := outside.map (inside.map move)
  map_id X := (congrArg (fun move => outside.map move) (inside.map_id X)).trans (outside.map_id (inside.obj X))
  map_comp f g := (congrArg (fun move => outside.map move) (inside.map_comp f g)).trans
    (outside.map_comp (inside.map f) (inside.map g))

theorem compose_mono {inside outside : Endofunctor A}
    (inner : PreservesMonos inside) (outer : PreservesMonos outside) : PreservesMonos (compose inside outside) :=
  fun {_ _} move mono => outer (inside.map move) (inner move mono)

/-- Whole vertical paths over a stationary actual index before any
    chosen Kan structure is installed. -/
def vertical : Endofunctor A where
  obj X := ⟨Vertical X.project, verticalIndex X.project⟩
  map f := ⟨verticalMove f, rfl⟩
  map_id _ := Subtype.ext (Map.equal_of_apply_eq fun _ => Subtype.ext rfl)
  map_comp _ _ := Subtype.ext (Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

theorem vertical_preserves : PreservesMonos (vertical (A := A)) :=
  fun {_ _} move mono => vertical_mono move mono

section Fixed

variable (body : Endofunctor A) (K : Context.{u})

/-- Accompany a raw slice input by an independent fixed external
    parameter, retaining the same result index. -/
def parameterArity : Endofunctor A where
  obj X := ⟨Product (body.obj X).total K, (fst _ _).thenMap (body.obj X).project⟩
  map f := ⟨tensor (body.map f).val (Map.identityMap K), congrArg (fst _ _).thenMap (body.map f).property⟩
  map_id X := Subtype.ext (Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun move : Move (body.obj X) (body.obj X) => move.val.apply point.1) (body.map_id X)) rfl)
  map_comp {X _ Z} f g := Subtype.ext (Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun move : Move (body.obj X) (body.obj Z) => move.val.apply point.1) (body.map_comp f g)) rfl)

theorem parameter_mono (bodyMono : PreservesMonos body) : PreservesMonos (parameterArity body K) := by
  intro X Y move mono d first next same
  exact Prod.ext (bodyMono move mono d (congrArg (fun point : (Product (body.obj Y).total K).At d => point.1) same))
    (congrArg (fun point : (Product (body.obj Y).total K).At d => point.2) same)

def parameter : Parameter (parameterArity body K) K where
  map _ := snd _ _
  natural _ := rfl

end Fixed

section Compatibility

/-- Actual natural compatibility in the fixed slice. -/
structure Comparison (left right : Endofunctor A) where
  value : ∀ X, Move (left.obj X) (right.obj X)
  natural : ∀ {X Y : Object A} (f : Move X Y),
    (value X).thenDo (right.map f) = (left.map f).thenDo (value Y)

variable {L R D : Endofunctor A} (left : Comparison L D) (right : Comparison R D)

private abbrev compatibleObject (X : Object A) : Object A :=
  ⟨(right.value X).val.pullback (left.value X).val,
    ((right.value X).val.pullbackProjection (left.value X).val).thenMap (L.obj X).project⟩

private def compared {X Y : Object A} (move : Move X Y) :
    Map (compatibleObject left right X).total (compatibleObject left right Y).total where
  apply point := ⟨((L.map move).val.apply point.val.1, (R.map move).val.apply point.val.2),
    ((congrArg (fun map => map.val.apply point.val.2) (right.natural move)).symm.trans
      ((congrArg (D.map move).val.apply point.property).trans
        (congrArg (fun map => map.val.apply point.val.1) (left.natural move))))⟩
  natural point sub := Subtype.ext (Prod.ext ((L.map move).val.natural point.val.1 sub)
    ((R.map move).val.natural point.val.2 sub))

/-- Evaluate the written compatibility as the actual pullback,
    retaining both original operands and the common result index. -/
def compatible : Endofunctor A where
  obj := compatibleObject left right
  map f := ⟨compared left right f,
    congrArg ((right.value _).val.pullbackProjection (left.value _).val).thenMap (L.map f).property⟩
  map_id X := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map : Move (L.obj X) (L.obj X) => map.val.apply point.val.1) (L.map_id X))
    (congrArg (fun map : Move (R.obj X) (R.obj X) => map.val.apply point.val.2) (R.map_id X))))
  map_comp {X _ Z} f g := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map : Move (L.obj X) (L.obj Z) => map.val.apply point.val.1) (L.map_comp f g))
    (congrArg (fun map : Move (R.obj X) (R.obj Z) => map.val.apply point.val.2) (R.map_comp f g))))

/-- Only the maps of the retained operands need be monic. The common
    comparison target need not preserve monos. -/
theorem compatible_mono (monoL : PreservesMonos L) (monoR : PreservesMonos R) :
    PreservesMonos (compatible left right) := by
  intro X Y move mono d first next same
  exact Subtype.ext (Prod.ext (monoL move mono d (congrArg (fun point => point.val.1) same))
    (monoR move mono d (congrArg (fun point => point.val.2) same)))

end Compatibility
section Tables

open SignatureNativeArityMotionTables (Tables mapTables)
open SignatureNativePrefixArityMonomorphisms (mapTables_mono)
open SignatureNativePrefixProductBinderSections (curryMap)

variable {Q K : Context.{u}} (q : Map Q K) (body : Endofunctor A) (slots : Parameter body Q)

private abbrev assigned (X : Object A) := Tables q (slots.map X)
private abbrev profile := Product A K
private abbrev observations := Tables q (snd A Q)

private def wantedValues : Map (q.pullback (snd A K)) (Product A Q) where
  apply point := (point.val.1.1, point.val.2)
  natural _ _ := rfl

/-- A requested result index and external parameter dictate the actual
    common index and slot at every generalized argument. -/
def expectedTable : Map (profile (A := A) (K := K)) (observations (A := A) q) :=
  curryMap q (snd A Q) (snd A K) (wantedValues (A := A) q) rfl

private def coordinates (X : Object A) : Map (body.obj X).total (Product A Q) where
  apply point := ((body.obj X).project.apply point, (slots.map X).apply point)
  natural point sub := Prod.ext ((body.obj X).project.natural point sub) ((slots.map X).natural point sub)

private abbrev actualTable (X : Object A) : Map (assigned q body slots X) (observations (A := A) q) :=
  mapTables q (coordinates body slots X) rfl

private abbrev moveTable {X Y : Object A} (move : Move X Y) :=
  mapTables q (body.map move).val (slots.natural move)

private theorem coordinates_read {X Y : Object A} (move : Move X Y) :
    (moveTable q body slots move).thenMap (actualTable q body slots Y) = actualTable q body slots X := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext ?_))
  intro e sub slot fits
  let value := point.2.apply sub slot fits
  exact Prod.ext (congrArg (fun map => map.apply value) (body.map move).property)
    (congrArg (fun map => map.apply value) (slots.natural move))

private abbrev tableObject (X : Object A) : Object A :=
  ⟨(actualTable q body slots X).pullback (expectedTable q),
    ((actualTable q body slots X).pullbackProjection (expectedTable q)).thenMap (fst A K)⟩

private def tableMove {X Y : Object A} (move : Move X Y) :
    Map (tableObject q body slots X).total (tableObject q body slots Y).total where
  apply point := ⟨(point.val.1, (moveTable q body slots move).apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) (coordinates_read q body slots move)).trans point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((moveTable q body slots move).natural point.val.2 sub))

/-- Dependently tabulate the actual fixed external slots, preserving
    the written result index at each generalized slot. -/
def table : Endofunctor A where
  obj := tableObject q body slots
  map move := ⟨tableMove q body slots move, rfl⟩
  map_id X := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro d point
    apply Subtype.ext
    refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext ?_)))
    intro e probe slot fits
    exact congrArg (fun move : Move (body.obj X) (body.obj X) => move.val.apply (point.val.2.2.apply probe slot fits))
      (body.map_id X)
  map_comp {X _ Z} f g := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro d point
    apply Subtype.ext
    refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext ?_)))
    intro e probe slot fits
    exact congrArg (fun move : Move (body.obj X) (body.obj Z) => move.val.apply (point.val.2.2.apply probe slot fits))
      (body.map_comp f g)

theorem table_mono (bodyMono : PreservesMonos body) : PreservesMonos (table q body slots) := by
  intro X Y move mono d first next same
  exact Subtype.ext (Prod.ext (congrArg (fun point => point.val.1) same)
    (mapTables_mono q (body.map move).val (slots.natural move) (bodyMono move mono) d
      (congrArg (fun point => point.val.2) same)))

/-- The outer external parameter of the table is fixed, so original
    signed guards on it have the Cartesian attachment square. -/
def tableParameter : Parameter (table q body slots) K where
  map X := ((actualTable q body slots X).pullbackProjection (expectedTable q)).thenMap (snd A K)
  natural _ := rfl

end Tables
section Products

variable {J : Type u} (part : J → Endofunctor A)

private abbrev productAt (X : Object A) (d : Nat) :=
  {pair : A.At d × (∀ j, ((part j).obj X).total.At d) //
    ∀ j, ((part j).obj X).project.apply (pair.2 j) = pair.1}

private def productTotal (X : Object A) : Context.{u} where
  At := productAt part X
  restrict point sub :=
    ⟨(A.restrict point.val.1 sub, fun j => ((part j).obj X).total.restrict (point.val.2 j) sub),
      fun j => (((part j).obj X).project.natural (point.val.2 j) sub).symm.trans
        (congrArg (fun p => A.restrict p sub) (point.property j))⟩
  identity point := Subtype.ext (Prod.ext (A.identity point.val.1)
    (funext fun j => ((part j).obj X).total.identity (point.val.2 j)))
  compose point first next := Subtype.ext (Prod.ext (A.compose point.val.1 first next)
    (funext fun j => ((part j).obj X).total.compose (point.val.2 j) first next))
  congruent point _ _ same := Subtype.ext (Prod.ext (A.congruent point.val.1 same)
    (funext fun j => ((part j).obj X).total.congruent (point.val.2 j) same))

private def productMove {X Y : Object A} (move : Move X Y) : Map (productTotal part X) (productTotal part Y) where
  apply point :=
    ⟨(point.val.1, fun j => ((part j).map move).val.apply (point.val.2 j)),
      fun j => (congrArg (fun map => map.apply (point.val.2 j)) ((part j).map move).property).trans (point.property j)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (funext fun j => ((part j).map move).val.natural (point.val.2 j) sub))

/-- Form products over the original result base. The same construction
    covers the empty product and every retained generalized coordinate. -/
def productArity : Endofunctor A where
  obj X := ⟨productTotal part X, ⟨fun point => point.val.1, fun _ _ => rfl⟩⟩
  map move := ⟨productMove part move, rfl⟩
  map_id X := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    (funext fun j => congrArg (fun move : Move ((part j).obj X) ((part j).obj X) => move.val.apply (point.val.2 j))
      ((part j).map_id X))))
  map_comp {X _ Z} first next := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    (funext fun j => congrArg (fun move : Move ((part j).obj X) ((part j).obj Z) => move.val.apply (point.val.2 j))
      ((part j).map_comp first next))))

theorem product_mono (inputs : ∀ j, PreservesMonos (part j)) : PreservesMonos (productArity part) := by
  intro X Y f mono d first next same
  exact Subtype.ext (Prod.ext (congrArg (fun point => point.val.1) same)
    (funext fun j => inputs j f mono d (congrArg (fun point => point.val.2 j) same)))

end Products

/-- The raw stationary-index path with an independent clock is the
    specific path input already used by the recursive tower. -/
theorem verticalClocks_exact (clock : Context.{u}) :
    parameterArity (vertical (A := A)) clock = SignatureNativePrefixVerticalPathTower.withClocks (A := A) clock :=
  rfl

end
end NatCubical.Glue.Sections.SignatureNativePrefixRawArityMonos
