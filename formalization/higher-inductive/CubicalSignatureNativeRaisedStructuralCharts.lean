import CubicalSignatureNativeRaisedTableSupport

namespace NatCubical.Glue.Sections.SignatureNativeRaisedStructuralCharts

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (raiseObject raiseMove)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRawArityMonos (variableArity constantArity vertical compose parameterArity productArity)

universe u

noncomputable section

variable {A : Context.{u}}

/-- The actual functors agree over every original carrier and along
every original strict slice morphism after lifting its cubes. -/
structure Chart (F : Endofunctor A) (G : Endofunctor (raised A)) where
  name : ∀ X, Move (raiseObject (F.obj X)) (G.obj (raiseObject X))
  read : ∀ X, Move (G.obj (raiseObject X)) (raiseObject (F.obj X))
  name_read : ∀ X, (name X).thenDo (read X) = Move.id _
  read_name : ∀ X, (read X).thenDo (name X) = Move.id _
  natural : ∀ {X Y} (f : Move X Y),
    (name X).thenDo (G.map (raiseMove f)) = (raiseMove (F.map f)).thenDo (name Y)

namespace Chart

variable {F : Endofunctor A} {G : Endofunctor (raised A)} (chart : Chart F G)

theorem name_read_at (X : Object A) {d : Nat} (point : (raiseObject (F.obj X)).total.At d) :
    (chart.read X).val.apply ((chart.name X).val.apply point) = point :=
  congrArg (fun move => move.val.apply point) (chart.name_read X)

theorem read_name_at (X : Object A) {d : Nat} (point : (G.obj (raiseObject X)).total.At d) :
    (chart.name X).val.apply ((chart.read X).val.apply point) = point :=
  congrArg (fun move => move.val.apply point) (chart.read_name X)

theorem natural_at {X Y : Object A} (f : Move X Y) {d : Nat} (point : (raiseObject (F.obj X)).total.At d) :
    (G.map (raiseMove f)).val.apply ((chart.name X).val.apply point) =
      (chart.name Y).val.apply ((raiseMove (F.map f)).val.apply point) :=
  congrArg (fun move => move.val.apply point) (chart.natural f)

end Chart

def carrier (A : Context.{u}) : Chart (variableArity A) (variableArity (raised A)) where
  name X := Move.id (raiseObject X)
  read X := Move.id (raiseObject X)
  name_read _ := rfl
  read_name _ := rfl
  natural _ := rfl

def fixed (value : Object A) : Chart (constantArity value) (constantArity (raiseObject value)) where
  name _ := Move.id (raiseObject value)
  read _ := Move.id (raiseObject value)
  name_read _ := rfl
  read_name _ := rfl
  natural _ := rfl

/-- A vertical path retains the original index coordinate and the
original whole generalized line, including all restrictions. -/
def path (A : Context.{u}) : Chart (vertical (A := A)) (vertical (A := raised A)) where
  name _ := ⟨⟨fun point => ⟨(⟨point.down.val.1⟩, ⟨point.down.val.2⟩), congrArg ULift.up point.down.property⟩,
    fun _ _ => rfl⟩, rfl⟩
  read _ := ⟨⟨fun point => ⟨⟨(point.val.1.down, point.val.2.down), congrArg ULift.down point.property⟩⟩,
    fun _ _ => rfl⟩, rfl⟩
  name_read _ := rfl
  read_name _ := rfl
  natural _ := rfl

section ProductParameter

variable {F : Endofunctor A} {G : Endofunctor (raised A)} (chart : Chart F G) (K : Context.{u})

/-- The old varying argument and the fixed external argument are
lifted separately, without replacing the latter by any new domain. -/
def parameterChart : Chart (parameterArity F K) (parameterArity G (raised K)) where
  name X := ⟨⟨fun point => ((chart.name X).val.apply ⟨point.down.1⟩, ⟨point.down.2⟩),
    fun point sub => Prod.ext ((chart.name X).val.natural ⟨point.down.1⟩ sub) rfl⟩,
    Map.equal_of_apply_eq fun point => congrArg (fun m => m.apply ⟨point.down.1⟩) (chart.name X).property⟩
  read X := ⟨⟨fun point => ⟨((chart.read X).val.apply point.1).down, point.2.down⟩,
    fun point sub => congrArg ULift.up (Prod.ext (congrArg ULift.down ((chart.read X).val.natural point.1 sub)) rfl)⟩,
    Map.equal_of_apply_eq fun point => congrArg (fun m => m.apply point.1) (chart.read X).property⟩
  name_read X := Subtype.ext (Map.equal_of_apply_eq fun point =>
    congrArg ULift.up (Prod.ext (congrArg ULift.down (chart.name_read_at X ⟨point.down.1⟩)) rfl))
  read_name X := Subtype.ext (Map.equal_of_apply_eq fun point => Prod.ext (chart.read_name_at X point.1) rfl)
  natural f := Subtype.ext (Map.equal_of_apply_eq fun point => Prod.ext (chart.natural_at f ⟨point.down.1⟩) rfl)

end ProductParameter

section Composition

variable {F H : Endofunctor A} {G J : Endofunctor (raised A)} (inner : Chart F G) (outer : Chart H J)

/-- The outer operation is evaluated at the actual inner result. The
chart commutes also with maps on that entire inner result. -/
def composeChart : Chart (compose F H) (compose G J) where
  name X := (outer.name (F.obj X)).thenDo (J.map (inner.name X))
  read X := (J.map (inner.read X)).thenDo (outer.read (F.obj X))
  name_read X := by
    change ((outer.name (F.obj X)).thenDo ((J.map (inner.name X)).thenDo (J.map (inner.read X)))).thenDo
      (outer.read (F.obj X)) = _
    rw [← J.map_comp, inner.name_read, J.map_id]
    exact outer.name_read _
  read_name X := by
    change ((J.map (inner.read X)).thenDo ((outer.read (F.obj X)).thenDo (outer.name (F.obj X)))).thenDo
      (J.map (inner.name X)) = _
    rw [outer.read_name]
    change (J.map (inner.read X)).thenDo (J.map (inner.name X)) = _
    rw [← J.map_comp, inner.read_name, J.map_id]
    rfl
  natural {X Y} f := by
    change (outer.name (F.obj X)).thenDo ((J.map (inner.name X)).thenDo (J.map (G.map (raiseMove f)))) =
      ((raiseMove (H.map (F.map f))).thenDo (outer.name (F.obj Y))).thenDo (J.map (inner.name Y))
    rw [← J.map_comp, inner.natural, J.map_comp]
    change ((outer.name (F.obj X)).thenDo (J.map (raiseMove (F.map f)))).thenDo (J.map (inner.name Y)) = _
    rw [outer.natural]

end Composition

section Products

variable {I : Type u} {F : I → Endofunctor A} {G : I → Endofunctor (raised A)}
  (parts : ∀ i, Chart (F i) (G i))

abbrev RaisedIndex (I : Type u) := ULift.{u+1,u} I
abbrev raisedParts := fun i : RaisedIndex I => G i.down

/-- Every original product position has the same lifted argument and
the same result index. The label lift adds no new position. -/
def productChart : Chart (productArity F) (productArity (raisedParts (G := G))) where
  name X := ⟨⟨fun point => ⟨(⟨point.down.val.1⟩,
    fun i => ((parts i.down).name X).val.apply ⟨point.down.val.2 i.down⟩),
    fun i => (congrArg (fun m => m.apply ⟨point.down.val.2 i.down⟩) ((parts i.down).name X).property).trans
      (congrArg ULift.up (point.down.property i.down))⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (funext fun i => ((parts i.down).name X).val.natural ⟨point.down.val.2 i.down⟩ sub))⟩, rfl⟩
  read X := ⟨⟨fun point => ⟨⟨(point.val.1.down,
    fun i => (((parts i).read X).val.apply (point.val.2 ⟨i⟩)).down),
    fun i => (congrArg ULift.down (congrArg (fun m => m.apply (point.val.2 ⟨i⟩)) ((parts i).read X).property)).trans
      (congrArg ULift.down (point.property ⟨i⟩))⟩⟩,
    fun point sub => congrArg ULift.up (Subtype.ext (Prod.ext rfl (funext fun i =>
      congrArg ULift.down (((parts i).read X).val.natural (point.val.2 ⟨i⟩) sub))))⟩, rfl⟩
  name_read X := Subtype.ext (Map.equal_of_apply_eq fun point =>
    congrArg ULift.up (Subtype.ext (Prod.ext rfl (funext fun i =>
      congrArg ULift.down ((parts i).name_read_at X ⟨point.down.val.2 i⟩)))))
  read_name X := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Subtype.ext (Prod.ext rfl (funext fun i => (parts i.down).read_name_at X (point.val.2 i))))
  natural f := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Subtype.ext (Prod.ext rfl (funext fun i => (parts i.down).natural_at f ⟨point.down.val.2 i.down⟩)))

end Products
end
end NatCubical.Glue.Sections.SignatureNativeRaisedStructuralCharts
