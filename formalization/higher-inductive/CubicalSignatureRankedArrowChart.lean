import CubicalSignatureRankedArrowRestriction
import CubicalSignatureMarkedComma

namespace NatCubical.Glue.Sections.SignatureRankedArrowCalculus

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedCarrierReflection.MarkedComma (castArrow)

universe u v w x

private theorem cast_comp {C : SortCategory.{w,x}} {A B D A' B' D' : C.Obj}
    (a : A = A') (b : B = B') (c : D = D') (f : C.Hom A B) (g : C.Hom B D) :
    C.thenDo (castArrow a b f) (castArrow b c g) = castArrow a c (C.thenDo f g) := by
  cases a
  cases b
  cases c
  rfl

private theorem cast_twice {C : SortCategory.{w,x}} {A B A' B' A'' B'' : C.Obj}
    (a : A = A') (b : B = B') (c : A' = A'') (d : B' = B'') (f : C.Hom A B) :
    castArrow c d (castArrow a b f) = castArrow (a.trans c) (b.trans d) f := by
  cases a
  cases b
  cases c
  cases d
  rfl

private theorem cast_id {C : SortCategory.{w,x}} {A B : C.Obj} (a : A = B) : castArrow a a (C.id A) = C.id B := by
  cases a
  rfl

private theorem map_cast {C : SortCategory.{w,x}} (F : Functor C C) {A B A' B' : C.Obj}
    (a : A = A') (b : B = B') (f : C.Hom A B) :
    F.map (castArrow a b f) = castArrow (congrArg F.obj a) (congrArg F.obj b) (F.map f) := by
  cases a
  cases b
  rfl

private theorem constant_cast {C : SortCategory.{w,x}} (T : Cotensor C) {A B : C.Obj} (a : A = B) :
    T.constant B = castArrow a (congrArg T.power.obj a) (T.constant A) := by
  cases a
  rfl

private theorem diagonal_cast {C : SortCategory.{w,x}} (T : Cotensor C) {A B : C.Obj} (a : A = B) :
    T.diagonal B = castArrow (congrArg (fun point => T.power.obj (T.power.obj point)) a)
      (congrArg T.power.obj a) (T.diagonal A) := by
  cases a
  rfl

variable {S : SortCategory.{u,v}} {C : SortCategory.{w,x}} (view : Functor S C) (T : Cotensor C) (power : Functor S S)

/-- The finite cotensors of selected objects render by exact comparison
    equations, including the constant and diagonal arrows. -/
structure Chart where
  reads : ∀ X, T.power.obj (view.obj X) = view.obj (power.obj X)
  constant : ∀ X, S.Hom X (power.obj X)
  diagonal : ∀ X, S.Hom (power.obj (power.obj X)) (power.obj X)
  map_reads : ∀ {X Y} (arrow : S.Hom X Y),
    view.map (power.map arrow) = castArrow (reads X) (reads Y) (T.power.map (view.map arrow))
  constant_reads : ∀ X, view.map (constant X) = castArrow rfl (reads X) (T.constant (view.obj X))
  diagonal_reads : ∀ X, view.map (diagonal X) = castArrow
    ((congrArg T.power.obj (reads X)).trans (reads (power.obj X))) (reads X) (T.diagonal (view.obj X))

namespace Chart

variable {view T power} (chart : Chart view T power)

private abbrev twice (X : S.Obj) := (congrArg T.power.obj (chart.reads X)).trans (chart.reads (power.obj X))
private abbrev thrice (X : S.Obj) := (congrArg T.power.obj (twice chart X)).trans (chart.reads (power.obj (power.obj X)))

private theorem map_twice {X Y : S.Obj} (f : S.Hom X Y) :
    view.map (power.map (power.map f)) = castArrow (twice chart X) (twice chart Y) (T.power.map (T.power.map (view.map f))) := by
  rw [chart.map_reads (power.map f), chart.map_reads f, map_cast, cast_twice]

private theorem read_outer (X : S.Obj) : view.map (chart.constant (power.obj X)) =
    castArrow (chart.reads X) (twice chart X) (T.constant (T.power.obj (view.obj X))) := by
  rw [chart.constant_reads, constant_cast T (chart.reads X), cast_twice]

private theorem read_inner (X : S.Obj) : view.map (power.map (chart.constant X)) =
    castArrow (chart.reads X) (twice chart X) (T.power.map (T.constant (view.obj X))) := by
  rw [chart.map_reads, chart.constant_reads, map_cast, cast_twice]

private theorem read_map_diagonal (X : S.Obj) : view.map (power.map (chart.diagonal X)) =
    castArrow (thrice chart X) (twice chart X) (T.power.map (T.diagonal (view.obj X))) := by
  rw [chart.map_reads, chart.diagonal_reads, map_cast, cast_twice]

private theorem read_diagonal_power (X : S.Obj) : view.map (chart.diagonal (power.obj X)) =
    castArrow (thrice chart X) (twice chart X) (T.diagonal (T.power.obj (view.obj X))) := by
  rw [chart.diagonal_reads, diagonal_cast T (chart.reads X), cast_twice]

variable (reflects : ∀ {X Y : S.Obj}, Function.Injective (@view.map X Y))

/-- Transfer the strict cotensor algebra to the original category using
    faithfulness on whole named arrows and the rendered comparison equations. -/
def algebra : Cotensor S where
  power := power
  constant := chart.constant
  diagonal := chart.diagonal
  constant_natural {X Y} f := by
    apply reflects
    rw [view.map_comp, view.map_comp, chart.constant_reads X, chart.constant_reads Y, chart.map_reads]
    exact (cast_comp rfl rfl (chart.reads Y) (view.map f) (T.constant (view.obj Y))).trans
      ((congrArg (castArrow rfl (chart.reads Y)) (T.constant_natural (view.map f))).trans
        (cast_comp rfl (chart.reads X) (chart.reads Y) _ _).symm)
  diagonal_natural {X Y} f := by
    apply reflects
    rw [view.map_comp, view.map_comp, chart.diagonal_reads X, chart.diagonal_reads Y, map_twice chart f, chart.map_reads f]
    exact (cast_comp (twice chart X) (chart.reads X) (chart.reads Y) _ _).trans
      ((congrArg (castArrow (twice chart X) (chart.reads Y)) (T.diagonal_natural (view.map f))).trans
        (cast_comp (twice chart X) (twice chart Y) (chart.reads Y) _ _).symm)
  outer_unit X := by
    apply reflects
    rw [view.map_comp, read_outer, chart.diagonal_reads, view.map_id, cast_comp, T.outer_unit, cast_id]
  inner_unit X := by
    apply reflects
    rw [view.map_comp, read_inner, chart.diagonal_reads, view.map_id, cast_comp, T.inner_unit, cast_id]
  diagonal_assoc X := by
    apply reflects
    rw [view.map_comp, view.map_comp, read_map_diagonal, read_diagonal_power, chart.diagonal_reads, cast_comp, cast_comp, T.diagonal_assoc]


end Chart

/-- An exact rendered component transfers cubical substitutions to the
    chosen named cotensors once both charts are fixed. -/
structure RestrictionChart
    {view : Functor S C} {T U : Cotensor C} {firstPower nextPower : Functor S S}
    (first : Chart view T firstPower) (next : Chart view U nextPower) (σ : Restriction T U) where
  component : ∀ X, S.Hom (firstPower.obj X) (nextPower.obj X)
  reads : ∀ X, view.map (component X) = castArrow (first.reads X) (next.reads X) (σ.component (view.obj X))

namespace RestrictionChart

variable {view : Functor S C} {T U : Cotensor C} {firstPower nextPower : Functor S S}
  {first : Chart view T firstPower} {next : Chart view U nextPower} {σ : Restriction T U}
  (chart : RestrictionChart first next σ)

private theorem component_cast {A B : C.Obj} (eq : A = B) :
    σ.component B = castArrow (congrArg T.power.obj eq) (congrArg U.power.obj eq) (σ.component A) := by
  cases eq
  rfl

private abbrev across (X : S.Obj) := (congrArg U.power.obj (first.reads X)).trans (next.reads (firstPower.obj X))

private theorem reads_at_power (X : S.Obj) : view.map (chart.component (firstPower.obj X)) =
    castArrow (Chart.twice first X) (across (first := first) (next := next) X)
      (σ.component (T.power.obj (view.obj X))) := by
  rw [chart.reads, component_cast (σ := σ) (first.reads X), cast_twice]

private theorem reads_under_power (X : S.Obj) : view.map (nextPower.map (chart.component X)) =
    castArrow (across (first := first) (next := next) X) (Chart.twice next X) (U.power.map (σ.component (view.obj X))) := by
  rw [next.map_reads, chart.reads, map_cast, cast_twice]

variable (reflects : ∀ {X Y : S.Obj}, Function.Injective (@view.map X Y))

/-- The compatibility with both units and diagonals lifts before
    localization, by reflection of whole strict arrows. -/
def substitution : Restriction (first.algebra (@reflects)) (next.algebra (@reflects)) where
  component := chart.component
  natural {X Y} f := by
    apply reflects
    change view.map (S.thenDo (firstPower.map f) (chart.component Y)) =
      view.map (S.thenDo (chart.component X) (nextPower.map f))
    rw [view.map_comp, view.map_comp, first.map_reads, next.map_reads, chart.reads X, chart.reads Y,
      cast_comp, cast_comp, σ.natural]
  constant X := by
    apply reflects
    change view.map (S.thenDo (first.constant X) (chart.component X)) = view.map (next.constant X)
    rw [view.map_comp, first.constant_reads, next.constant_reads, chart.reads, cast_comp, σ.constant]
  diagonal X := by
    apply reflects
    change view.map (S.thenDo (first.diagonal X) (chart.component X)) =
      view.map (S.thenDo (chart.component (firstPower.obj X))
        (S.thenDo (nextPower.map (chart.component X)) (next.diagonal X)))
    rw [view.map_comp, view.map_comp, view.map_comp, first.diagonal_reads, next.diagonal_reads,
      chart.reads, reads_at_power, reads_under_power, cast_comp, cast_comp, cast_comp, σ.diagonal]

end RestrictionChart
end NatCubical.Glue.Sections.SignatureRankedArrowCalculus
