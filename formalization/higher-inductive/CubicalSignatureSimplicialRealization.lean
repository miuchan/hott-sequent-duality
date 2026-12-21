import CubicalSignatureGuardedHomotopyZigzags
import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureGuardedCarrierReflection

namespace NatCubical.Glue.Sections.SignatureSimplicialRealization

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedHomotopyZigzags (SimplicialZigzag)
open RoofNerves
open Nerve (OrdinalMap constantTime)
open SignatureCocycleNerveInitiality (Contraction)
open GuardedCarrierReflection (composeInverse)

universe u v w

structure Simplicial where
  grade : Nat → Type u
  restrict : ∀ {m n}, OrdinalMap m n → grade n → grade m
  ident : ∀ {n} (x : grade n), restrict (OrdinalMap.identity n) x = x
  comp : ∀ {l m n} (a : OrdinalMap l m) (b : OrdinalMap m n) (x : grade n),
    restrict a (restrict b x) = restrict (a.comp b) x

namespace Simplicial

structure Map (X Y : Simplicial.{u}) where
  apply : ∀ {n}, X.grade n → Y.grade n
  natural : ∀ {m n} (a : OrdinalMap m n) (x : X.grade n),
    apply (X.restrict a x) = Y.restrict a (apply x)

namespace Map

variable {X Y Z : Simplicial.{u}}

def identity (X : Simplicial.{u}) : Map X X := ⟨id, fun _ _ => rfl⟩

def thenMap (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨g.apply ∘ f.apply, fun a x => (congrArg g.apply (f.natural a x)).trans (g.natural a (f.apply x))⟩

theorem ext {f g : Map X Y} (same : ∀ {n} (x : X.grade n), f.apply x = g.apply x) : f = g := by
  cases f with
  | mk f _ =>
    cases g with
    | mk g _ =>
      have eq : @f = @g := funext fun _ => funext same
      cases eq
      rfl

end Map

abbrev category : SortCategory.{u+1,u} where
  Obj := Simplicial
  Hom := Map
  id := Map.identity
  thenDo := Map.thenMap
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

def constant (T : Type u) : Simplicial.{u} := ⟨fun _ => T, fun _ => id, fun _ => rfl, fun _ _ _ => rfl⟩

def sum {I : Type u} (X : I → Simplicial.{u}) : Simplicial.{u} where
  grade n := Σ i, (X i).grade n
  restrict a x := ⟨x.1, (X x.1).restrict a x.2⟩
  ident x := congrArg (Sigma.mk x.1) ((X x.1).ident x.2)
  comp a b x := congrArg (Sigma.mk x.1) ((X x.1).comp a b x.2)

def sumMap {I : Type u} {X Y : I → Simplicial.{u}} (f : ∀ i, Map (X i) (Y i)) : Map (sum X) (sum Y) where
  apply x := ⟨x.1, (f x.1).apply x.2⟩
  natural a x := congrArg (Sigma.mk x.1) ((f x.1).natural a x.2)

abbrev Point : Simplicial.{u} := constant (PUnit.{u+1})

def point (X : Simplicial.{u}) : Map X Point := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

def sumIndex {I : Type u} (X : I → Simplicial.{u}) : Map (sum X) (constant I) := ⟨Sigma.fst, fun _ _ => rfl⟩

def indexPoint (I : Type u) : Map (constant I) (sum (fun _ : I => (Point : Simplicial.{u}))) :=
  ⟨fun i => ⟨i, PUnit.unit⟩, fun _ _ => rfl⟩

def nerve (D : SortCategory.{u,u}) : Simplicial.{u} :=
  ⟨Nerve.Simplex D, fun a x => Nerve.restrict x a, Nerve.restrict_id, fun a b x => Nerve.restrict_comp x b a⟩

def nerveMap {D E : SortCategory.{u,u}} (f : Functor D E) : Map (nerve D) (nerve E) :=
  ⟨Nerve.map f, fun a x => Nerve.map_restrict f x a⟩

def vertex {D : SortCategory.{u,u}} (center : D.Obj) : Map Point (nerve D) :=
  ⟨fun _ => SignatureCocycleNerveInitiality.constant (Nerve.ordinal _) D center, fun _ _ => rfl⟩

def nerves : Functor
    ({ Obj := SortCategory.{u,u}, Hom := Functor, id := Nerve.identity, thenDo := Functor.comp,
       id_then := fun _ => rfl, then_id := fun _ => rfl, assoc := fun _ _ _ => rfl } : SortCategory.{u+1,u})
    category.{u} where
  obj := nerve
  map := nerveMap
  map_id _ := rfl
  map_comp _ _ := rfl

structure Homotopy {X Y : Simplicial.{u}} (f g : Map X Y) where
  value : ∀ {n}, X.grade n → OrdinalMap n 1 → Y.grade n
  zero : ∀ {n} (x : X.grade n), value x (constantTime n false) = f.apply x
  one : ∀ {n} (x : X.grade n), value x (constantTime n true) = g.apply x
  natural : ∀ {m n} (a : OrdinalMap m n) (x : X.grade n) (time : OrdinalMap n 1),
    value (X.restrict a x) (a.comp time) = Y.restrict a (value x time)

def nerveHomotopy {D E : SortCategory.{u,u}} {f g : Functor D E} (h : Nerve.SimplicialHomotopy f g) :
    Homotopy (nerveMap f) (nerveMap g) :=
  ⟨h.value, h.atZero, h.atOne, fun a x t => h.natural x t a⟩

end Simplicial

/-- The outer ordinal acts by strict maps of simplicial sets. -/
structure Bisimplicial where
  row : Nat → Simplicial.{u}
  restrict : ∀ {m n}, OrdinalMap m n → Simplicial.Map (row n) (row m)
  ident : ∀ n, restrict (OrdinalMap.identity n) = Simplicial.Map.identity (row n)
  comp : ∀ {l m n} (a : OrdinalMap l m) (b : OrdinalMap m n),
    (restrict b).thenMap (restrict a) = restrict (a.comp b)

namespace Bisimplicial

structure Map (X Y : Bisimplicial.{u}) where
  row : ∀ n, Simplicial.Map (X.row n) (Y.row n)
  natural : ∀ {m n} (a : OrdinalMap m n),
    (X.restrict a).thenMap (row m) = (row n).thenMap (Y.restrict a)

def col (X : Bisimplicial.{u}) (n : Nat) : Simplicial.{u} where
  grade m := (X.row m).grade n
  restrict a := (X.restrict a).apply
  ident x := congrArg (fun f : Simplicial.Map _ _ => f.apply x) (X.ident _)
  comp a b x := congrArg (fun f : Simplicial.Map _ _ => f.apply x) (X.comp a b)

def Map.col {X Y : Bisimplicial.{u}} (f : Map X Y) (degree : Nat) : Simplicial.Map (X.col degree) (Y.col degree) where
  apply x := (f.row _).apply x
  natural {m n} a x := congrArg (fun g : Simplicial.Map (X.row n) (Y.row m) => g.apply (n := degree) x) (f.natural a)

def diagonal (X : Bisimplicial.{u}) : Simplicial.{u} where
  grade n := (X.row n).grade n
  restrict a x := (X.row _).restrict a ((X.restrict a).apply x)
  ident x := (congrArg (fun f : Simplicial.Map _ _ => (X.row _).restrict (OrdinalMap.identity _) (f.apply x))
    (X.ident _)).trans ((X.row _).ident x)
  comp a b x := by
    change (X.row _).restrict a ((X.restrict a).apply ((X.row _).restrict b ((X.restrict b).apply x))) = _
    rw [(X.restrict a).natural, (X.row _).comp]
    exact congrArg (fun f : Simplicial.Map _ _ => (X.row _).restrict (a.comp b) (f.apply x)) (X.comp a b)

def Map.diagonal {X Y : Bisimplicial.{u}} (f : Map X Y) : Simplicial.Map X.diagonal Y.diagonal where
  apply x := (f.row _).apply x
  natural {m n} a x := ((f.row m).natural a ((X.restrict a).apply x)).trans
    (congrArg (fun g : Simplicial.Map (X.row n) (Y.row m) => (Y.row m).restrict a (g.apply (n := n) x)) (f.natural a))

def outer (X : Simplicial.{u}) : Bisimplicial.{u} where
  row n := Simplicial.constant (X.grade n)
  restrict a := ⟨X.restrict a, fun _ _ => rfl⟩
  ident _ := Simplicial.Map.ext X.ident
  comp a b := Simplicial.Map.ext (X.comp a b)

def inner (X : Simplicial.{u}) : Bisimplicial.{u} where
  row _ := X
  restrict _ := Simplicial.Map.identity X
  ident _ := rfl
  comp _ _ := rfl

end Bisimplicial

/-- Properties of realization needed here. The diagonal clauses state
    the levelwise realization lemma in the two indexing directions. -/
structure Realization (T : SortCategory.{v,w}) where
  functor : Functor Simplicial.category.{u} T
  homotopy : ∀ {X Y : Simplicial.{u}} {f g : Simplicial.Map X Y},
    Simplicial.Homotopy f g → functor.map f = functor.map g
  rows : ∀ {X Y : Bisimplicial.{u}} (f : Bisimplicial.Map X Y),
    (∀ n, Inverse (functor.map (f.row n))) → Inverse (functor.map f.diagonal)
  columns : ∀ {X Y : Bisimplicial.{u}} (f : Bisimplicial.Map X Y),
    (∀ n, Inverse (functor.map (f.col n))) → Inverse (functor.map f.diagonal)
  sums : ∀ {I : Type u} {X Y : I → Simplicial.{u}} (f : ∀ i, Simplicial.Map (X i) (Y i)),
    (∀ i, Inverse (functor.map (f i))) → Inverse (functor.map (Simplicial.sumMap f))

namespace Realization

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

theorem nerveZigzag {A B : SortCategory.{u,u}} {f g : Functor A B} (h : SimplicialZigzag f g) :
    eval.functor.map (Simplicial.nerveMap f) = eval.functor.map (Simplicial.nerveMap g) := by
  induction h with
  | refl _ => rfl
  | step h => exact eval.homotopy (Simplicial.nerveHomotopy h)
  | reverse _ eq => exact eq.symm
  | trans _ _ a b => exact a.trans b

open Simplicial in
def strictInverse {X Y : Simplicial.{u}} (f : Simplicial.Map X Y) (g : Simplicial.Map Y X)
    (left : f.thenMap g = Simplicial.Map.identity X) (right : g.thenMap f = Simplicial.Map.identity Y) :
    Inverse (eval.functor.map f) where
  inv := eval.functor.map g
  forward_inv := (eval.functor.map_comp f g).symm.trans
    ((congrArg eval.functor.map left).trans (eval.functor.map_id X))
  inv_forward := (eval.functor.map_comp g f).symm.trans
    ((congrArg eval.functor.map right).trans (eval.functor.map_id Y))

open Simplicial in
def nervePoint {D : SortCategory.{u,u}} (contract : Contraction D) : Inverse (eval.functor.map (point (nerve D))) where
  inv := eval.functor.map (vertex contract.center)
  forward_inv := (eval.functor.map_comp _ _).symm.trans
    ((eval.nerveZigzag contract.homotopy).symm.trans (eval.functor.map_id _))
  inv_forward := (eval.functor.map_comp _ _).symm.trans (eval.functor.map_id _)

open Simplicial in
def composed {X Y Z : Simplicial.{u}} {f : Simplicial.Map X Y} {g : Simplicial.Map Y Z}
    (first : Inverse (eval.functor.map f)) (second : Inverse (eval.functor.map g)) :
    Inverse (eval.functor.map (f.thenMap g)) :=
  (eval.functor.map_comp f g).symm ▸ composeInverse first second

open Simplicial in
def contractedSum {I : Type u} {D : I → SortCategory.{u,u}} (contract : ∀ i, Contraction (D i)) :
    Inverse (eval.functor.map (sumIndex (fun i => nerve (D i)))) := by
  let f := sumMap (fun i => point (nerve (D i)))
  let g := sumIndex (fun _ : I => (Point : Simplicial.{u}))
  have first := eval.sums (fun i => point (nerve (D i))) (fun i => eval.nervePoint (contract i))
  have second := eval.strictInverse g (indexPoint I) (Simplicial.Map.ext (fun _ => rfl)) (Simplicial.Map.ext (fun _ => rfl))
  change Inverse (eval.functor.map (f.thenMap g))
  exact eval.composed first second

def nerveFunctor : Functor
    ({ Obj := SortCategory.{u,u}, Hom := Functor, id := Nerve.identity, thenDo := Functor.comp,
       id_then := fun _ => rfl, then_id := fun _ => rfl, assoc := fun _ _ _ => rfl } : SortCategory.{u+1,u}) T :=
  Simplicial.nerves.comp eval.functor

abbrev roofPoint (D : SortCategory.{u,u}) := eval.functor.map (Simplicial.point (Simplicial.nerve D))

theorem pointNaturality {D E : SortCategory.{u,u}} (f : Functor D E) :
    T.thenDo (eval.nerveFunctor.map f) (eval.roofPoint E) = eval.roofPoint D :=
  (eval.functor.map_comp (Simplicial.nerveMap f) (Simplicial.point (Simplicial.nerve E))).symm

/-- A realized retract of a contractible nerve is contractible. The
    comparison time is still the original simplicial time. -/
def retractPoint {C D : SortCategory.{u,u}} (small : Inverse (eval.roofPoint C))
    (restrict : Functor D C) (extend : Functor C D)
    (compare : SimplicialZigzag (restrict.comp extend) (Nerve.identity D)) : Inverse (eval.roofPoint D) where
  inv := T.thenDo small.inv (eval.nerveFunctor.map extend)
  forward_inv := by
    let r := eval.nerveFunctor.map restrict
    let e := eval.nerveFunctor.map extend
    have drop : T.thenDo r e = T.id (eval.nerveFunctor.obj D) :=
      (eval.nerveFunctor.map_comp restrict extend).symm.trans
        ((eval.nerveZigzag compare).trans (eval.nerveFunctor.map_id D))
    have contracted : T.thenDo (eval.roofPoint C) (T.thenDo small.inv e) = e :=
      (T.assoc (eval.roofPoint C) small.inv e).symm.trans
        ((congrArg (T.thenDo · e) small.forward_inv).trans (T.id_then e))
    exact (congrArg (T.thenDo · (T.thenDo small.inv e)) (eval.pointNaturality restrict).symm).trans
      ((T.assoc r (eval.roofPoint C) (T.thenDo small.inv e)).trans ((congrArg (T.thenDo r) contracted).trans drop))
  inv_forward := (T.assoc _ _ _).trans
    ((congrArg (T.thenDo small.inv) (eval.pointNaturality extend)).trans small.inv_forward)

def pointAlong {D E : SortCategory.{u,u}} (f : Functor D E) (equiv : Inverse (eval.nerveFunctor.map f))
    (target : Inverse (eval.roofPoint E)) : Inverse (eval.roofPoint D) :=
  eval.pointNaturality f ▸ composeInverse equiv target

end Realization
end NatCubical.Glue.Sections.SignatureSimplicialRealization
