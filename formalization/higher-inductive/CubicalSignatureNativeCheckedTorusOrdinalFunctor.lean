import CubicalSignatureNativeCheckedTorusOrdinalMatching

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusOrdinalFunctor

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open SignatureNativeCheckedTorusOrdinalMatching (ordinal ranked)

universe u v w

variable (n : Nat)

private theorem hom_eq {i j : (ordinal.{u} n).Obj} (first next : (ordinal.{u} n).Hom i j) : first = next := by
  unfold ordinal at first next
  exact Subsingleton.elim first next

private theorem edge_eq {i j : (ranked.{u} n).Node} (first next : (ranked.{u} n).Edge i j) : first = next := by
  change ULift.{u+1,0} (PLift (i.down.val < j.down.val)) at first next
  exact Subsingleton.elim first next

private theorem strict {i j : (ordinal.{u} n).Obj} (f : (ordinal.{u} n).Hom i j) (different : i ≠ j) :
    i.down.val < j.down.val :=
  Nat.lt_of_le_of_ne f.down.down (fun eq => different (congrArg ULift.up (Fin.ext eq)))

variable {D : SortCategory.{v,w}} (obj : (ordinal.{u} n).Obj → D.Obj)
  (properMap : ∀ {i j}, (ranked.{u} n).Edge i j → D.Hom (obj i) (obj j))

private def extendMap {i j : (ordinal.{u} n).Obj} (f : (ordinal.{u} n).Hom i j) : D.Hom (obj i) (obj j) :=
  if same : i = j then same ▸ D.id (obj i)
  else properMap ⟨⟨strict n f same⟩⟩

private theorem diagonal (i : (ordinal.{u} n).Obj) (f : (ordinal.{u} n).Hom i i) :
    extendMap n obj (@properMap) f = D.id (obj i) :=
  dite_eq_left rfl

private theorem extend_proper {i j : (ranked.{u} n).Node} (edge : (ranked.{u} n).Edge i j)
    (f : (ordinal.{u} n).Hom i j) : extendMap n obj (@properMap) f = properMap edge := by
  have different : i ≠ j := fun same => by
    subst j
    exact Nat.lt_irrefl _ edge.down.down
  exact (dite_eq_right different).trans (congrArg (@properMap i j) (edge_eq n _ _))

variable (compose : ∀ {i j k} (first : (ranked.{u} n).Edge i j) (next : (ranked.{u} n).Edge j k),
    properMap ((ranked.{u} n).compose first next) = D.thenDo (properMap first) (properMap next))

include compose in
private theorem extend_comp {i j k : (ordinal.{u} n).Obj}
    (f : (ordinal.{u} n).Hom i j) (g : (ordinal.{u} n).Hom j k) :
    extendMap n obj (@properMap) ((ordinal.{u} n).thenDo f g) =
      D.thenDo (extendMap n obj (@properMap) f) (extendMap n obj (@properMap) g) := by
  by_cases firstSame : i = j
  · subst j
    have eq := hom_eq n f ((ordinal.{u} n).id i)
    subst f
    rw [(ordinal.{u} n).id_then, diagonal, D.id_then]
  · by_cases nextSame : j = k
    · subst k
      have eq := hom_eq n g ((ordinal.{u} n).id j)
      subst g
      rw [(ordinal.{u} n).then_id, diagonal, D.then_id]
    · let first : (ranked.{u} n).Edge i j := ⟨⟨strict n f firstSame⟩⟩
      let next : (ranked.{u} n).Edge j k := ⟨⟨strict n g nextSame⟩⟩
      rw [extend_proper n obj (@properMap) ((ranked.{u} n).compose first next),
        extend_proper n obj (@properMap) first, extend_proper n obj (@properMap) next]
      exact compose first next

/-- A composition-preserving assignment on every strict arrow of a finite ordinal
    extends to a functor by assigning the identity to every diagonal arrow. -/
def extend : Functor (ordinal.{u} n) D where
  obj := obj
  map := extendMap n obj (@properMap)
  map_id i := diagonal n obj (@properMap) i _
  map_comp first next := extend_comp n obj (@properMap) (@compose) first next

/-- The extension reads the given strict map literally up to equality. -/
theorem map_proper {i j : (ranked.{u} n).Node} (edge : (ranked.{u} n).Edge i j) :
    (extend n obj (@properMap) (@compose)).map ((ranked.{u} n).arrow edge) = properMap edge :=
  extend_proper n obj (@properMap) edge ((ranked.{u} n).arrow edge)


universe a b

private theorem identity_heq {E : SortCategory.{a,b}} {X Y : E.Obj} (same : X = Y) :
    HEq (E.id X) (E.id Y) := by
  cases same
  rfl

private theorem map_heq {E : SortCategory.{a,b}} {one next : (ordinal.{u} n).Obj → E.Obj}
    (same : one = next)
    (first : ∀ {i j}, (ordinal.{u} n).Hom i j → E.Hom (one i) (one j))
    (second : ∀ {i j}, (ordinal.{u} n).Hom i j → E.Hom (next i) (next j))
    (paths : ∀ {i j} (f : (ordinal.{u} n).Hom i j), HEq (first f) (second f)) :
    HEq (@first) (@second) := by
  cases same
  exact heq_of_eq (funext fun _ => funext fun _ => funext fun f => eq_of_heq (paths f))

/-- The exact reading of a strict ordinal diagram is determined by its vertex
    readings and those on the proper arrows. Diagonal arrows follow by identities. -/
theorem read {E : SortCategory.{a,b}} (view : Functor D E) (given : Functor (ordinal.{u} n) E)
    (vertices : ∀ i, view.obj (obj i) = given.obj i)
    (proper : ∀ {i j} (edge : (ranked.{u} n).Edge i j),
      HEq (view.map (properMap edge)) (given.map ((ranked.{u} n).arrow edge))) :
    (extend n obj (@properMap) (@compose)).comp view = given := by
  let found := (extend n obj (@properMap) (@compose)).comp view
  have same : found.obj = given.obj := funext vertices
  apply Functor.ext same
  apply map_heq n same
  intro i j f
  by_cases diagonal : i = j
  · subst j
    have eq := hom_eq n f ((ordinal.{u} n).id i)
    subst f
    exact (heq_of_eq (found.map_id i)).trans
      ((identity_heq (vertices i)).trans (heq_of_eq (given.map_id i).symm))
  · let edge : (ranked.{u} n).Edge i j := ⟨⟨strict n f diagonal⟩⟩
    have eq := hom_eq n f ((ranked.{u} n).arrow edge)
    rw [eq]
    exact (heq_of_eq (congrArg view.map (map_proper n obj (@properMap) (@compose) edge))).trans
      (proper edge)

end NatCubical.Glue.Sections.SignatureNativeCheckedTorusOrdinalFunctor
