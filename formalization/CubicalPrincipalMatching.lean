import CubicalRelativeTypes

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)

universe u v w x y

/-- Actual arrows, including equalities of parallel composites, label the tags. -/
structure SortCategory where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (a : Obj) → Hom a a
  thenDo : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  id_then : ∀ {a b} (f : Hom a b), thenDo (id a) f = f
  then_id : ∀ {a b} (f : Hom a b), thenDo f (id b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    thenDo (thenDo f g) h = thenDo f (thenDo g h)

structure Diagram (J : SortCategory.{u,v}) where
  carrier : J.Obj → Presheaf.{w}
  arrow : ∀ {a b}, J.Hom a b → Map (carrier a) (carrier b)
  identity : ∀ {a d} (value : (carrier a).At d), (arrow (J.id a)).apply value = value
  compose : ∀ {a b c d} (f : J.Hom a b) (g : J.Hom b c) (value : (carrier a).At d),
    (arrow g).apply ((arrow f).apply value) = (arrow (J.thenDo f g)).apply value

variable {J : SortCategory.{u,v}}

structure DiagramMap (X : Diagram.{u,v,w} J) (Y : Diagram.{u,v,x} J) where
  component : ∀ a, Map (X.carrier a) (Y.carrier a)
  commutes : ∀ {a b d} (f : J.Hom a b) (value : (X.carrier a).At d),
    (Y.arrow f).apply ((component a).apply value) = (component b).apply ((X.arrow f).apply value)

theorem DiagramMap.ext_components {X : Diagram.{u,v,w} J} {Y : Diagram.{u,v,x} J}
    {f g : DiagramMap X Y}
    (same : ∀ a d (value : (X.carrier a).At d),
      (f.component a).apply value = (g.component a).apply value) : f = g := by
  cases f with
  | mk f fCommutes =>
    cases g with
    | mk g gCommutes =>
      suffices f = g by cases this; rfl
      funext a
      apply Map.equal_of_apply_eq
      intro d value
      exact same a d value

/-- A choice of matching arrows, for example the proper outgoing arrows of an inverse category. -/
structure MatchingAt (X : Diagram.{u,v,w} J) (j : J.Obj)
    (selected : ∀ {i}, J.Hom j i → Prop) (d : Nat) where
  entry : ∀ {i} (u : J.Hom j i), selected u → (X.carrier i).At d
  compatible : ∀ {i k} (u : J.Hom j i) (v : J.Hom i k)
    (before : selected u) (after : selected (J.thenDo u v)),
    (X.arrow v).apply (entry u before) = entry (J.thenDo u v) after

namespace MatchingAt

variable {X : Diagram.{u,v,w} J} {j : J.Obj} {selected : ∀ {i}, J.Hom j i → Prop}

def ofValue (value : (X.carrier j).At d) : MatchingAt X j selected d where
  entry u _ := (X.arrow u).apply value
  compatible u v _ _ := X.compose u v value

def restrict (tuple : MatchingAt X j selected d) (sub : CubeSub d e) : MatchingAt X j selected e where
  entry u active := (X.carrier _).restrict (tuple.entry u active) sub
  compatible u v before after := by
    rw [← (X.arrow v).natural, tuple.compatible u v before after]

theorem ofValue_restrict (value : (X.carrier j).At d) (sub : CubeSub d e) {i}
    (u : J.Hom j i) (active : selected u) :
    ((ofValue (selected := selected) value).restrict sub).entry u active =
      (ofValue (selected := selected) ((X.carrier j).restrict value sub)).entry u active :=
  (X.arrow u).natural value sub

theorem ext_entries {left right : MatchingAt X j selected d}
    (same : ∀ {i} (u : J.Hom j i) (active : selected u), left.entry u active = right.entry u active) :
    left = right := by
  cases left with
  | mk left leftCompatible =>
    cases right with
    | mk right rightCompatible =>
      rw [MatchingAt.mk.injEq]
      exact funext fun _ => funext fun u => funext fun active => same u active

/-- The matching object as a presheaf, with its actual coherent tables. -/
def presheaf (X : Diagram.{u,v,w} J) (j : J.Obj) (selected : ∀ {i}, J.Hom j i → Prop) :
    Presheaf.{max u v w} where
  At d := MatchingAt X j selected d
  restrict tuple sub := tuple.restrict sub
  identity tuple := ext_entries fun u active => (X.carrier _).identity (tuple.entry u active)
  compose tuple first next := ext_entries fun u active =>
    (X.carrier _).compose (tuple.entry u active) first next
  congruent := by
    intro d e tuple first next same
    exact ext_entries fun u active => (X.carrier _).congruent (tuple.entry u active) same

def projection (X : Diagram.{u,v,w} J) (j : J.Obj) (selected : ∀ {i}, J.Hom j i → Prop) :
    Map (X.carrier j) (presheaf X j selected) where
  apply value := ofValue value
  natural value sub := ext_entries fun u active => ofValue_restrict value sub u active

end MatchingAt

namespace Principal

def labels (R : Presheaf.{w}) (j i : J.Obj) : Presheaf.{max v w} where
  At d := J.Hom j i × R.At d
  restrict tag sub := (tag.1, R.restrict tag.2 sub)
  identity tag := Prod.ext rfl (R.identity tag.2)
  compose tag first next := Prod.ext rfl (R.compose tag.2 first next)
  congruent := by
    intro d e tag first next same
    exact Prod.ext rfl (R.congruent tag.2 same)

def free (R : Presheaf.{w}) (j : J.Obj) : Diagram.{u,v,max v w} J where
  carrier i := labels R j i
  arrow v := ⟨fun tag => (J.thenDo tag.1 v, tag.2), fun _ _ => rfl⟩
  identity tag := Prod.ext (J.then_id tag.1) rfl
  compose u v tag := Prod.ext (J.assoc tag.1 u v) rfl

def root (R : Presheaf.{w}) (j : J.Obj) : Map R ((free R j).carrier j) where
  apply request := (J.id j, request)
  natural _ _ := rfl

theorem projection_root (R : Presheaf.{w}) {j i : J.Obj} (u : J.Hom j i) (request : R.At d) :
    ((free R j).arrow u).apply ((root R j).apply request) = (u, request) :=
  Prod.ext (J.id_then u) rfl

def tuple (R : Presheaf.{w}) {j : J.Obj} (selected : ∀ {i}, J.Hom j i → Prop)
    (request : R.At d) : MatchingAt (free R j) j selected d :=
  MatchingAt.ofValue ((root R j).apply request)

theorem tuple_entry (R : Presheaf.{w}) {j i : J.Obj} {selected : ∀ {i}, J.Hom j i → Prop}
    (u : J.Hom j i) (active : selected u) (request : R.At d) :
    (tuple R selected request).entry u active = (u, request) :=
  projection_root R u request

theorem equal_composites_share_tag (R : Presheaf.{w}) {j i i' k : J.Obj}
    (first : J.Hom j i) (last : J.Hom i k) (first' : J.Hom j i') (last' : J.Hom i' k)
    (same : J.thenDo first last = J.thenDo first' last') (request : R.At d) :
    ((free R j).arrow last).apply (first, request) = ((free R j).arrow last').apply (first', request) :=
  Prod.ext same rfl

variable {R : Presheaf.{w}} {j : J.Obj} {X : Diagram.{u,v,x} J}

def extend (value : Map R (X.carrier j)) : DiagramMap (free R j) X where
  component i :=
    ⟨fun tag => (X.arrow tag.1).apply (value.apply tag.2), by
      intro d e tag sub
      rw [(X.arrow tag.1).natural, value.natural]
      rfl⟩
  commutes v tag := X.compose tag.1 v (value.apply tag.2)

def onRoot (f : DiagramMap (free R j) X) : Map R (X.carrier j) where
  apply request := (f.component j).apply ((root R j).apply request)
  natural request sub := (f.component j).natural ((root R j).apply request) sub

theorem extend_onRoot (f : DiagramMap (free R j) X) : extend (onRoot f) = f := by
  apply DiagramMap.ext_components
  intro i d tag
  rcases tag with ⟨u, request⟩
  change (X.arrow u).apply ((f.component j).apply ((root R j).apply request)) = _
  rw [f.commutes, projection_root]

theorem onRoot_extend (value : Map R (X.carrier j)) : onRoot (extend value) = value := by
  apply Map.equal_of_apply_eq
  intro d request
  exact X.identity (value.apply request)

/-- A prescribed result parameter for the root is inherited by every projection tag. -/
theorem extend_preserves_base {B : Presheaf.{y}} (requestBase : Map R B)
    (targetBase : ∀ i, Map (X.carrier i) B)
    (over : ∀ {i k d} (f : J.Hom i k) (value : (X.carrier i).At d),
      (targetBase k).apply ((X.arrow f).apply value) = (targetBase i).apply value)
    (rootValue : Map R (X.carrier j))
    (atRoot : ∀ {d} (request : R.At d), (targetBase j).apply (rootValue.apply request) = requestBase.apply request)
    {i d} (u : J.Hom j i) (request : R.At d) :
    (targetBase i).apply (((extend rootValue).component i).apply (u, request)) = requestBase.apply request := by
  exact (over u (rootValue.apply request)).trans (atRoot request)

end Principal

/-- Equivalences descend through the diagram exactly when cube restriction
    and every projection respect them. -/
structure Congruence (X : Diagram.{u,v,w} J) where
  classes : ∀ i d, Setoid ((X.carrier i).At d)
  restrict : ∀ {i d e} (sub : CubeSub d e) {left right : (X.carrier i).At d},
    (classes i d).r left right →
    (classes i e).r ((X.carrier i).restrict left sub) ((X.carrier i).restrict right sub)
  arrow : ∀ {i k d} (f : J.Hom i k) {left right : (X.carrier i).At d},
    (classes i d).r left right →
    (classes k d).r ((X.arrow f).apply left) ((X.arrow f).apply right)

namespace Congruence

variable {X : Diagram.{u,v,w} J} (C : Congruence X)

def quotientCarrier (i : J.Obj) : Presheaf.{w} where
  At d := Quotient (C.classes i d)
  restrict {d e} value sub :=
    Quotient.lift (fun original => Quotient.mk (C.classes i e) ((X.carrier i).restrict original sub))
      (fun _ _ same => Quotient.sound (C.restrict sub same)) value
  identity value := Quotient.inductionOn value fun original =>
    congrArg (Quotient.mk _) ((X.carrier i).identity original)
  compose value first next := Quotient.inductionOn value fun original =>
    congrArg (Quotient.mk _) ((X.carrier i).compose original first next)
  congruent := by
    intro d e value first next same
    exact Quotient.inductionOn value fun original =>
      congrArg (Quotient.mk _) ((X.carrier i).congruent original same)

def quotientArrow {i k : J.Obj} (f : J.Hom i k) : Map (C.quotientCarrier i) (C.quotientCarrier k) where
  apply {d} value :=
    Quotient.lift (fun original => Quotient.mk (C.classes k d) ((X.arrow f).apply original))
      (fun _ _ same => Quotient.sound (C.arrow f same)) value
  natural value sub := Quotient.inductionOn value fun original =>
    congrArg (Quotient.mk _) ((X.arrow f).natural original sub)

def quotient : Diagram.{u,v,w} J where
  carrier := C.quotientCarrier
  arrow := C.quotientArrow
  identity value := Quotient.inductionOn value fun original => congrArg (Quotient.mk _) (X.identity original)
  compose f g value := Quotient.inductionOn value fun original => congrArg (Quotient.mk _) (X.compose f g original)

def project : DiagramMap X C.quotient where
  component i := ⟨fun {d} value => Quotient.mk (C.classes i d) value, fun _ _ => rfl⟩
  commutes _ _ := rfl

theorem project_equal_iff {i d} {left right : (X.carrier i).At d} :
    (C.project.component i).apply left = (C.project.component i).apply right ↔
      (C.classes i d).r left right :=
  ⟨Quotient.exact, Quotient.sound⟩

theorem project_equal_transports {i k d} (f : J.Hom i k) {left right : (X.carrier i).At d}
    (same : (C.project.component i).apply left = (C.project.component i).apply right) :
    (C.project.component k).apply ((X.arrow f).apply left) =
      (C.project.component k).apply ((X.arrow f).apply right) :=
  (C.project_equal_iff).2 (C.arrow f ((C.project_equal_iff).1 same))

end Congruence
end NatCubical.Glue.Sections.PrincipalMatching
