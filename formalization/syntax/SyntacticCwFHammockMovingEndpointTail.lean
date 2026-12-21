import SyntacticCwFHammockMovingEndpointNaturality

namespace SyntacticCwF.Hammock.MovingEndpointTail

open MovingEndpointLeg (OverMap)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

variable {C H T : SortCategory.{u,u}} (tip : Functor H C) (start : Functor T C)

/-- Join the full old diagram and full tail at their exact common vertex. -/
structure Object where
  old : H.Obj
  tail : T.Obj
  joint : start.obj tail = tip.obj old

variable {tip start}

/-- The two ladders agree at their literal common moving vertex. -/
structure Move (first next : Object tip start) where
  old : H.Hom first.old next.old
  tail : T.Hom first.tail next.tail
  joint : HEq (start.map tail) (tip.map old)

namespace Move

theorem ext {first next : Object tip start} {a b : Move first next}
    (old : a.old = b.old) (tail : a.tail = b.tail) : a = b := by
  cases a
  cases b
  cases old
  cases tail
  rfl

private theorem id_heq {A B : C.Obj} (same : A = B) : HEq (C.id A) (C.id B) := by
  cases same
  rfl

def identity (point : Object tip start) : Move point point where
  old := H.id point.old
  tail := T.id point.tail
  joint := (heq_of_eq (start.map_id point.tail)).trans
    ((id_heq point.joint).trans (heq_of_eq (tip.map_id point.old).symm))

private theorem compose_heq {A B D A' B' D' : C.Obj}
    (atStart : A = A') (atMiddle : B = B') (atEnd : D = D')
    {f : C.Hom A B} {g : C.Hom B D} {f' : C.Hom A' B'} {g' : C.Hom B' D'}
    (first : HEq f f') (next : HEq g g') : HEq (C.thenDo f g) (C.thenDo f' g') := by
  cases atStart
  cases atMiddle
  cases atEnd
  cases eq_of_heq first
  cases eq_of_heq next
  rfl

def thenDo {first next last : Object tip start} (a : Move first next) (b : Move next last) :
    Move first last where
  old := H.thenDo a.old b.old
  tail := T.thenDo a.tail b.tail
  joint := (heq_of_eq (start.map_comp a.tail b.tail)).trans
    ((compose_heq first.joint next.joint last.joint a.joint b.joint).trans
      (heq_of_eq (tip.map_comp a.old b.old).symm))

end Move

variable (tip start)

/-- The strict lax-diagram gluing at the actual common marked vertex,
    retaining both sides and their agreement on every ladder. -/
def category : SortCategory.{u,u} where
  Obj := Object tip start
  Hom := Move
  id := Move.identity
  thenDo := Move.thenDo
  id_then f := Move.ext (H.id_then f.old) (T.id_then f.tail)
  then_id f := Move.ext (H.then_id f.old) (T.then_id f.tail)
  assoc f g h := Move.ext (H.assoc f.old g.old h.old) (T.assoc f.tail g.tail h.tail)

def forget : Functor (category tip start) H where
  obj := Object.old
  map := Move.old
  map_id _ := rfl
  map_comp _ _ := rfl

def suffix : Functor (category tip start) T where
  obj := Object.tail
  map := Move.tail
  map_id _ := rfl
  map_comp _ _ := rfl

variable {K : SortCategory.{u,u}} {tip} {tip' : Functor K C}

/-- Retain the same entire tail under an actual functor preserving the
    original moving junction, with the original shared ladder component. -/
def extend (change : OverMap tip tip') : Functor (category tip start) (category tip' start) where
  obj point := ⟨change.functor.obj point.old, point.tail, point.joint.trans (change.endpoint point.old).symm⟩
  map move := ⟨change.functor.map move.old, move.tail, move.joint.trans (change.reads move.old).symm⟩
  map_id point := Move.ext (change.functor.map_id point.old) rfl
  map_comp first next := Move.ext (change.functor.map_comp first.old next.old) rfl

private theorem identityAt {A B : C.Obj} (same : A = B) : HEq (C.id A) (C.id B) := by
  cases same
  rfl

/-- Preserve every original tail vertex and signed leg whenever the
    component of the given comparison is the exact identity at the junction. -/
def extendTransformation {first next : OverMap tip tip'} (comparison : Transformation first.functor next.functor)
    (stationary : ∀ point, HEq (tip'.map (comparison.component point)) (C.id (tip.obj point))) :
    Transformation (extend start first) (extend start next) where
  component point := ⟨comparison.component point.old, T.id point.tail,
    (heq_of_eq (start.map_id point.tail)).trans ((identityAt point.joint).trans (stationary point.old).symm)⟩
  natural move := Move.ext (comparison.natural move.old) ((T.then_id _).trans (T.id_then _).symm)

section Rechart

variable {L : SortCategory.{u,u}} {tip'' : Functor L C}

def overFunctor (functor : Functor H K) (preserves : functor.comp tip' = tip) : OverMap tip tip' where
  functor := functor
  endpoint point := congrArg (fun route => route.obj point) preserves
  reads move := by
    subst tip
    rfl

theorem extend_of_id (change : OverMap tip tip) (identity : change.functor = Nerve.identity H) :
    extend start change = Nerve.identity (category tip start) := by
  obtain ⟨functor, endpoints, reads⟩ := change
  change functor = Nerve.identity H at identity
  cases identity
  apply Functor.ext_pointwise (fun _ => rfl)
  intro first next move
  exact HEq.rfl

/-- Composition of comparisons through the same literal junction. -/
def thenOver (first : OverMap tip tip') (next : OverMap tip' tip'') : OverMap tip tip'' where
  functor := first.functor.comp next.functor
  endpoint point := (next.endpoint (first.functor.obj point)).trans (first.endpoint point)
  reads move := (next.reads (first.functor.map move)).trans (first.reads move)

theorem extend_comp (first : OverMap tip tip') (next : OverMap tip' tip'') :
    (extend start first).comp (extend start next) = extend start (thenOver first next) := rfl

/-- Strict inverse comparisons over the same junction remain strict
    inverses after adjoining the entire original continuation. -/
theorem extend_inverse (first : OverMap tip tip') (next : OverMap tip' tip)
    (inverse : first.functor.comp next.functor = Nerve.identity H) :
    (extend start first).comp (extend start next) = Nerve.identity (category tip start) :=
  (extend_comp start first next).trans (extend_of_id start (thenOver first next) inverse)

end Rechart

end SyntacticCwF.Hammock.MovingEndpointTail
