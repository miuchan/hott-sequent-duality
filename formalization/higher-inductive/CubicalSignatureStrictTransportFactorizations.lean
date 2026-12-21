import CubicalSignatureRelativeQuillenOverRealization

namespace NatCubical.Glue.Sections.SignatureStrictTransportFactorizations

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection
open OperationalHypercovers (Pullback)
open SignatureCocycleNerveInitiality (Contraction)
open SignatureSimplicialRealization (Realization)
open SyntacticCwF.QuillenB (fibre FibreObject FibreMove)

universe u v w

variable {C D : SortCategory.{u,u}} (G : Functor C D) (S : D.Obj)
  (Y : Bool → C.Obj) (routeGoal : ∀ i, D.Hom S (G.obj (Y i)))

/-- A original span with specified routes into two transported targets
    factors through a line when both of its triangles commute strictly. -/
structure Data where
  apex : C.Obj
  route : D.Hom S (G.obj apex)
  leg : ∀ i, C.Hom apex (Y i)
  agrees : ∀ i, D.thenDo route (G.map (leg i)) = routeGoal i

variable {G S Y routeGoal}

structure Move (X Z : Data G S Y routeGoal) where
  value : C.Hom X.apex Z.apex
  route : D.thenDo X.route (G.map value) = Z.route
  side : ∀ i, C.thenDo value (Z.leg i) = X.leg i

theorem Move.ext {X Z : Data G S Y routeGoal} {f g : Move X Z} (same : f.value = g.value) :
    f = g := by
  cases f
  cases g
  cases same
  rfl

variable (valid : Data G S Y routeGoal → Prop)

/-- The optional object predicate retains designated earlier readbacks.
    Arrows still carry all three original strict triangles. -/
def category : SortCategory.{u,u} where
  Obj := Subtype valid
  Hom x y := Move x.val y.val
  id X := ⟨C.id X.val.apex, (congrArg (D.thenDo X.val.route) (G.map_id _)).trans (D.then_id _),
    fun _ => C.id_then _⟩
  thenDo {X _Y _Z} f g := ⟨C.thenDo f.value g.value,
    (congrArg (D.thenDo X.val.route) (G.map_comp _ _)).trans
      ((D.assoc _ _ _).symm.trans ((congrArg (fun m => D.thenDo m (G.map g.value)) f.route).trans g.route)),
    fun i => (C.assoc _ _ _).trans ((congrArg (C.thenDo f.value) (g.side i)).trans (f.side i))⟩
  id_then f := Move.ext (C.id_then f.value)
  then_id f := Move.ext (C.then_id f.value)
  assoc f g h := Move.ext (C.assoc f.value g.value h.value)

section Change

variable {Y' : Bool → C.Obj} (change : ∀ i, C.Hom (Y' i) (Y i))
  (routeGoal' : ∀ i, D.Hom S (G.obj (Y' i)))
  (projection : ∀ i, D.thenDo (routeGoal' i) (G.map (change i)) = routeGoal i)

def push (x : Data G S Y' routeGoal') : Data G S Y routeGoal where
  apex := x.apex
  route := x.route
  leg i := C.thenDo (x.leg i) (change i)
  agrees i := (congrArg (D.thenDo x.route) (G.map_comp _ _)).trans
    ((D.assoc _ _ _).symm.trans ((congrArg (fun z => D.thenDo z (G.map (change i))) (x.agrees i)).trans (projection i)))

variable (valid' : Data G S Y' routeGoal' → Prop)
    (push_valid : ∀ x, valid' x → valid (push change routeGoal' projection x))

/-- Target change fixes the factorization apex and the full source
    route, composing only the specified outgoing legs. -/
def post : Functor (category valid') (category valid) where
  obj x := ⟨push change routeGoal' projection x.val, push_valid x.val x.property⟩
  map f := ⟨f.value, f.route, fun i =>
    (C.assoc _ _ _).symm.trans (congrArg (fun m => C.thenDo m (change i)) (f.side i))⟩
  map_id _ := Move.ext rfl
  map_comp _ _ := Move.ext rfl

variable (x : (category valid).Obj)

/-- The one or two target changes may be pulled back jointly. The
    packet records actual cone legs and the strict universal property. -/
structure PairedPullback where
  apex : C.Obj
  pr : C.Hom apex x.val.apex
  toTargets : ∀ i, C.Hom apex (Y' i)
  commute : ∀ i, C.thenDo pr (x.val.leg i) = C.thenDo (toTargets i) (change i)
  lift {E : C.Obj} (f : C.Hom E x.val.apex) (legs : ∀ i, C.Hom E (Y' i)) :
    (∀ i, C.thenDo f (x.val.leg i) = C.thenDo (legs i) (change i)) → C.Hom E apex
  lift_pr {E} (f : C.Hom E x.val.apex) (legs : ∀ i, C.Hom E (Y' i)) (fits) :
    C.thenDo (lift f legs fits) pr = f
  lift_target {E} (f : C.Hom E x.val.apex) (legs : ∀ i, C.Hom E (Y' i)) (fits) i :
    C.thenDo (lift f legs fits) (toTargets i) = legs i
  unique {E} (f : C.Hom E x.val.apex) (legs : ∀ i, C.Hom E (Y' i)) (fits)
    (other : C.Hom E apex) :
    C.thenDo other pr = f → (∀ i, C.thenDo other (toTargets i) = legs i) → other = lift f legs fits

variable (cone : PairedPullback valid change x)

/-- The transported cone has the same entire actual universal
    property in the target category. -/
structure Preserved where
  lift {E : D.Obj} (f : D.Hom E (G.obj x.val.apex)) (legs : ∀ i, D.Hom E (G.obj (Y' i))) :
    (∀ i, D.thenDo f (G.map (x.val.leg i)) = D.thenDo (legs i) (G.map (change i))) →
    D.Hom E (G.obj cone.apex)
  lift_pr {E} (f : D.Hom E (G.obj x.val.apex)) (legs : ∀ i, D.Hom E (G.obj (Y' i))) (fits) :
    D.thenDo (lift f legs fits) (G.map cone.pr) = f
  lift_target {E} (f : D.Hom E (G.obj x.val.apex)) (legs : ∀ i, D.Hom E (G.obj (Y' i))) (fits) i :
    D.thenDo (lift f legs fits) (G.map (cone.toTargets i)) = legs i
  unique {E} (f : D.Hom E (G.obj x.val.apex)) (legs : ∀ i, D.Hom E (G.obj (Y' i))) (fits)
    (other : D.Hom E (G.obj cone.apex)) :
    D.thenDo other (G.map cone.pr) = f →
    (∀ i, D.thenDo other (G.map (cone.toTargets i)) = legs i) → other = lift f legs fits

variable (kept : Preserved valid change x cone)

include projection in
private theorem fits (i : Bool) :
    D.thenDo x.val.route (G.map (x.val.leg i)) = D.thenDo (routeGoal' i) (G.map (change i)) :=
  (x.val.agrees i).trans (projection i).symm

/-- The lifted route is the literal pullback lift of the original
    source route and both prescribed new target maps. -/
def lifted : Data G S Y' routeGoal' where
  apex := cone.apex
  route := kept.lift x.val.route routeGoal' (fits valid change routeGoal' projection x)
  leg := cone.toTargets
  agrees i := kept.lift_target _ _ _ i

theorem lifted_projects :
    D.thenDo (lifted valid change routeGoal' projection x cone kept).route (G.map cone.pr) = x.val.route :=
  kept.lift_pr _ _ _

variable (lift_valid : valid' (lifted valid change routeGoal' projection x cone kept))

private def center : (fibre (post valid change routeGoal' projection valid' push_valid) x).Obj :=
  ⟨⟨lifted valid change routeGoal' projection x cone kept, lift_valid⟩,
    ⟨cone.pr, kept.lift_pr _ _ _, cone.commute⟩⟩

private abbrev room := fibre (post valid change routeGoal' projection valid' push_valid) x

private theorem into_fits (A : (room valid change routeGoal' projection valid' push_valid x).Obj) (i : Bool) :
    C.thenDo A.route.value (x.val.leg i) = C.thenDo (A.source.val.leg i) (change i) :=
  A.route.side i

private def intoValue (A : (room valid change routeGoal' projection valid' push_valid x).Obj) :
    C.Hom A.source.val.apex cone.apex :=
  cone.lift A.route.value A.source.val.leg (into_fits valid change routeGoal' projection valid' push_valid x A)

private theorem into_pr (A : (room valid change routeGoal' projection valid' push_valid x).Obj) :
    C.thenDo (intoValue valid change routeGoal' projection valid' push_valid x cone A) cone.pr = A.route.value :=
  cone.lift_pr _ _ _

private theorem into_target (A : (room valid change routeGoal' projection valid' push_valid x).Obj) (i : Bool) :
    C.thenDo (intoValue valid change routeGoal' projection valid' push_valid x cone A) (cone.toTargets i) =
      A.source.val.leg i :=
  cone.lift_target _ _ _ i

private theorem into_route (A : (room valid change routeGoal' projection valid' push_valid x).Obj) :
    D.thenDo A.source.val.route (G.map (intoValue valid change routeGoal' projection valid' push_valid x cone A)) =
      (lifted valid change routeGoal' projection x cone kept).route := by
  apply kept.unique
  · exact (D.assoc _ _ _).trans ((congrArg (D.thenDo A.source.val.route)
      ((G.map_comp _ _).symm.trans (congrArg G.map (into_pr valid change routeGoal' projection valid' push_valid x cone A)))).trans A.route.route)
  · intro i
    exact (D.assoc _ _ _).trans ((congrArg (D.thenDo A.source.val.route)
      ((G.map_comp _ _).symm.trans (congrArg G.map (into_target valid change routeGoal' projection valid' push_valid x cone A i)))).trans
        (A.source.val.agrees i))

private def intoCenter (A : (room valid change routeGoal' projection valid' push_valid x).Obj) :
    (room valid change routeGoal' projection valid' push_valid x).Hom A
      (center valid change routeGoal' projection valid' push_valid x cone kept lift_valid) :=
  ⟨⟨intoValue valid change routeGoal' projection valid' push_valid x cone A,
     into_route valid change routeGoal' projection valid' push_valid x cone kept A,
     into_target valid change routeGoal' projection valid' push_valid x cone A⟩,
   Move.ext (into_pr valid change routeGoal' projection valid' push_valid x cone A)⟩

private theorem unique_center (A : (room valid change routeGoal' projection valid' push_valid x).Obj)
    (arrow : (room valid change routeGoal' projection valid' push_valid x).Hom A
      (center valid change routeGoal' projection valid' push_valid x cone kept lift_valid)) :
    arrow = intoCenter valid change routeGoal' projection valid' push_valid x cone kept lift_valid A :=
  FibreMove.ext (Move.ext (cone.unique _ _ _ arrow.source.value
    (congrArg Move.value arrow.square) arrow.source.side))

/-- Each actual over-comma contracts strictly to the preserved target
    pullback. Only the specified target legs are changed. -/
def commaContraction : Contraction (room valid change routeGoal' projection valid' push_valid x) := by
  let point := center valid change routeGoal' projection valid' push_valid x cone kept lift_valid
  let c := room valid change routeGoal' projection valid' push_valid x
  refine ⟨point, .step (Nerve.transformationHomotopy {
    component := intoCenter valid change routeGoal' projection valid' push_valid x cone kept lift_valid
    natural := fun {A B} arrow =>
      (unique_center valid change routeGoal' projection valid' push_valid x cone kept lift_valid A
        (c.thenDo arrow (intoCenter valid change routeGoal' projection valid' push_valid x cone kept lift_valid B))).trans
      (c.then_id _).symm })⟩

end Change

private def identityComma {A : SortCategory.{u,u}} (a : A.Obj) :
    Contraction (fibre (Nerve.identity A) a) := by
  let p : (fibre (Nerve.identity A) a).Obj := ⟨a, A.id a⟩
  exact ⟨p, .step (Nerve.transformationHomotopy {
    component Z := ⟨Z.route, A.then_id _⟩
    natural arrow := FibreMove.ext (arrow.square.trans (A.then_id _).symm) })⟩

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

private def realizesBetweenPoints {A B : SortCategory.{u,u}} (f : Functor A B)
    (first : Contraction A) (next : Contraction B) :
    Inverse (eval.nerveFunctor.map f) :=
  InvertibleSquare.top ((eval.pointNaturality f).trans (T.then_id _).symm)
    (eval.nervePoint first) (eval.nervePoint next) ⟨T.id _, T.id_then _, T.id_then _⟩

/-- Actual terminal lifts in the over-commas invert target change
    on their whole realized nerves, using the over-oriented double
    resolution and the original source augmentation. -/
def realizedPost {A B : SortCategory.{u,u}} (post : Functor A B)
    (contracts : ∀ b, Contraction (fibre post b)) :
    Inverse (eval.nerveFunctor.map post) := by
  let change : Transformation (post.comp (Nerve.identity B)) post :=
    ⟨fun x => B.id (post.obj x), fun _ => (B.then_id _).trans (B.id_then _).symm⟩
  exact SignatureRelativeQuillenOverRealization.realizedInverse post (Nerve.identity B) post change eval
    fun b => realizesBetweenPoints eval _ (contracts b) (identityComma b)

end NatCubical.Glue.Sections.SignatureStrictTransportFactorizations
