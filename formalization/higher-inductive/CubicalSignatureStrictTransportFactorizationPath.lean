import CubicalSignatureStrictTransportFactorizations

namespace NatCubical.Glue.Sections.SignatureStrictTransportFactorizationPath

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection
open SignatureStrictTransportFactorizations
open SignatureSimplicialRealization (Realization)
open SignatureCocycleNerveInitiality (constant)

universe u v w

variable {C D : SortCategory.{u,u}} {G : Functor C D} {S : D.Obj}

/-- These operations may use the chosen source without any
    source-side naturality. Naturality is only in the receiving
    object and its arbitrary strict arrows. -/
structure Operation (P : Functor C C) where
  apply {X : C.Obj} : D.Hom S (G.obj X) → D.Hom S (G.obj (P.obj X))
  natural {X Y : C.Obj} (route : D.Hom S (G.obj X)) (arrow : C.Hom X Y) :
    D.thenDo (apply route) (G.map (P.map arrow)) = apply (D.thenDo route (G.map arrow))

section Operation

variable {Y : Bool → C.Obj} {routes : ∀ i, D.Hom S (G.obj (Y i))}
  {P : Functor C C} (operation : Operation (G := G) (S := S) P)

def applyData (x : SignatureStrictTransportFactorizations.Data G S Y routes) :
    SignatureStrictTransportFactorizations.Data G S (fun i => P.obj (Y i)) (fun i => operation.apply (routes i)) where
  apex := P.obj x.apex
  route := operation.apply x.route
  leg i := P.map (x.leg i)
  agrees i := (operation.natural x.route (x.leg i)).trans (congrArg operation.apply (x.agrees i))

variable {valid : SignatureStrictTransportFactorizations.Data G S Y routes → Prop}
  {newValid : SignatureStrictTransportFactorizations.Data G S (fun i => P.obj (Y i)) (fun i => operation.apply (routes i)) → Prop}
  (keeps : ∀ x, valid x → newValid (applyData operation x))

/-- Apply the chosen path operation simultaneously to both actual
    target legs and the source route. -/
def applyDiagram : Functor (category valid) (category newValid) where
  obj x := ⟨applyData operation x.val, keeps x.val x.property⟩
  map {x _y} f := ⟨P.map f.value, (operation.natural x.val.route f.value).trans (congrArg operation.apply f.route),
    fun i => (P.map_comp _ _).symm.trans (congrArg P.map (f.side i))⟩
  map_id x := Move.ext (P.map_id x.val.apex)
  map_comp f g := Move.ext (P.map_comp f.value g.value)

variable {Q : Functor C C} (next : Operation (G := G) (S := S) Q)
  (comparison : Transformation P Q)
  {nextValid : SignatureStrictTransportFactorizations.Data G S (fun i => Q.obj (Y i)) (fun i => next.apply (routes i)) → Prop}
  (keepsNext : ∀ x, valid x → nextValid (applyData next x))
  (reads : ∀ {X : C.Obj} (route : D.Hom S (G.obj X)),
    D.thenDo (operation.apply route) (G.map (comparison.component X)) = next.apply route)

private abbrev changes := fun i => comparison.component (Y i)
private abbrev readsTargets := fun i => reads (routes i)

variable (postKeeps : ∀ x, newValid x →
  nextValid (push (changes comparison) (fun i => operation.apply (routes i)) (readsTargets operation next comparison reads) x))

/-- Evaluations of a lifted operation act simultaneously on the two
    targets and the factoring object, with their original triangles. -/
def applyComparison :
    Transformation ((applyDiagram operation keeps).comp
      (post nextValid (changes comparison) (fun i => operation.apply (routes i))
        (readsTargets operation next comparison reads) newValid postKeeps))
      (applyDiagram next keepsNext) where
  component x := ⟨comparison.component x.val.apex, reads x.val.route,
    fun i => comparison.natural (x.val.leg i) |>.symm⟩
  natural f := Move.ext (comparison.natural f.value)

end Operation

section Realization

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

private def afterInverse {A B C : SortCategory.{u,u}} (first : Functor A B) (next : Functor B C)
    (back : Inverse (eval.nerveFunctor.map next))
    (both : Inverse (eval.nerveFunctor.map (first.comp next))) :
    Inverse (eval.nerveFunctor.map first) := by
  let r := eval.nerveFunctor
  let retreat : Inverse back.inv := ⟨r.map next, back.inv_forward, back.forward_inv⟩
  have law : T.thenDo (r.map (first.comp next)) back.inv = r.map first :=
    (congrArg (fun m => T.thenDo m back.inv) (r.map_comp first next)).trans
      ((T.assoc _ _ _).trans ((congrArg (T.thenDo (r.map first)) back.forward_inv).trans (T.then_id _)))
  exact law ▸ composeInverse both retreat

private def along {A B : SortCategory.{u,u}} {first next : Functor A B}
    (compare : Transformation first next) (inv : Inverse (eval.nerveFunctor.map first)) :
    Inverse (eval.nerveFunctor.map next) :=
  (eval.nerveZigzag (.step (Nerve.transformationHomotopy compare))) ▸ inv

private def backwards {A B : SortCategory.{u,u}} {first next : Functor A B}
    (compare : Transformation first next) (inv : Inverse (eval.nerveFunctor.map next)) :
    Inverse (eval.nerveFunctor.map first) :=
  (eval.nerveZigzag (.step (Nerve.transformationHomotopy compare))).symm ▸ inv

private def composed {A B C : SortCategory.{u,u}} {first : Functor A B} {next : Functor B C}
    (a : Inverse (eval.nerveFunctor.map first)) (b : Inverse (eval.nerveFunctor.map next)) :
    Inverse (eval.nerveFunctor.map (first.comp next)) :=
  (eval.nerveFunctor.map_comp first next).symm ▸ composeInverse a b

private def invertPoint {A C : SortCategory.{u,u}} (center : C.Obj)
    (inverted : Inverse (eval.nerveFunctor.map (constant A C center))) :
    Inverse (eval.roofPoint A) := by
  let r := eval.functor
  let a := eval.roofPoint A
  let c := r.map (SignatureSimplicialRealization.Simplicial.vertex center)
  have line : T.thenDo a c = eval.nerveFunctor.map (constant A C center) :=
    (r.map_comp _ _).symm
  have trace : T.thenDo c (eval.roofPoint C) = T.id _ :=
    (r.map_comp _ _).symm.trans (r.map_id _)
  let whole : Inverse (T.thenDo a c) := line.symm ▸ inverted
  let s := T.thenDo c whole.inv
  have sa : T.thenDo a s = T.id _ := (T.assoc _ _ _).symm.trans whole.forward_inv
  have cancel : T.thenDo (T.thenDo s a) c = c :=
    (T.assoc _ _ _).trans ((T.assoc _ _ _).trans
      ((congrArg (T.thenDo c) whole.inv_forward).trans (T.then_id _)))
  have exactPoint : T.thenDo s a = T.id _ :=
    (T.then_id _).symm.trans ((congrArg (T.thenDo (T.thenDo s a)) trace).symm.trans
      ((T.assoc _ _ _).symm.trans ((congrArg (fun m => T.thenDo m (eval.roofPoint C)) cancel).trans trace)))
  exact ⟨s, sa, exactPoint⟩

/-- The two actual path operations contract the realized strict
    factorization space whenever the four evaluated target changes
    are inverted. No strict source-natural choice is required. -/
def pointFromPathComparisons {A H K E Z : SortCategory.{u,u}}
    (half : Functor A H) (cross : Functor A K)
    (halfUpper : Functor H A) (halfLower : Functor H E)
    (crossLower : Functor K E) (crossUpper : Functor K Z)
    (lower : Functor A E) (center : Z.Obj) (atCenter : Functor A Z)
    (readHalfUpper : Transformation (half.comp halfUpper) (Nerve.identity A))
    (readHalfLower : Transformation (half.comp halfLower) lower)
    (readCrossLower : Transformation (cross.comp crossLower) lower)
    (readCrossUpper : Transformation (cross.comp crossUpper) atCenter)
    (readCenter : Transformation (constant A Z center) atCenter)
    (hu : Inverse (eval.nerveFunctor.map halfUpper))
    (hl : Inverse (eval.nerveFunctor.map halfLower))
    (cl : Inverse (eval.nerveFunctor.map crossLower))
    (cu : Inverse (eval.nerveFunctor.map crossUpper)) :
    Inverse (eval.roofPoint A) := by
  let r := eval.nerveFunctor
  have identity : Inverse (r.map (Nerve.identity A)) :=
    (r.map_id A).symm ▸ ⟨T.id _, T.id_then _, T.id_then _⟩
  have halfInv := afterInverse eval half halfUpper hu (backwards eval readHalfUpper identity)
  have lowerInv := along eval readHalfLower (composed eval halfInv hl)
  have crossInv := afterInverse eval cross crossLower cl (backwards eval readCrossLower lowerInv)
  exact invertPoint eval center (backwards eval readCenter (along eval readCrossUpper (composed eval crossInv cu)))

end Realization
end NatCubical.Glue.Sections.SignatureStrictTransportFactorizationPath
