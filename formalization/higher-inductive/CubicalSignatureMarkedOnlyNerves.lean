import CubicalSignatureMarkedDiagramRows

namespace NatCubical.Glue.Sections.SignatureMarkedOnlyNerves

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open SyntacticCwF.Hammock (Marking)
open SignatureSimplicialRealization (Simplicial Realization)
open SignatureCocycleNerveInitiality (constant)
open GuardedCarrierReflection

universe u v

variable {C : SortCategory.{u,u}} (M : Marking C)

/-- All objects and exactly the marked arrows of the original
    category. No weak saturation or quotient is performed here. -/
def category : SortCategory.{u,u} where
  Obj := C.Obj
  Hom a b := {f : C.Hom a b // M.weak f}
  id a := ⟨C.id a, M.identity a⟩
  thenDo a b := ⟨C.thenDo a.val b.val, M.compose a.property b.property⟩
  id_then a := Subtype.ext (C.id_then a.val)
  then_id a := Subtype.ext (C.then_id a.val)
  assoc a b c := Subtype.ext (C.assoc a.val b.val c.val)

variable {D : SortCategory.{v,v}} (N : Marking D) (F : Functor C D)
  (keeps : ∀ {x y} (f : C.Hom x y), M.weak f → N.weak (F.map f))

/-- The original action of a relative functor on marked arrows. -/
def map : Functor (category M) (category N) where
  obj := F.obj
  map f := ⟨F.map f.val, keeps f.val f.property⟩
  map_id x := Subtype.ext (F.map_id x)
  map_comp f g := Subtype.ext (F.map_comp f.val g.val)

variable {F} {G : Functor C D} (later : ∀ {x y} (f : C.Hom x y), M.weak f → N.weak (G.map f))
  (change : Transformation F G) (marked : ∀ X, N.weak (change.component X))

/-- A pointwise marked natural transformation gives the original
    components on the marked-only categories. -/
def transform : Transformation (map M N F keeps) (map M N G later) where
  component X := ⟨change.component X, marked X⟩
  natural f := Subtype.ext (change.natural f.val)

section Zero

private abbrev zero := Nerve.ordinal 0
private abbrev row := SignatureMarkedDiagramRows.category zero M

/-- An actual degree-zero diagram is read at its original vertex,
    with its original marked transformations. -/
def readZero : Functor (row M) (category M) where
  obj diagram := diagram.obj 0
  map f := ⟨f.component 0, f.marked 0⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def nameZero : Functor (category M) (row M) where
  obj X := constant zero C X
  map f := ⟨⟨fun _ => f.val, fun _ => (C.id_then f.val).trans (C.then_id f.val).symm⟩, fun _ => f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem name_read_zero : (nameZero M).comp (readZero M) = Nerve.identity (category M) := rfl

private theorem zeroUnique (i : zero.Obj) : i = 0 := by
  change Fin 1 at i
  exact Fin.ext (by have bound := i.isLt; omega)

private theorem diagramZero (x : Functor zero C) : constant zero C (x.obj 0) = x := by
  refine Functor.ext_pointwise (fun i => congrArg x.obj (zeroUnique i).symm) ?_
  intro i j f
  have first := zeroUnique i
  have next := zeroUnique j
  subst i
  subst j
  have arrow : f = zero.id 0 := Subsingleton.elim _ _
  subst f
  exact heq_of_eq (x.map_id 0).symm

private theorem row_move_heq {A B A' B' : Functor zero C} (source : A = A') (target : B = B')
    {f : SignatureMarkedDiagramRows.Move zero M A B} {g : SignatureMarkedDiagramRows.Move zero M A' B'}
    (same : ∀ i, HEq (f.component i) (g.component i)) : HEq f g := by
  cases source
  cases target
  cases f with
  | mk f wf =>
    cases g with
    | mk g wg =>
      cases f with
      | mk f reads =>
        cases g with
        | mk g reads' =>
          have agrees : f = g := funext fun i => eq_of_heq (same i)
          cases agrees
          rfl

theorem read_name_zero : (readZero M).comp (nameZero M) = Nerve.identity (row M) := by
  refine Functor.ext_pointwise diagramZero ?_
  intro A B f
  exact row_move_heq M (diagramZero A) (diagramZero B) (fun i => by
    have atZero := zeroUnique i
    cases atZero
    rfl)

theorem readZero_map :
    (SignatureMarkedDiagramRows.map zero M N F keeps).comp (readZero N) =
      (readZero M).comp (map M N F keeps) := rfl

universe w x
variable {D' : SortCategory.{u,u}} (N' : Marking D') (F' : Functor C D')
  (keeps' : ∀ {a b} (f : C.Hom a b), M.weak f → N'.weak (F'.map f))
  {T : SortCategory.{w,x}} (eval : Realization.{u,w,x} T)

/-- A realized equivalence of the original marked-only nerves
    gives the exact realized equivalence of classification rows
    in horizontal degree zero. -/
def realizedZero (inverted : Inverse (eval.nerveFunctor.map (map M N' F' keeps'))) :
    Inverse (eval.nerveFunctor.map (SignatureMarkedDiagramRows.map zero M N' F' keeps')) := by
  let r := eval.nerveFunctor
  let top := SignatureMarkedDiagramRows.map zero M N' F' keeps'
  let bottom := map M N' F' keeps'
  have square := (r.map_comp top (readZero N')).symm.trans
    ((congrArg r.map (readZero_map M N' (F := F') keeps')).trans (r.map_comp (readZero M) bottom))
  let left := eval.strictInverse (Simplicial.nerveMap (readZero M)) (Simplicial.nerveMap (nameZero M))
    (congrArg Simplicial.nerveMap (read_name_zero M)) (congrArg Simplicial.nerveMap (name_read_zero M))
  let right := eval.strictInverse (Simplicial.nerveMap (readZero N')) (Simplicial.nerveMap (nameZero N'))
    (congrArg Simplicial.nerveMap (read_name_zero N')) (congrArg Simplicial.nerveMap (name_read_zero N'))
  exact InvertibleSquare.top square left right inverted

end Zero

end NatCubical.Glue.Sections.SignatureMarkedOnlyNerves
