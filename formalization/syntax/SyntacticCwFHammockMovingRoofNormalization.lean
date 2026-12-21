import SyntacticCwFHammockFramedRoofNerve
import SyntacticCwFHammockMovingRoofs

namespace SyntacticCwF.Hammock.MovingRoofNormalization

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open MovingRoofs (Roof Move Replacement)
open OperationalHypercovers (Cocycle)
open FramedRoofNerve (roofs)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V M : Marking C) (A E : Functor J C)
local infixr:70 " ≫ " => C.thenDo

private abbrev Dia := DiagramHypercovers.category (C := C) J
private abbrev Coarse := MovingRoofs.category M
private abbrev Strong := MovingRoofs.category V

/-- Widen the pointwise denominator mark, retaining both original
    diagrams and all of their strict refinements. -/
def widen (keeps : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f) : Functor (roofs V A E) (roofs M A E) where
  obj r := ⟨r.apex, r.left, r.right, fun i => keeps _ (r.cover i)⟩
  map f := ⟨f.value, f.left, f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluate every pointwise coarse roof at the actual parameter
    row, including its original strictly commuting exterior maps. -/
def fromDiagram (r : (roofs M A E).Obj) : Functor J (Coarse M) where
  obj i := ⟨A.obj i, E.obj i, r.apex.obj i, r.left.component i, r.right.component i, r.cover i⟩
  map f := ⟨A.map f, E.map f, r.apex.map f, r.left.natural f, r.right.natural f⟩
  map_id i := Move.ext (A.map_id i) (E.map_id i) (r.apex.map_id i)
  map_comp f g := Move.ext (A.map_comp f g) (E.map_comp f g) (r.apex.map_comp f g)

def refinement {r s : (roofs M A E).Obj} (f : (roofs M A E).Hom r s) :
    Transformation (fromDiagram M A E r) (fromDiagram M A E s) where
  component i := ⟨C.id _, C.id _, f.value.component i,
    (congrArg (fun t : (Dia (C := C) (J := J)).Hom r.apex A => t.component i) f.left).trans (C.then_id _).symm,
    (congrArg (fun t : (Dia (C := C) (J := J)).Hom r.apex E => t.component i) f.right).trans (C.then_id _).symm⟩
  natural h := Move.ext ((C.then_id _).trans (C.id_then _).symm) ((C.then_id _).trans (C.id_then _).symm) (f.value.natural h)

variable (data : Replacement V M)

private abbrev normalized (r : (roofs M A E).Obj) := (fromDiagram M A E r).comp (MovingRoofs.normalize V M data)

private def apex : Functor (Strong V) C where
  obj r := r.apex
  map f := f.apex
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Apply the original moving roof replacement at each actual row
    and assemble the chosen columns using its strict action. -/
def object (r : (roofs M A E).Obj) : (roofs V A E).Obj where
  apex := (normalized V M A E data r).comp (apex V)
  left := ⟨⟨fun i => ((normalized V M A E data r).obj i).left,
    fun f => ((normalized V M A E data r).map f).readsLeft⟩, fun _ => trivial⟩
  right := ⟨⟨fun i => ((normalized V M A E data r).obj i).right,
    fun f => ((normalized V M A E data r).map f).readsRight⟩, fun _ => trivial⟩
  cover i := ((normalized V M A E data r).obj i).marked

private def onMove {r s : (roofs M A E).Obj} (f : (roofs M A E).Hom r s) :
    Transformation (normalized V M A E data r) (normalized V M A E data s) where
  component i := (MovingRoofs.normalize V M data).map ((refinement M A E f).component i)
  natural h := ((MovingRoofs.normalize V M data).map_comp _ _).symm.trans
    ((congrArg (MovingRoofs.normalize V M data).map ((refinement M A E f).natural h)).trans
      ((MovingRoofs.normalize V M data).map_comp _ _))

def arrow {r s : (roofs M A E).Obj} (f : (roofs M A E).Hom r s) : (roofs V A E).Hom (object V M A E data r) (object V M A E data s) := by
  refine ⟨⟨⟨fun i => ((onMove V M A E data f).component i).apex,
    fun g => congrArg Move.apex ((onMove V M A E data f).natural g)⟩, fun _ => trivial⟩, ?_, ?_⟩
  · exact DiagramHypercovers.diagramExt J fun i => ((onMove V M A E data f).component i).readsLeft.trans (C.then_id _)
  · exact DiagramHypercovers.diagramExt J fun i => ((onMove V M A E data f).component i).readsRight.trans (C.then_id _)

/-- A strict normalizer on pointwise coarse roofs with fixed moving
    exterior diagrams. Every output denominator is strongly marked. -/
def functor : Functor (roofs M A E) (roofs V A E) where
  obj := object V M A E data
  map := arrow V M A E data
  map_id r := by
    apply Cocycle.Refinement.ext
    apply DiagramHypercovers.diagramExt J
    intro i
    exact congrArg Move.apex ((MovingRoofs.normalize V M data).map_id ((fromDiagram M A E r).obj i))
  map_comp f g := by
    apply Cocycle.Refinement.ext
    apply DiagramHypercovers.diagramExt J
    intro i
    have reads : (refinement M A E ((roofs M A E).thenDo f g)).component i =
        (Coarse M).thenDo ((refinement M A E f).component i) ((refinement M A E g).component i) :=
      Move.ext (C.id_then _).symm (C.id_then _).symm rfl
    exact (congrArg (fun q => ((MovingRoofs.normalize V M data).map q).apex) reads).trans
      (congrArg Move.apex ((MovingRoofs.normalize V M data).map_comp ((refinement M A E f).component i)
        ((refinement M A E g).component i)))


variable (keeps : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)

/-- The actual original normalization unit in every moving row,
    with unchanged exterior diagrams. -/
def unit : Transformation (Nerve.identity (roofs V A E)) ((widen V M A E keeps).comp (functor V M A E data)) where
  component r := by
    let atRow (i : J.Obj) := (MovingRoofs.unitStrong V M keeps data).component ((fromDiagram V A E r).obj i)
    refine ⟨⟨⟨fun i => (atRow i).apex, ?_⟩, fun _ => trivial⟩, ?_, ?_⟩
    · intro i j f
      exact congrArg Move.apex ((MovingRoofs.unitStrong V M keeps data).natural ((fromDiagram V A E r).map f))
    · exact DiagramHypercovers.diagramExt J fun i => (atRow i).readsLeft.trans (C.then_id _)
    · exact DiagramHypercovers.diagramExt J fun i => (atRow i).readsRight.trans (C.then_id _)
  natural f := by
    apply Cocycle.Refinement.ext
    apply DiagramHypercovers.diagramExt J
    intro i
    exact congrArg Move.apex ((MovingRoofs.unitStrong V M keeps data).natural ((refinement V A E f).component i))

end
end SyntacticCwF.Hammock.MovingRoofNormalization
