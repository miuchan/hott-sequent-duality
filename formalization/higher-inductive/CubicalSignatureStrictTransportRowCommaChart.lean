import CubicalSignatureMarkedRowFibreReduction

namespace NatCubical.Glue.Sections.SignatureStrictTransportRowCommaChart

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open GuardedCarrierReflection
open RoofNerves
open SyntacticCwF.Hammock (Marking)
open SignatureMarkedRowCartesianLifts
  (baseArrow baseArrow_comp objectRead marked_of_reads rowProjection pullbackMarking transformation_ext)
open SignatureMarkedRowFibreReduction (fibre onStrictFibre)

universe u j

noncomputable section

variable {A C D : SortCategory.{u,u}} {J : SortCategory.{j,j}}
  (p : Functor D A) (F : Functor C D) (M : Marking A) (source : Functor J D)

private abbrev q := F.comp p
private abbrev base := source.comp p
private abbrev pRows := rowProjection p M J
private abbrev qRows := rowProjection (q p F) M J
private abbrev onRows := SignatureMarkedDiagramRows.map J (pullbackMarking (q p F) M) (pullbackMarking p M)
  F (fun _ good => good)

abbrev actual := MarkedComma.category (onStrictFibre (pRows p M (J := J)) (onRows p F M) (base p source))
  (⟨source, rfl⟩ : (fibre (pRows p M (J := J)) (base p source)).Obj)

private theorem read_components {E : SortCategory.{u,u}} (r : Functor E A)
    {X Y : Functor J E} {U V : Functor J A} (readX : X.comp r = U) (readY : Y.comp r = V)
    (f : SignatureMarkedDiagramRows.Move J (pullbackMarking r M) X Y) (i : J.Obj) :
    (baseArrow (rowProjection r M J) readX readY f).component i =
      baseArrow r (objectRead r readX i) (objectRead r readY i) (f.component i) := by
  cases readX
  cases readY
  rfl

private theorem move_ext {E : SortCategory.{u,u}} {N : Marking E} {X Y : Functor J E}
    {f g : SignatureMarkedDiagramRows.Move J N X Y} (same : ∀ i, f.component i = g.component i) :
    f = g := by
  have read := transformation_ext same
  cases f
  cases g
  cases read
  rfl

/-- Unpack the fixed earlier row condition into its object and
pointwise earlier-identity route fields. The horizontal line
diagram is still the whole original ordinal diagram. -/
structure Object where
  diagram : Functor J C
  held : diagram.comp (q p F) = base p source
  route : Transformation source (diagram.comp F)
  routeOld : ∀ i, baseArrow p (X := source.obj i) (Y := F.obj (diagram.obj i))
    rfl (objectRead (q p F) held i) (route.component i) = A.id ((base p source).obj i)

structure Move (X Y : Object p F source) where
  diagram : Transformation X.diagram Y.diagram
  route : ∀ i, D.thenDo (X.route.component i) (F.map (diagram.component i)) = Y.route.component i

theorem Move.ext {X Y : Object p F source} {f g : Move p F source X Y}
    (same : ∀ i, f.diagram.component i = g.diagram.component i) : f = g := by
  have read := transformation_ext same
  cases f
  cases g
  cases read
  rfl

def category : SortCategory.{max u j,max u j} where
  Obj := Object p F source
  Hom := Move p F source
  id X := ⟨⟨fun i => C.id (X.diagram.obj i),
    fun f => (C.then_id (X.diagram.map f)).trans (C.id_then (X.diagram.map f)).symm⟩,
    fun i => (congrArg (D.thenDo (X.route.component i)) (F.map_id _)).trans (D.then_id _)⟩
  thenDo {X _Y _Z} f g := ⟨LocalizedEquivalence.compose f.diagram g.diagram, fun i =>
    (congrArg (D.thenDo (X.route.component i)) (F.map_comp _ _)).trans
      ((D.assoc _ _ _).symm.trans
        ((congrArg (fun h => D.thenDo h (F.map (g.diagram.component i))) (f.route i)).trans (g.route i)))⟩
  id_then _ := Move.ext p F source fun _ => C.id_then _
  then_id _ := Move.ext p F source fun _ => C.then_id _
  assoc _ _ _ := Move.ext p F source fun _ => C.assoc _ _ _

/-- The earlier identity of every refinement follows from the
original route triangle. The kept base diagram is arbitrary. -/
theorem moveOld {X Y : (category p F source).Obj} (f : (category p F source).Hom X Y) (i : J.Obj) :
    baseArrow (q p F) (X := X.diagram.obj i) (Y := Y.diagram.obj i)
      (objectRead (q p F) X.held i) (objectRead (q p F) Y.held i) (f.diagram.component i) =
      A.id ((base p source).obj i) := by
  let old := baseArrow (q p F) (X := X.diagram.obj i) (Y := Y.diagram.obj i)
      (objectRead (q p F) X.held i) (objectRead (q p F) Y.held i) (f.diagram.component i)
  have factor := baseArrow_comp p (X := source.obj i) (Y := F.obj (X.diagram.obj i)) (Z := F.obj (Y.diagram.obj i))
    rfl (objectRead (q p F) X.held i) (objectRead (q p F) Y.held i) (X.route.component i) (F.map (f.diagram.component i))
  have read := congrArg (baseArrow p (X := source.obj i) (Y := F.obj (Y.diagram.obj i))
    rfl (objectRead (q p F) Y.held i)) (f.route i)
  exact (A.id_then old).symm.trans ((congrArg (fun a => A.thenDo a old) (X.routeOld i)).symm.trans
    (factor.symm.trans (read.trans (Y.routeOld i))))

/-- Read the actual vertical arrows and the entire natural route
from the strict fibre comma. -/
def read : Functor (actual p F M source) (category p F source) where
  obj X := ⟨X.model.val, X.model.property, X.route.val.toTransformation, fun i =>
    (read_components M p rfl X.model.property X.route.val i).symm.trans (congrArg (fun m => m.component i) X.route.property)⟩
  map f := ⟨f.val.val.toTransformation, fun i => congrArg (fun m => m.val.component i) f.property⟩
  map_id _ := Move.ext p F source fun _ => rfl
  map_comp _ _ := Move.ext p F source fun _ => rfl

private def writeRoute (X : Object p F source) :
    (fibre (pRows p M (J := J)) (base p source)).Hom ⟨source, rfl⟩ ⟨X.diagram.comp F, X.held⟩ := by
  let r : SignatureMarkedDiagramRows.Move J (pullbackMarking p M) source (X.diagram.comp F) :=
    ⟨X.route, fun i => marked_of_reads p M rfl (objectRead (q p F) X.held i)
      ((X.routeOld i).symm ▸ M.identity ((base p source).obj i))⟩
  exact ⟨r, move_ext fun i => (read_components M p rfl X.held r i).trans (X.routeOld i)⟩

private def writeMove {X Y : Object p F source} (f : Move p F source X Y) :
    (fibre (qRows p F M (J := J)) (base p source)).Hom ⟨X.diagram, X.held⟩ ⟨Y.diagram, Y.held⟩ := by
  let r : SignatureMarkedDiagramRows.Move J (pullbackMarking (q p F) M) X.diagram Y.diagram :=
    ⟨f.diagram, fun i => marked_of_reads (q p F) M (objectRead (q p F) X.held i) (objectRead (q p F) Y.held i)
      ((moveOld p F source f i).symm ▸ M.identity ((base p source).obj i))⟩
  exact ⟨r, move_ext fun i => (read_components M (q p F) X.held Y.held r i).trans (moveOld p F source f i)⟩

/-- Write back all original row marking and strict identity
proofs, determined by the unpacked route and refinement. -/
def write : Functor (category p F source) (actual p F M source) where
  obj X := ⟨⟨X.diagram, X.held⟩, writeRoute p F M source X⟩
  map f := ⟨writeMove p F M source f, Subtype.ext (move_ext fun i => f.route i)⟩
  map_id _ := Subtype.ext (Subtype.ext (move_ext fun _ => rfl))
  map_comp _ _ := Subtype.ext (Subtype.ext (move_ext fun _ => rfl))

theorem read_write : (read p F M source).comp (write p F M source) = Nerve.identity _ := rfl
theorem write_read : (write p F M source).comp (read p F M source) = Nerve.identity _ := rfl

end
end NatCubical.Glue.Sections.SignatureStrictTransportRowCommaChart
