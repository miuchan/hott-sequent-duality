import CubicalSignatureQuillenLargeFibre
import CubicalSignatureSimplicialStrictFibreComparison
import CubicalSignatureRoofPostLocalization
import CubicalSignatureGraphRoofPostcomparison

namespace NatCubical.Glue.Sections.SignatureMarkedRoofOverComma

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Inverse)
open RoofNerves
open GuardedCarrierReflection
open SignatureCocycleNerveInitiality (Contraction)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.QuillenB (fibre transport resolution realizedResolution)
open SyntacticCwF.QuillenB.Large (baseNerve strictVertexChart strictVertexChartInverse realizedCommaFibre)
open SignatureSimplicialFibreFromBaseVertex (strictToHomotopy)
open SignatureSimplicialStrictFibreComparison (mapAt strictMapAt strictMapAt_reads strict_commutesAt realizedAtInverse)
open SignatureGraphRoofPostcomparison (render)

universe u

noncomputable section

variable {C D : SortCategory.{u,u}} (marks : ∀ {A B : C.Obj}, C.Hom A B → Prop) (X : C.Obj)

structure Covered where
  apex : C.Obj
  name : C.Hom apex X
  marked : marks name

/-- The actual marked arrows into the original roof source, with all
    their strict triangle refinements. -/
def category : SortCategory.{u,u} where
  Obj := Covered marks X
  Hom A B := {h : C.Hom A.apex B.apex // C.thenDo h B.name = A.name}
  id A := ⟨C.id A.apex, C.id_then _⟩
  thenDo f g := ⟨C.thenDo f.val g.val, (C.assoc _ _ _).trans
    ((congrArg (C.thenDo f.val) g.property).trans f.property)⟩
  id_then f := Subtype.ext (C.id_then f.val)
  then_id f := Subtype.ext (C.then_id f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)

/-- The over-comma of the apex projection at Y reads the original roof
    as a marked arrow into X and its arbitrary right arrow into Y. -/
def forget : Functor (category marks X) C where
  obj := Covered.apex
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

def terminalContraction (markedId : marks (C.id X)) : Contraction (category marks X) :=
  let point : (category marks X).Obj := ⟨X, C.id X, markedId⟩
  ⟨point, .step (Nerve.transformationHomotopy {
    component roof := ⟨roof.name, C.then_id _⟩
    natural move := Subtype.ext (move.property.trans (C.then_id _).symm) })⟩

variable (Y : C.Obj)

def toComma : Functor (Cocycle.category marks X Y) (fibre (forget marks X) Y) where
  obj roof := ⟨⟨roof.apex, roof.left, roof.cover⟩, roof.right⟩
  map move := ⟨⟨move.value, move.left⟩, move.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def fromComma : Functor (fibre (forget marks X) Y) (Cocycle.category marks X Y) where
  obj roof := ⟨roof.source.apex, roof.source.name, roof.route, roof.source.marked⟩
  map move := ⟨move.source.val, move.source.property, move.square⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem roof_comma : (toComma marks X Y).comp (fromComma marks X Y) = Nerve.identity _ := rfl

theorem comma_roof : (fromComma marks X Y).comp (toComma marks X Y) = Nerve.identity _ := rfl

variable {Y} {Z : C.Obj} (edge : C.Hom Y Z)

/-- Target change in the over-comma is literally postcomposition of the
    two-arrow original roofs. -/
theorem post_reads :
    (toComma marks X Y).comp (transport (forget marks X) edge) =
      (SignatureMarkedRoofTargetChange.post marks X edge).comp (toComma marks X Z) := rfl

def post_inverse (system : HypercoverSystem (D := C) marks)
    (invertible : Inverse ((GuardedCarrierReflection.Localization.includeMaps marks).map edge)) :
    Inverse (nativeRealization.nerveFunctor.map (transport (forget marks X) edge)) := by
  let E := nativeRealization.nerveFunctor
  let map := SignatureMarkedRoofTargetChange.post marks X edge
  let right := SignatureRoofPostLocalization.ofInverse marks X system edge invertible
  let roofInverse : Inverse (E.map map) :=
    ⟨E.map right.back, (E.map_comp map right.back).symm.trans
      ((nativeRealization.nerveZigzag right.before).trans (E.map_id _)),
      (E.map_comp right.back map).symm.trans ((nativeRealization.nerveZigzag right.after).trans (E.map_id _))⟩
  let change (V : C.Obj) : Inverse (E.map (toComma marks X V)) :=
    ⟨E.map (fromComma marks X V),
      (E.map_comp (toComma marks X V) (fromComma marks X V)).symm.trans
        ((congrArg E.map (roof_comma marks X V)).trans (E.map_id _)),
      (E.map_comp (fromComma marks X V) (toComma marks X V)).symm.trans
        ((congrArg E.map (comma_roof marks X V)).trans (E.map_id _))⟩
  have square := (E.map_comp (toComma marks X Y) (transport (forget marks X) edge)).symm.trans
    ((congrArg E.map (post_reads marks X edge)).trans (E.map_comp map (toComma marks X Z)))
  exact InvertibleSquare.bottom square.symm (change Y) (change Z) roofInverse

section Compare

variable (targetMarks : ∀ {A B : D.Obj}, D.Hom A B → Prop) (F : Functor C D)
  (keep : ∀ {A B} (f : C.Hom A B), marks f → targetMarks (F.map f))

/-- Transport the actual marked left arrow, without a new denominator. -/
def onCovered : Functor (category marks X) (category targetMarks (F.obj X)) where
  obj w := ⟨F.obj w.apex, F.map w.name, keep _ w.marked⟩
  map f := ⟨F.map f.val, (F.map_comp _ _).symm.trans (congrArg F.map f.property)⟩
  map_id _ := Subtype.ext (F.map_id _)
  map_comp _ _ := Subtype.ext (F.map_comp _ _)

theorem forget_reads :
    (onCovered marks X targetMarks F keep).comp (forget targetMarks (F.obj X)) = (forget marks X).comp F := rfl

def resolutionMap :
    Functor (resolution (forget marks X)) (resolution (forget targetMarks (F.obj X))) where
  obj pair := ⟨F.obj pair.base, (onCovered marks X targetMarks F keep).obj pair.source, F.map pair.route⟩
  map move := ⟨F.map move.base, (onCovered marks X targetMarks F keep).map move.source,
    (F.map_comp _ _).symm.trans ((congrArg F.map move.square).trans (F.map_comp _ _))⟩
  map_id _ := SyntacticCwF.QuillenB.Move.ext (F.map_id _) ((onCovered marks X targetMarks F keep).map_id _)
  map_comp f g := SyntacticCwF.QuillenB.Move.ext (F.map_comp _ _) ((onCovered marks X targetMarks F keep).map_comp f.source g.source)

/-- The global resolution map is over the original target functor. -/
theorem resolution_base :
    (Simplicial.nerveMap (resolutionMap marks X targetMarks F keep)).thenMap
      (SyntacticCwF.QuillenB.Large.baseNerve (forget targetMarks (F.obj X))) =
      (SyntacticCwF.QuillenB.Large.baseNerve (forget marks X)).thenMap (Simplicial.nerveMap F) := rfl

private def resolutionSource (marks : ∀ {A B : C.Obj}, C.Hom A B → Prop) (X : C.Obj) :
    Functor (resolution (forget marks X)) (category marks X) :=
  SyntacticCwF.QuillenB.source (forget marks X) (Nerve.identity C)

theorem resolution_source :
    (resolutionMap marks X targetMarks F keep).comp (resolutionSource targetMarks (F.obj X)) =
      (resolutionSource marks X).comp (onCovered marks X targetMarks F keep) := rfl

/-- The resolution comparison is inverted because both original
    covered-arrow categories contract to their identity roofs. -/
def resolution_inverse (markedId : marks (C.id X)) (targetId : targetMarks (D.id (F.obj X))) :
    Inverse (nativeRealization.nerveFunctor.map (resolutionMap marks X targetMarks F keep)) := by
  let E := nativeRealization.nerveFunctor
  let C' := category marks X
  let D' := category targetMarks (F.obj X)
  let covered := onCovered marks X targetMarks F keep
  let contract := nativeRealization.nervePoint (terminalContraction marks X markedId)
  let targetContract := nativeRealization.nervePoint (terminalContraction targetMarks (F.obj X) targetId)
  have reads := nativeRealization.pointNaturality covered
  have square := reads.trans ((SignatureSimplicialKanHomotopyCategory.category.then_id _).symm)
  have coverInv : Inverse (E.map covered) :=
    InvertibleSquare.top square contract targetContract
      ⟨_, SignatureSimplicialKanHomotopyCategory.category.id_then _, SignatureSimplicialKanHomotopyCategory.category.id_then _⟩
  let src := resolutionSource marks X
  let dst := resolutionSource targetMarks (F.obj X)
  let map := resolutionMap marks X targetMarks F keep
  have resolutionReads := (E.map_comp map dst).symm.trans
    ((congrArg E.map (resolution_source marks X targetMarks F keep)).trans (E.map_comp src covered))
  exact InvertibleSquare.top resolutionReads
    (realizedResolution (forget marks X) nativeRealization)
    (realizedResolution (forget targetMarks (F.obj X)) nativeRealization) coverInv

private def chart (Y : C.Obj) :=
  (Simplicial.nerveMap (toComma marks X Y)).thenMap (strictVertexChart (forget marks X) Y)

private def inverseToComma (Y : C.Obj) :
    Inverse (E := Simplicial.category) (Simplicial.nerveMap (toComma marks X Y)) :=
  ⟨Simplicial.nerveMap (fromComma marks X Y), rfl, rfl⟩

private abbrev coverNerve := Simplicial.nerveMap (resolutionMap marks X targetMarks F keep)
private abbrev functorNerve := Simplicial.nerveMap F
private abbrev sourceNerve := baseNerve (forget marks X)
private abbrev targetNerve := baseNerve (forget targetMarks (F.obj X))

private theorem vertex_read (Y : C.Obj) :
    (Simplicial.vertex Y).thenMap (functorNerve F) = Simplicial.vertex (F.obj Y) :=
  Simplicial.Map.ext fun _ => Functor.ext_pointwise (fun _ => rfl) (fun {_ _} _ => heq_of_eq (F.map_id Y))

private abbrev roofFunctor (Y : C.Obj) := render F marks targetMarks keep X Y

private theorem render_over_compare (Y : C.Obj) :
    ((toComma marks X Y).comp (SyntacticCwF.QuillenB.atVertex (forget marks X) (Nerve.identity C) Y)).comp
      (resolutionMap marks X targetMarks F keep) =
      ((roofFunctor marks X targetMarks F keep Y).comp (toComma targetMarks (F.obj X) (F.obj Y))).comp
        (SyntacticCwF.QuillenB.atVertex (forget targetMarks (F.obj X)) (Nerve.identity D) (F.obj Y)) :=
  Functor.ext_pointwise (fun _ => rfl) (fun {_ _} _ => heq_of_eq
    (SyntacticCwF.QuillenB.Move.ext (F.map_id Y) rfl))

private theorem chart_commutes (Y : C.Obj) :
    (chart marks X Y).thenMap
      (strictMapAt (sourceNerve marks X) (targetNerve X targetMarks F)
        (coverNerve marks X targetMarks F keep) (functorNerve F) (resolution_base marks X targetMarks F keep)
        (Simplicial.vertex Y) (vertex_read F Y)) =
      (Simplicial.nerveMap (roofFunctor marks X targetMarks F keep Y)).thenMap
        (chart targetMarks (F.obj X) (F.obj Y)) := by
  apply Simplicial.Map.ext
  intro n chain
  apply Subtype.ext
  refine (strictMapAt_reads _ _ _ _ _ _ _ _).trans (Prod.ext ?_ rfl)
  exact congrArg (fun map => Nerve.map map chain) (render_over_compare marks X targetMarks F keep Y)

private def incoming (Y : C.Obj) :=
  (chart marks X Y).thenMap (strictToHomotopy (sourceNerve marks X) (Simplicial.vertex Y))

private def incomingInverse (Y : C.Obj) (system : HypercoverSystem (D := C) marks)
    (saturated : ∀ {A B} (f : C.Hom A B),
      Inverse ((GuardedCarrierReflection.Localization.includeMaps marks).map f)) :
    Inverse (nativeRealization.functor.map (incoming marks X Y)) := by
  let transition := fun {A B} (edge : C.Hom A B) => post_inverse marks X edge system (saturated edge)
  change Inverse (nativeRealization.functor.map ((Simplicial.nerveMap (toComma marks X Y)).thenMap
    ((strictVertexChart (forget marks X) Y).thenMap
      (strictToHomotopy (sourceNerve marks X) (Simplicial.vertex Y)))))
  exact nativeRealization.composed
    (nativeRealization.strictInverse (Simplicial.nerveMap (toComma marks X Y)) (inverseToComma marks X Y).inv
      (inverseToComma marks X Y).forward_inv (inverseToComma marks X Y).inv_forward)
    (realizedCommaFibre (forget marks X) Y transition)

/-- When every arrow is already inverted by the original marking,
    an ordinary realized equivalence of the ambient categories proves
    equivalence on the actual original marked roof nerves. The proof uses
    the original marked cover categories, their exact over-comma charts,
    and the relative transitions of the original roof presentation. -/
def realizedRoofInverse (Y : C.Obj)
    (sourceCovers : HypercoverSystem (D := C) marks) (targetCovers : HypercoverSystem (D := D) targetMarks)
    (sourceSaturated : ∀ {A B} (f : C.Hom A B),
      Inverse ((GuardedCarrierReflection.Localization.includeMaps marks).map f))
    (targetSaturated : ∀ {A B} (f : D.Hom A B),
      Inverse ((GuardedCarrierReflection.Localization.includeMaps targetMarks).map f))
    (inverse : Inverse (nativeRealization.nerveFunctor.map F)) :
    Inverse (nativeRealization.nerveFunctor.map (roofFunctor marks X targetMarks F keep Y)) := by
  let r := nativeRealization.functor
  let point := Simplicial.vertex Y
  let nextPoint := Simplicial.vertex (F.obj Y)
  let p := sourceNerve marks X
  let q := targetNerve X targetMarks F
  let a := coverNerve marks X targetMarks F keep
  let b := functorNerve F
  let h := resolution_base marks X targetMarks F keep
  let front := incoming marks X Y
  let back := incoming targetMarks (F.obj X) (F.obj Y)
  let f := Simplicial.nerveMap (roofFunctor marks X targetMarks F keep Y)
  let map := mapAt p q a b h point (vertex_read F Y)
  have read : front.thenMap map = f.thenMap back :=
    (congrArg (fun next => (chart marks X Y).thenMap next)
      (strict_commutesAt p q a b h point (vertex_read F Y))).trans
        (congrArg (fun first => first.thenMap (strictToHomotopy q nextPoint))
          (chart_commutes marks X targetMarks F keep Y))
  have compare := (r.map_comp front map).symm.trans ((congrArg r.map read).trans (r.map_comp f back))
  exact InvertibleSquare.top compare.symm
    (incomingInverse marks X Y sourceCovers sourceSaturated)
    (incomingInverse targetMarks (F.obj X) (F.obj Y) targetCovers targetSaturated)
    (realizedAtInverse p q a b h point (vertex_read F Y)
      (resolution_inverse marks X targetMarks F keep (sourceCovers.identities X) (targetCovers.identities (F.obj X))) inverse)

end Compare
end
end NatCubical.Glue.Sections.SignatureMarkedRoofOverComma
