import CubicalSignatureRoofLocalizedRepresentable
import SyntacticCwFHammockComponentActions
import CubicalSignatureSimplicialHomotopyCategory

namespace NatCubical.Glue.Sections.SignatureRoofComponentFractions

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection
open RoofNerves
open SignatureCocycleNerveInitiality (constant)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHomotopyCategory.Homotopy (precompose)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureRoofLocalizedRepresentable (roofs)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

abbrev L := Localization.category M.weak
abbrev Q := Localization.includeMaps M.weak
private abbrev roof (Y : C.Obj) := Cocycle.category M.weak X Y

/-- A strict roof contributes its literal zero-simplex, with both
    original legs. -/
def ofRoof {Y : C.Obj} (r : (roof M X Y).Obj) : Components.Points (Simplicial.nerve (roof M X Y)) :=
  Components.classOf ((Simplicial.vertex r).apply (n := 0) PUnit.unit)

def graphRoof {Y : C.Obj} (f : C.Hom X Y) : (roof M X Y).Obj := ⟨X, C.id X, f, M.identity X⟩

private theorem edgeClasses {D : SortCategory.{u,u}} {a b : D.Obj} (f : D.Hom a b) :
    Components.classOf ((Simplicial.vertex a).apply (n := 0) PUnit.unit) =
      Components.classOf ((Simplicial.vertex b).apply (n := 0) PUnit.unit) := by
  let F := constant D D a
  let G := constant D D b
  let step : Transformation F G := ⟨fun _ => f, fun _ => (D.id_then _).trans (D.then_id _).symm⟩
  let start := Simplicial.vertex (D := D) a
  exact Components.of_homotopy (precompose (Simplicial.nerveHomotopy (Nerve.transformationHomotopy step)) start)

/-- Every strict refinement gives equality of roof components. -/
theorem refinement {Y : C.Obj} {r s : (roof M X Y).Obj} (f : (roof M X Y).Hom r s) :
    ofRoof M X r = ofRoof M X s := edgeClasses f

/-- At vertices, evaluate the original denominator backwards and
    the original numerator forwards. -/
def fraction {Y : C.Obj} (r : (roof M X Y).Obj) : (L M).Hom X Y :=
  (L M).thenDo (Localization.inverts M.weak r.left r.cover).inv ((Q M).map r.right)

private theorem fraction_refinement {Y : C.Obj} {r s : (roof M X Y).Obj} (f : (roof M X Y).Hom r s) :
    fraction M X r = fraction M X s := by
  let L := L M
  let Q := Q M
  let i := Localization.inverts M.weak r.left r.cover
  let j := Localization.inverts M.weak s.left s.cover
  have left : L.thenDo (Q.map f.value) (Q.map s.left) = Q.map r.left :=
    (Q.map_comp _ _).symm.trans (congrArg Q.map f.left)
  have right : L.thenDo (Q.map f.value) (Q.map s.right) = Q.map r.right :=
    (Q.map_comp _ _).symm.trans (congrArg Q.map f.right)
  have cross : L.thenDo i.inv (Q.map f.value) = j.inv := by
    apply Inverse.cancel_right j
    exact (L.assoc _ _ _).trans ((congrArg (L.thenDo i.inv) left).trans (i.inv_forward.trans j.inv_forward.symm))
  exact (congrArg (L.thenDo i.inv) right.symm).trans ((L.assoc _ _ _).symm.trans
    (congrArg (fun a => L.thenDo a (Q.map s.right)) cross))

/-- The fraction is constant along all original strict refinements,
    hence reads the actual roof component. -/
def read (Y : C.Obj) : Components.Points (Simplicial.nerve (roof M X Y)) → (L M).Hom X Y :=
  Quot.lift (fun v => fraction M X (v.obj 0)) (fun _ _ edge => by
    obtain ⟨line, low, high⟩ := edge
    have a := congrArg (fun p : Nerve.Simplex (roof M X Y) 0 => p.obj 0) low
    have b := congrArg (fun p : Nerve.Simplex (roof M X Y) 0 => p.obj 0) high
    exact (congrArg (fraction M X) a).symm.trans
      ((fraction_refinement M X (line.map ⟨by decide⟩)).trans (congrArg (fraction M X) b)))

@[simp] theorem read_ofRoof {Y : C.Obj} (r : (roof M X Y).Obj) :
    read M X Y (ofRoof M X r) = fraction M X r := rfl

@[simp] theorem fraction_graph {Y : C.Obj} (f : C.Hom X Y) :
    fraction M X (graphRoof M X f) = (Q M).map f := by
  let L := L M
  let a := Localization.inverts M.weak (C.id X) (M.identity X)
  have same := a.inv_of_id ((Q M).map_id X)
  exact (congrArg (fun p => L.thenDo p ((Q M).map f)) same).trans (L.id_then _)

private theorem read_post {A B : C.Obj} (a : C.Hom A B)
    (s : Components.Points (Simplicial.nerve (roof M X A))) :
    read M X B (Components.mapClasses ((roofs M X).map a) s) =
      (L M).thenDo (read M X A s) ((Q M).map a) := by
  induction s using Quot.inductionOn with
  | _ r =>
    let i := Localization.inverts M.weak (r.obj 0).left (r.obj 0).cover
    change (L M).thenDo i.inv ((Q M).map (C.thenDo (r.obj 0).right a)) = _
    exact (congrArg ((L M).thenDo i.inv) ((Q M).map_comp _ _)).trans ((L M).assoc _ _ _).symm

private abbrev strict := (roofs M X).comp Components.simplicialComponents

variable (locality : ∀ {A B} (f : C.Hom A B), M.weak f →
  Inverse (nativeRealization.functor.map ((roofs M X).map f)))

/-- Locality of the original target action, with no assumption of
    all marked pullbacks, extends its component action to words. -/
def action : Functor (L M) Components.PointTypes :=
  Localization.descend M.weak (strict M X) (fun f mark => Components.classesInverse _ (locality f mark))

/-- The covariant hom functor from the original source in the word
    localization. -/
def represented : Functor (L M) Components.PointTypes where
  obj Y := (L M).Hom X Y
  map a r := (L M).thenDo r a
  map_id _ := funext (fun r => (L M).then_id r)
  map_comp _ _ := funext (fun _ => ((L M).assoc _ _ _).symm)

private def comparison : Transformation (action M X locality) (represented M X) :=
  Localization.transformation M.weak (read M X) (fun a => funext (read_post M X a))

/-- Name a localized word by acting on the literal identity roof. -/
def name {Y : C.Obj} (f : (L M).Hom X Y) : Components.Points (Simplicial.nerve (roof M X Y)) :=
  (action M X locality).map f (ofRoof M X (graphRoof M X (C.id X)))

/-- Reading the named word gives back the full original word in the
    ordinary localization, not just a chosen fraction. -/
theorem read_name {Y : C.Obj} (f : (L M).Hom X Y) : read M X Y (name M X locality f) = f := by
  have origin : read M X X (ofRoof M X (graphRoof M X (C.id X))) = (L M).id X :=
    (fraction_graph M X (C.id X)).trans ((Q M).map_id X)
  exact (congrArg (fun g => g (ofRoof M X (graphRoof M X (C.id X)))) ((comparison M X locality).natural f)).trans
    ((congrArg (fun a => (L M).thenDo a f) origin).trans ((L M).id_then f))

private theorem name_fraction {Y : C.Obj} (r : (roof M X Y).Obj) : name M X locality (fraction M X r) = ofRoof M X r := by
  let A := action M X locality
  let i := Localization.inverts M.weak r.left r.cover
  let middle : (roof M X r.apex).Obj := ⟨r.apex, r.left, C.id r.apex, r.cover⟩
  let both : (roof M X X).Obj := ⟨r.apex, r.left, r.left, r.cover⟩
  have first : A.map ((Q M).map r.left) (ofRoof M X middle) = ofRoof M X both :=
    congrArg (ofRoof M X) ((by
      obtain ⟨s, left, right, mark⟩ := r
      change (⟨s, left, C.thenDo (C.id s) left, mark⟩ : (roof M X X).Obj) = _
      exact congrArg (fun l => (⟨s, left, l, mark⟩ : (roof M X X).Obj)) (C.id_then left)) :
      ((SignatureMarkedRoofTargetChange.post M.weak X r.left).obj middle) = both)
  have target : ofRoof M X both = ofRoof M X (graphRoof M X (C.id X)) :=
    refinement M X ⟨r.left, C.then_id _, C.then_id _⟩
  have chosen : A.map i.inv (ofRoof M X (graphRoof M X (C.id X))) = ofRoof M X middle :=
    (congrArg (A.map i.inv) (first.trans target).symm).trans
      (congrArg (fun a => a (ofRoof M X middle)) (mapInverse A i).forward_inv |>.trans
        (congrArg (fun a => a (ofRoof M X middle)) (A.map_id _)))
  have last : A.map ((Q M).map r.right) (ofRoof M X middle) = ofRoof M X r :=
    congrArg (ofRoof M X) ((by
      obtain ⟨s, left, right, mark⟩ := r
      change (⟨s, left, C.thenDo (C.id s) right, mark⟩ : (roof M X Y).Obj) = _
      exact congrArg (fun l => (⟨s, left, l, mark⟩ : (roof M X Y).Obj)) (C.id_then right)) :
      ((SignatureMarkedRoofTargetChange.post M.weak X r.right).obj middle) = r)
  exact (congrArg (fun a => a (ofRoof M X (graphRoof M X (C.id X)))) (A.map_comp i.inv ((Q M).map r.right))).trans
    ((congrArg (A.map ((Q M).map r.right)) chosen).trans last)

private theorem roof_at_zero {Y : C.Obj} (v : Nerve.Simplex (roof M X Y) 0) :
    (Simplicial.vertex (v.obj 0)).apply (n := 0) PUnit.unit = v := by
  have singleton (i : Fin 1) : i = 0 := Fin.ext (by have bound := i.isLt; omega)
  have obj (i : Fin 1) : (v.obj 0) = v.obj i := congrArg v.obj (singleton i).symm
  apply Functor.ext_pointwise obj
  intro i j f
  have si : i = 0 := singleton i
  have sj : j = 0 := singleton j
  subst i j
  have sf : f = (Nerve.ordinal 0).id 0 := Subsingleton.elim _ _
  subst f
  exact heq_of_eq (v.map_id 0).symm

/-- Every original whole roof vertex is recovered at the level of
    components by acting with its fraction on the original identity. -/
theorem name_read {Y : C.Obj} (v : Components.Points (Simplicial.nerve (roof M X Y))) :
    name M X locality (read M X Y v) = v := by
  induction v using Quot.inductionOn with
  | _ v => exact (name_fraction M X locality (v.obj 0)).trans (congrArg Components.classOf (roof_at_zero M X v))

/-- The actual components of the original full roof nerve are the
    arrows of the ordinary localization, by exact fraction readback.
    Only locality of target change is required. -/
def readInverse (Y : C.Obj) : Inverse (E := Components.PointTypes) (read M X Y) :=
  ⟨name M X locality, funext (name_read M X locality), funext (read_name M X locality)⟩

end
end NatCubical.Glue.Sections.SignatureRoofComponentFractions
