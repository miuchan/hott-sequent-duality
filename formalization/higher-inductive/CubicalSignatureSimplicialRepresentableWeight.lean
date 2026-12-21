import CubicalSignatureSimplicialLastVertex
import CubicalSignatureSimplicialDiagramMapping

namespace NatCubical.Glue.Sections.SignatureSimplicialRepresentableWeight

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram)
open SignatureSimplicialLastVertex (category shape arrow arrow_ext)

universe u

/-- A simplicial indexing set whose simplices represent original
    objects. A restriction supplies a strict arrow between the
    represented objects. Surjective restrictions are invertible. -/
structure Weight (C : SortCategory.{u,u}) where
  shapes : Simplicial.{u}
  sources : Functor (category shapes) C
  degeneracy : ∀ {x y : (category shapes).Obj} (f : (category shapes).Hom x y),
    Function.Surjective (shape shapes f).value → Inverse (sources.map f)

variable {C : SortCategory.{u,u}} (W : Weight C)

abbrev source {n : Nat} (x : W.shapes.grade n) := W.sources.obj ⟨n, x⟩

def sourceArrow {m n : Nat} (a : Nerve.OrdinalMap m n) (x : W.shapes.grade n) :
    (category W.shapes).Hom ⟨m, W.shapes.restrict a x⟩ ⟨n, x⟩ := arrow W.shapes a rfl

def tail {m n : Nat} (a : Nerve.OrdinalMap m n) (x : W.shapes.grade n) : C.Hom (source W (W.shapes.restrict a x)) (source W x) :=
  W.sources.map (sourceArrow W a x)

def tailInverse {m n : Nat} (a : Nerve.OrdinalMap m n) (x : W.shapes.grade n) (onto : Function.Surjective a.value) :
    Inverse (tail W a x) := W.degeneracy (sourceArrow W a x) onto

abbrev Simplex (Y : C.Obj) (n : Nat) := Σ s : W.shapes.grade n, C.Hom (source W s) Y

def restrict {Y : C.Obj} {m n : Nat} (a : Nerve.OrdinalMap m n) (x : Simplex W Y n) : Simplex W Y m :=
  ⟨W.shapes.restrict a x.1, C.thenDo (tail W a x.1) x.2⟩

private theorem map_heq {T : SortCategory} (F : Functor T C) {a b z : T.Obj}
    {left : T.Hom a z} {right : T.Hom b z} (same : a = b) (reads : HEq left right) :
    HEq (F.map left) (F.map right) := by cases same; cases eq_of_heq reads; exact HEq.rfl

private theorem left_heq {A B Z Y : C.Obj} (e : A = B) {f : C.Hom A Z} {g : C.Hom B Z} (same : HEq f g)
    (next : C.Hom Z Y) : HEq (C.thenDo f next) (C.thenDo g next) := by cases e; cases eq_of_heq same; exact HEq.rfl

private theorem simplex_eq {n : Nat} {x y : W.shapes.grade n} (same : x = y) :
    (⟨n, x⟩ : (category W.shapes).Obj) = ⟨n, y⟩ := congrArg (fun s => (⟨n, s⟩ : (category W.shapes).Obj)) same

private theorem arrows_heq {m n : Nat} {x x' : W.shapes.grade m} {y : W.shapes.grade n} (same : x = x')
    {a : (category W.shapes).Hom ⟨m, x⟩ ⟨n, y⟩} {b : (category W.shapes).Hom ⟨m, x'⟩ ⟨n, y⟩}
    (reads : shape W.shapes a = shape W.shapes b) : HEq a b := by
  cases same
  exact heq_of_eq (arrow_ext W.shapes reads)

private theorem tail_id {n : Nat} (x : W.shapes.grade n) :
    HEq (tail W (Nerve.OrdinalMap.identity n) x) (C.id (source W x)) :=
  (map_heq W.sources (simplex_eq W (W.shapes.ident x)) (arrows_heq W (W.shapes.ident x) rfl)).trans
    (heq_of_eq (W.sources.map_id _))

private theorem tail_comp {l m n : Nat} (a : Nerve.OrdinalMap l m) (b : Nerve.OrdinalMap m n)
    (x : W.shapes.grade n) :
    HEq (C.thenDo (tail W a (W.shapes.restrict b x)) (tail W b x)) (tail W (a.comp b) x) := by
  let f := sourceArrow W a (W.shapes.restrict b x)
  let g := sourceArrow W b x
  exact (heq_of_eq (W.sources.map_comp f g).symm).trans
    (map_heq W.sources (simplex_eq W (W.shapes.comp a b x)) (arrows_heq W (W.shapes.comp a b x) rfl))
private theorem restrict_id {Y : C.Obj} {n : Nat} (x : Simplex W Y n) : restrict W (Nerve.OrdinalMap.identity n) x = x :=
  Sigma.ext (W.shapes.ident x.1) ((left_heq (congrArg (source W) (W.shapes.ident x.1)) (tail_id W x.1) x.2).trans
    (heq_of_eq (C.id_then _)))

private theorem restrict_comp {Y : C.Obj} {l m n : Nat} (a : Nerve.OrdinalMap l m) (b : Nerve.OrdinalMap m n)
    (x : Simplex W Y n) : restrict W a (restrict W b x) = restrict W (a.comp b) x :=
  Sigma.ext (W.shapes.comp a b x.1) ((heq_of_eq (C.assoc _ _ _).symm).trans
    (left_heq (congrArg (source W) (W.shapes.comp a b x.1)) (tail_comp W a b x.1) x.2))

/-- In each degree, the represented diagram is the disjoint sum of
    original covariant homs, one for each indexing simplex. -/
def space (Y : C.Obj) : Simplicial.{u} := ⟨Simplex W Y, restrict W, restrict_id W, restrict_comp W⟩

def post {Y Z : C.Obj} (f : C.Hom Y Z) : Simplicial.Map (space W Y) (space W Z) :=
  ⟨fun x => ⟨x.1, C.thenDo x.2 f⟩, fun _ x => Sigma.ext rfl (heq_of_eq (C.assoc _ x.2 f))⟩

def diagram : Diagram.{u,u} C where
  obj := space W
  map := post W
  map_id _ := Simplicial.Map.ext fun x => Sigma.ext rfl (heq_of_eq (C.then_id x.2))
  map_comp _ _ := Simplicial.Map.ext fun _ => Sigma.ext rfl (heq_of_eq (C.assoc _ _ _).symm)

end NatCubical.Glue.Sections.SignatureSimplicialRepresentableWeight
