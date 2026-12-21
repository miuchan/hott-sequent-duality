import CubicalSignatureSimplicialDiagramMapping

namespace NatCubical.Glue.Sections.SignatureSimplicialDiagramChartImages

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} {I : Type u} {H F G : Diagram.{u,u} C}
  {charts : I → Diagram.{u,u} C} (route : ∀ i, Transformation (charts i) H)

private abbrev Covered (Y : C.Obj) {n : Nat} (x : (H.obj Y).grade n) :=
  ∃ i, ∃ a : ((charts i).obj Y).grade n, ((route i).component Y).apply a = x

/-- The union of the literal images of a family of strict diagrams. -/
def image : Diagram.{u,u} C where
  obj Y :=
    { grade n := {x : (H.obj Y).grade n // Covered route Y x}
      restrict a x := ⟨(H.obj Y).restrict a x.val, by
        obtain ⟨i, name, same⟩ := x.property
        exact ⟨i, ((charts i).obj Y).restrict a name, (((route i).component Y).natural a name).trans
          (congrArg ((H.obj Y).restrict a) same)⟩⟩
      ident x := Subtype.ext ((H.obj Y).ident x.val)
      comp a b x := Subtype.ext ((H.obj Y).comp a b x.val) }
  map f := ⟨fun x => ⟨(H.map f).apply x.val, by
    obtain ⟨i, name, same⟩ := x.property
    exact ⟨i, ((charts i).map f).apply name,
      (congrArg (fun t => t.apply name) ((route i).natural f)).trans (congrArg (H.map f).apply same)⟩⟩,
    fun a x => Subtype.ext ((H.map f).natural a x.val)⟩
  map_id Y := Simplicial.Map.ext fun x => Subtype.ext (congrArg (fun t => t.apply x.val) (H.map_id Y))
  map_comp f g := Simplicial.Map.ext fun x => Subtype.ext (congrArg (fun t => t.apply x.val) (H.map_comp f g))

def includeImage : Transformation (image route) H :=
  ⟨fun _ => ⟨Subtype.val, fun _ _ => rfl⟩, fun _ => rfl⟩

def intoImage (i : I) : Transformation (charts i) (image route) :=
  ⟨fun Y => ⟨fun x => ⟨((route i).component Y).apply x, ⟨i, x, rfl⟩⟩,
    fun a x => Subtype.ext (((route i).component Y).natural a x)⟩,
    fun f => Simplicial.Map.ext fun x => Subtype.ext (congrArg (fun t => t.apply x) ((route i).natural f))⟩

variable (chosen : ∀ i, Transformation (charts i) F)

/-- Exact agreement both within one chart fibre and between chart
    sheets. -/
abbrev Agree := ∀ (Y : C.Obj) {n : Nat} (i j : I) (a : ((charts i).obj Y).grade n) (b : ((charts j).obj Y).grade n),
  ((route i).component Y).apply a = ((route j).component Y).apply b →
    ((chosen i).component Y).apply a = ((chosen j).component Y).apply b

private def indexAt {Y : C.Obj} {n : Nat} (x : ((image route).obj Y).grade n) : I :=
  Classical.choose x.property

private def nameAt {Y : C.Obj} {n : Nat} (x : ((image route).obj Y).grade n) : ((charts (indexAt route x)).obj Y).grade n :=
  Classical.choose (Classical.choose_spec x.property)

private theorem nameAt_reads {Y : C.Obj} {n : Nat} (x : ((image route).obj Y).grade n) :
    ((route (indexAt route x)).component Y).apply (nameAt route x) = x.val :=
  Classical.choose_spec (Classical.choose_spec x.property)

private def value (Y : C.Obj) {n : Nat} (x : ((image route).obj Y).grade n) : (F.obj Y).grade n :=
  ((chosen (indexAt route x)).component Y).apply (nameAt route x)

variable (same : Agree route chosen)

include same in
private theorem value_reads (Y : C.Obj) {n : Nat} (x : ((image route).obj Y).grade n)
    (i : I) (name : ((charts i).obj Y).grade n) (reads : ((route i).component Y).apply name = x.val) :
    value route chosen Y x = ((chosen i).component Y).apply name :=
  same Y (indexAt route x) i (nameAt route x) name ((nameAt_reads route x).trans reads.symm)

/-- Maps on chart sheets with exact agreement over all collisions
    give one strict natural map on their literal union of images. -/
def glue : Transformation (image route) F where
  component Y := ⟨value route chosen Y, fun a x => by
    let i := indexAt route x
    let b := nameAt route x
    exact (value_reads route chosen same Y ((image route).obj Y |>.restrict a x) i
      (((charts i).obj Y).restrict a b)
      ((((route i).component Y).natural a b).trans (congrArg ((H.obj Y).restrict a) (nameAt_reads route x)))).trans
        (((chosen i).component Y).natural a b)⟩
  natural {Y Z} f := by
    apply Simplicial.Map.ext
    intro n x
    let i := indexAt route x
    let b := nameAt route x
    exact (value_reads route chosen same Z ((image route).map f |>.apply x) i (((charts i).map f).apply b)
      ((congrArg (fun t => t.apply b) ((route i).natural f)).trans (congrArg (H.map f).apply (nameAt_reads route x)))).trans
        (congrArg (fun t => t.apply b) ((chosen i).natural f))

theorem glue_reads (i : I) : compose (intoImage route i) (glue route chosen same) = chosen i :=
  transformation_ext fun Y => Simplicial.Map.ext fun x => value_reads route chosen same Y _ i x rfl

theorem glue_over (move : Transformation F G) (base : Transformation H G)
    (over : ∀ i, compose (chosen i) move = compose (route i) base) :
    compose (glue route chosen same) move = compose (includeImage route) base :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    (congrArg (fun t => (t.component Y).apply (nameAt route x)) (over (indexAt route x))).trans
      (congrArg (base.component Y).apply (nameAt_reads route x))

end
end NatCubical.Glue.Sections.SignatureSimplicialDiagramChartImages
