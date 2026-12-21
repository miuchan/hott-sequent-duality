import CubicalSignatureLocalizedRoofRefinements
import CubicalSignatureMarkedComma

namespace NatCubical.Glue.Sections.SignatureSelectedCocycleComparison

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection
open RoofLocalization (Functor)
open RoofNerves
open SignatureLocalizedRoofRefinements (StrictLift)

universe u v x y w z

noncomputable section

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}} (present : Functor S C)
  (marked : ∀ {A B}, C.Hom A B → Prop)

abbrev Image := LocalizedEquivalence.fullImage present.obj

abbrev ImageMark {A B : (Image present).Obj} (arrow : (Image present).Hom A B) : Prop := marked arrow

/-- Each geometric roof carries its actual source label for the apex.
    All three maps in a refinement belong to the ambient category. -/
abbrev Geometric (X Y : S.Obj) := Cocycle.category (D := Image present) (@ImageMark _ _ present marked) X Y

variable (weak : ∀ {A B}, S.Hom A B → Prop)

abbrev Original (X Y : S.Obj) := Cocycle.category (D := S) weak X Y

variable (agrees : ∀ {A B} (f : S.Hom A B), marked (present.map f) ↔ weak f)

section Render

variable {X Y : S.Obj}

def renderRoof (roof : (Original weak X Y).Obj) : (Geometric present marked X Y).Obj :=
  ⟨roof.apex, present.map roof.left, present.map roof.right, (agrees roof.left).mpr roof.cover⟩

def renderRefinement {first next : (Original weak X Y).Obj}
    (move : (Original weak X Y).Hom first next) :
    (Geometric present marked X Y).Hom (renderRoof present marked weak agrees first)
      (renderRoof present marked weak agrees next) :=
  ⟨present.map move.value,
    (present.map_comp _ _).symm.trans (congrArg present.map move.left),
    (present.map_comp _ _).symm.trans (congrArg present.map move.right)⟩

def render (X Y : S.Obj) : Functor (Original weak X Y) (Geometric present marked X Y) where
  obj := renderRoof present marked weak agrees
  map := renderRefinement present marked weak agrees
  map_id _ := Cocycle.Refinement.ext _ (present.map_id _)
  map_comp _ _ := Cocycle.Refinement.ext _ (present.map_comp _ _)

end Render

variable (strict : StrictLift present)

include strict in
private theorem reflect {X Y : S.Obj} {first next : S.Hom X Y} (same : present.map first = present.map next) :
    first = next :=
  (strict.recovers first).symm.trans ((congrArg strict.lift same).trans (strict.recovers next))

section Read

variable {X Y : S.Obj}

def readRoof (roof : (Geometric present marked X Y).Obj) : (Original weak X Y).Obj :=
  ⟨roof.apex, strict.lift roof.left, strict.lift roof.right, (agrees (strict.lift roof.left)).mp
    ((strict.reads roof.left).symm ▸ roof.cover)⟩

private theorem readTriangle {A B T : S.Obj} (move : (Image present).Hom A B)
    (left : (Image present).Hom A T) (right : (Image present).Hom B T)
    (triangle : (Image present).thenDo move right = left) :
    S.thenDo (strict.lift move) (strict.lift right) = strict.lift left := by
  apply reflect present strict
  exact (present.map_comp _ _).trans
    ((congrArg (fun f => C.thenDo f (present.map (strict.lift right))) (strict.reads move)).trans
      ((congrArg (C.thenDo move) (strict.reads right)).trans
      (triangle.trans (strict.reads left).symm)))

/-- Reflect both ambient triangles using the inverse on each actual hom. -/
def readRefinement {first next : (Geometric present marked X Y).Obj}
    (move : (Geometric present marked X Y).Hom first next) :
    (Original weak X Y).Hom (readRoof present marked weak agrees strict first)
      (readRoof present marked weak agrees strict next) :=
  ⟨strict.lift move.value,
    readTriangle present strict move.value first.left next.left move.left,
    readTriangle present strict move.value first.right next.right move.right⟩

def read (X Y : S.Obj) : Functor (Geometric present marked X Y) (Original weak X Y) where
  obj := readRoof present marked weak agrees strict
  map := readRefinement present marked weak agrees strict
  map_id roof := Cocycle.Refinement.ext _ (reflect present strict
    ((strict.reads (C.id (present.obj roof.apex))).trans (present.map_id _).symm))
  map_comp f g := Cocycle.Refinement.ext _ (reflect present strict ((strict.reads _).trans
    ((congrArg (fun move => C.thenDo move g.value) (strict.reads f.value).symm).trans
      ((congrArg (C.thenDo (present.map (strict.lift f.value))) (strict.reads g.value).symm).trans
        (present.map_comp _ _).symm))))

private theorem roof_eq {D : SortCategory.{w,z}} {W : ∀ {A B}, D.Hom A B → Prop} {A B T : D.Obj}
    {left left' : D.Hom T A} {right right' : D.Hom T B} {cover : W left} {cover' : W left'}
    (sameLeft : left = left') (sameRight : right = right') :
    (Cocycle.mk T left right cover : Cocycle W A B) = Cocycle.mk T left' right' cover' := by
  cases sameLeft
  cases sameRight
  rfl

theorem read_render (roof : (Original weak X Y).Obj) :
    readRoof present marked weak agrees strict (renderRoof present marked weak agrees roof) = roof := by
  cases roof
  exact roof_eq (strict.recovers _) (strict.recovers _)

theorem render_read (roof : (Geometric present marked X Y).Obj) :
    renderRoof present marked weak agrees (readRoof present marked weak agrees strict roof) = roof := by
  cases roof
  exact roof_eq (strict.reads _) (strict.reads _)

private theorem refinement_heq {D : SortCategory.{w,z}} {W : ∀ {A B}, D.Hom A B → Prop} {A B : D.Obj}
    {first next first' next' : Cocycle W A B} (firstEq : first = first') (nextEq : next = next')
    (apexFirst : first.apex = first'.apex) (apexNext : next.apex = next'.apex)
    (f : Cocycle.Refinement W first next) (g : Cocycle.Refinement W first' next')
    (maps : MarkedComma.castArrow apexFirst apexNext f.value = g.value) : HEq f g := by
  cases firstEq
  cases nextEq
  exact heq_of_eq (Cocycle.Refinement.ext _ maps)

theorem read_render_refinement {first next : (Original weak X Y).Obj}
    (move : (Original weak X Y).Hom first next) :
    HEq ((read present marked weak agrees strict X Y).map ((render present marked weak agrees X Y).map move))
      move :=
  refinement_heq (read_render present marked weak agrees strict first)
    (read_render present marked weak agrees strict next) rfl rfl _ _ (strict.recovers move.value)

theorem render_read_refinement {first next : (Geometric present marked X Y).Obj}
    (move : (Geometric present marked X Y).Hom first next) :
    HEq ((render present marked weak agrees X Y).map ((read present marked weak agrees strict X Y).map move))
      move :=
  refinement_heq (render_read present marked weak agrees strict first)
    (render_read present marked weak agrees strict next) rfl rfl _ _ (strict.reads move.value)

end Read

private theorem functor_eq {A : SortCategory.{w,z}} {B : SortCategory.{x,y}} {first next : Functor A B}
    (objects : first.obj = next.obj)
    (arrows : ∀ {X Y : A.Obj} (f : A.Hom X Y), HEq (first.map f) (next.map f)) : first = next := by
  apply Functor.ext objects
  cases first
  cases next
  cases objects
  apply heq_of_eq
  funext _ _ f
  exact eq_of_heq (arrows f)

variable (X Y : S.Obj)

theorem render_then_read :
    (render present marked weak agrees X Y).comp (read present marked weak agrees strict X Y) =
      Nerve.identity (Original weak X Y) :=
  functor_eq (funext (read_render present marked weak agrees strict))
    (read_render_refinement present marked weak agrees strict)

theorem read_then_render :
    (read present marked weak agrees strict X Y).comp (render present marked weak agrees X Y) =
      Nerve.identity (Geometric present marked X Y) :=
  functor_eq (funext (render_read present marked weak agrees strict))
    (render_read_refinement present marked weak agrees strict)

/-- Render every simplex, retaining its actual selected apex at each vertex. -/
def renderChain {degree : Nat} (simplex : Nerve.Simplex (Original weak X Y) degree) :
    Nerve.Simplex (Geometric present marked X Y) degree :=
  Nerve.map (render present marked weak agrees X Y) simplex

/-- Read every simplex and reflect every refinement triangle. -/
def readChain {degree : Nat} (simplex : Nerve.Simplex (Geometric present marked X Y) degree) :
    Nerve.Simplex (Original weak X Y) degree :=
  Nerve.map (read present marked weak agrees strict X Y) simplex

theorem read_render_chain {degree : Nat} (simplex : Nerve.Simplex (Original weak X Y) degree) :
    readChain present marked weak agrees strict X Y (renderChain present marked weak agrees X Y simplex) = simplex :=
  congrArg simplex.comp (render_then_read present marked weak agrees strict X Y)

theorem render_read_chain {degree : Nat} (simplex : Nerve.Simplex (Geometric present marked X Y) degree) :
    renderChain present marked weak agrees X Y (readChain present marked weak agrees strict X Y simplex) = simplex :=
  congrArg simplex.comp (read_then_render present marked weak agrees strict X Y)

theorem renderChain_restrict {degree smaller : Nat} (simplex : Nerve.Simplex (Original weak X Y) degree)
    (shape : Nerve.OrdinalMap smaller degree) :
    renderChain present marked weak agrees X Y (Nerve.restrict simplex shape) =
      Nerve.restrict (renderChain present marked weak agrees X Y simplex) shape :=
  Nerve.map_restrict _ _ _

theorem readChain_restrict {degree smaller : Nat} (simplex : Nerve.Simplex (Geometric present marked X Y) degree)
    (shape : Nerve.OrdinalMap smaller degree) :
    readChain present marked weak agrees strict X Y (Nerve.restrict simplex shape) =
      Nerve.restrict (readChain present marked weak agrees strict X Y simplex) shape :=
  Nerve.map_restrict _ _ _

section Postcompose

/-- Change the right endpoint while retaining every label, left leg and refinement map. -/
def post {D : SortCategory.{w,z}} (W : ∀ {A B}, D.Hom A B → Prop) {A B T : D.Obj} (along : D.Hom B T) :
    Functor (Cocycle.category W A B) (Cocycle.category W A T) where
  obj roof := ⟨roof.apex, roof.left, D.thenDo roof.right along, roof.cover⟩
  map f := ⟨f.value, f.left, (D.assoc _ _ _).symm.trans
    (congrArg (fun move => D.thenDo move along) f.right)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem post_id_obj {D : SortCategory.{w,z}} (W : ∀ {A B}, D.Hom A B → Prop) {A B : D.Obj}
    (roof : Cocycle W A B) : (post W (D.id B)).obj roof = roof := by
  cases roof
  exact roof_eq rfl (D.then_id _)

theorem post_id {D : SortCategory.{w,z}} (W : ∀ {A B}, D.Hom A B → Prop) (A B : D.Obj) :
    post W (A := A) (D.id B) = Nerve.identity (Cocycle.category W A B) :=
  functor_eq (funext (post_id_obj W))
    (fun {X Y} f => refinement_heq (post_id_obj W X) (post_id_obj W Y) rfl rfl
      ((post W (D.id B)).map f) f rfl)

theorem post_comp {D : SortCategory.{w,z}} (W : ∀ {A B}, D.Hom A B → Prop)
    {A B T U : D.Obj} (first : D.Hom B T) (next : D.Hom T U) :
    (post W (A := A) first).comp (post W next) = post W (A := A) (D.thenDo first next) :=
  functor_eq (funext fun _ => roof_eq rfl (D.assoc _ _ _))
    (fun _ => refinement_heq (roof_eq rfl (D.assoc _ _ _)) (roof_eq rfl (D.assoc _ _ _)) rfl rfl _ _ rfl)

theorem render_post {A B T : S.Obj} (along : S.Hom B T) :
    (render present marked weak agrees A B).comp (post (@ImageMark _ _ present marked) (present.map along)) =
      (post weak along).comp (render present marked weak agrees A T) := by
  let viaGeometry := (render present marked weak agrees A B).comp
    (post (@ImageMark _ _ present marked) (present.map along))
  let viaSource := (post weak along).comp (render present marked weak agrees A T)
  have same (roof : (Original weak A B).Obj) : viaGeometry.obj roof = viaSource.obj roof :=
    roof_eq rfl (present.map_comp roof.right along).symm
  exact functor_eq (funext same) (fun {X Y} move =>
    refinement_heq (same X) (same Y) rfl rfl (viaGeometry.map move) (viaSource.map move) rfl)

end Postcompose

section Ambient

variable {A B : C.Obj} (source : present.obj X = A) (target : present.obj Y = B)

/-- Forgetting the apex label gives the geometric roof at the specified
    literal endpoints. Only the endpoint names are transported. -/
def forgetAt : Functor (Geometric present marked X Y) (Cocycle.category marked A B) := by
  cases source
  cases target
  exact {
    obj roof := ⟨present.obj roof.apex, roof.left, roof.right, roof.cover⟩
    map move := ⟨move.value, move.left, move.right⟩
    map_id _ := rfl
    map_comp _ _ := rfl }

theorem forgetAt_apex (roof : (Geometric present marked X Y).Obj) :
    ((forgetAt present marked X Y source target).obj roof).apex = present.obj roof.apex := by
  cases source
  cases target
  rfl

theorem forgetAt_left (roof : (Geometric present marked X Y).Obj) :
    ((forgetAt present marked X Y source target).obj roof).left =
      MarkedComma.castArrow (forgetAt_apex present marked X Y source target roof).symm source roof.left := by
  cases source
  cases target
  rfl

theorem forgetAt_right (roof : (Geometric present marked X Y).Obj) :
    ((forgetAt present marked X Y source target).obj roof).right =
      MarkedComma.castArrow (forgetAt_apex present marked X Y source target roof).symm target roof.right := by
  cases source
  cases target
  rfl

theorem forgetAt_refinement {first next : (Geometric present marked X Y).Obj}
    (move : (Geometric present marked X Y).Hom first next) :
    ((forgetAt present marked X Y source target).map move).value =
      MarkedComma.castArrow (forgetAt_apex present marked X Y source target first).symm
        (forgetAt_apex present marked X Y source target next).symm move.value := by
  cases source
  cases target
  rfl

/-- An ambient roof with an exact chosen apex reads into the labeled category. -/
def labelAt (roof : (Cocycle.category marked A B).Obj) (label : S.Obj)
    (apexEq : roof.apex = present.obj label) : (Geometric present marked X Y).Obj := by
  cases source
  cases target
  rcases roof with ⟨vertex, left, right, cover⟩
  change vertex = present.obj label at apexEq
  subst vertex
  exact ⟨label, left, right, cover⟩

theorem forgetAt_labelAt (roof : (Cocycle.category marked A B).Obj) (label : S.Obj)
    (apexEq : roof.apex = present.obj label) :
    (forgetAt present marked X Y source target).obj
      (labelAt present marked X Y source target roof label apexEq) = roof := by
  cases source
  cases target
  rcases roof with ⟨vertex, left, right, cover⟩
  change vertex = present.obj label at apexEq
  subst vertex
  rfl

theorem labelAt_forgetAt (roof : (Geometric present marked X Y).Obj) :
    labelAt present marked X Y source target ((forgetAt present marked X Y source target).obj roof)
      roof.apex (forgetAt_apex present marked X Y source target roof) = roof := by
  cases source
  cases target
  cases roof
  rfl

/-- Lift an actual ambient refinement between two prescribed apex labels. -/
def labelAtRefinement {first next : (Cocycle.category marked A B).Obj} (firstLabel nextLabel : S.Obj)
    (firstEq : first.apex = present.obj firstLabel) (nextEq : next.apex = present.obj nextLabel)
    (move : (Cocycle.category marked A B).Hom first next) :
    (Geometric present marked X Y).Hom
      (labelAt present marked X Y source target first firstLabel firstEq)
      (labelAt present marked X Y source target next nextLabel nextEq) := by
  cases source
  cases target
  rcases first with ⟨firstApex, firstLeft, firstRight, firstCover⟩
  rcases next with ⟨nextApex, nextLeft, nextRight, nextCover⟩
  change firstApex = present.obj firstLabel at firstEq
  change nextApex = present.obj nextLabel at nextEq
  subst firstApex
  subst nextApex
  exact ⟨move.value, move.left, move.right⟩

theorem forget_label_refinement {first next : (Cocycle.category marked A B).Obj} (firstLabel nextLabel : S.Obj)
    (firstEq : first.apex = present.obj firstLabel) (nextEq : next.apex = present.obj nextLabel)
    (move : (Cocycle.category marked A B).Hom first next) :
    HEq ((forgetAt present marked X Y source target).map
      (labelAtRefinement present marked X Y source target firstLabel nextLabel firstEq nextEq move)) move := by
  cases source
  cases target
  rcases first with ⟨firstApex, firstLeft, firstRight, firstCover⟩
  rcases next with ⟨nextApex, nextLeft, nextRight, nextCover⟩
  change firstApex = present.obj firstLabel at firstEq
  change nextApex = present.obj nextLabel at nextEq
  subst firstApex
  subst nextApex
  cases move
  rfl

theorem label_forget_refinement {first next : (Geometric present marked X Y).Obj}
    (move : (Geometric present marked X Y).Hom first next) :
    HEq (labelAtRefinement present marked X Y source target first.apex next.apex
      (forgetAt_apex present marked X Y source target first)
      (forgetAt_apex present marked X Y source target next)
      ((forgetAt present marked X Y source target).map move)) move := by
  cases source
  cases target
  cases first
  cases next
  cases move
  rfl

/-- The comparison to ambient roofs preserves an exactly read right endpoint map. -/
theorem forgetAt_post {Z : S.Obj} {T : C.Obj} (targetNext : present.obj Z = T)
    (selectedMap : (Image present).Hom Y Z) (ambientMap : C.Hom B T)
    (read_exact : selectedMap = MarkedComma.castArrow target.symm targetNext.symm ambientMap) :
    (post (@ImageMark _ _ present marked) (A := X) selectedMap).comp
        (forgetAt present marked X Z source targetNext) =
      (forgetAt present marked X Y source target).comp (post marked ambientMap) := by
  cases source
  cases target
  cases targetNext
  cases read_exact
  rfl

end Ambient

end
end NatCubical.Glue.Sections.SignatureSelectedCocycleComparison
