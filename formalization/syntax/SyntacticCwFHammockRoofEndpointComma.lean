import CubicalSignatureMarkedRoofTargetChange
import CubicalSignatureSimplicialRealization

namespace SyntacticCwF.Hammock.RoofEndpointComma

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureMarkedRoofTargetChange (post)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (constant)

universe u

variable {C : SortCategory.{u,u}} (W : ∀ {S T : C.Obj}, C.Hom S T → Prop)
  {X A D : C.Obj} (d : C.Hom A D) (boundary : Cocycle W X D)
local infixr:70 " ≫ " => C.thenDo

/-- The strict over-comma of postcomposition on actual roofs, with
    the entire comparison into the specified boundary roof retained. -/
structure Object where
  roof : Cocycle W X A
  route : Cocycle.Refinement W ((post W X d).obj roof) boundary

variable {W d boundary}

structure Move (first next : Object W d boundary) where
  roof : Cocycle.Refinement W first.roof next.roof
  route : roof.value ≫ next.route.value = first.route.value

namespace Move

theorem ext {first next : Object W d boundary} {f g : Move first next}
    (same : f.roof.value = g.roof.value) : f = g := by
  cases f
  cases g
  cases Cocycle.Refinement.ext W same
  rfl

end Move

variable (W d boundary)

abbrev category : SortCategory.{u,u} where
  Obj := Object W d boundary
  Hom := Move
  id point := ⟨(Cocycle.category W X A).id point.roof, C.id_then _⟩
  thenDo a b := ⟨(Cocycle.category W X A).thenDo a.roof b.roof,
    (C.assoc _ _ _).trans ((congrArg (a.roof.value ≫ ·) b.route).trans a.route)⟩
  id_then _ := Move.ext (C.id_then _)
  then_id _ := Move.ext (C.then_id _)
  assoc _ _ _ := Move.ext (C.assoc _ _ _)

def forget : Functor (category W d boundary) (Cocycle.category W X A) where
  obj := Object.roof
  map f := f.roof
  map_id _ := rfl
  map_comp _ _ := rfl

/-- This is literally the over-comma equation in the original
    target roof category, using its unchanged apex substitutions. -/
theorem move_iff {first next : Object W d boundary} (move : Cocycle.Refinement W first.roof next.roof) :
    move.value ≫ next.route.value = first.route.value ↔
      (Cocycle.category W X D).thenDo ((post W X d).map move) next.route = first.route :=
  ⟨fun same => Cocycle.Refinement.ext W same, fun same => congrArg Cocycle.Refinement.value same⟩

section BoundaryChange

variable {first next : Cocycle W X D}

/-- Postcompose the actual route in the over-comma with a strict
    refinement of its specified boundary roof. -/
def changeBoundary (move : Cocycle.Refinement W first next) :
    Functor (category W d first) (category W d next) where
  obj point := ⟨point.roof, Cocycle.Refinement.compose W point.route move⟩
  map f := ⟨f.roof, (C.assoc _ _ _).symm.trans (congrArg (· ≫ move.value) f.route)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end BoundaryChange

variable {W d boundary} (p : Pullback (D := C) boundary.right d)

/-- A name of the actual pulled-back target at an original roof apex.
    Only the composite left denominator back to the original source
    is marked. This also applies to a moving boundary roof. -/
structure LiftObject where
  apex : C.Obj
  whole : C.Hom apex p.apex
  covered : W ((whole ≫ p.left) ≫ boundary.left)

variable {p}

structure LiftMove (first next : LiftObject p) where
  value : C.Hom first.apex next.apex
  reads : value ≫ next.whole = first.whole

namespace LiftMove

theorem ext {first next : LiftObject p} {f g : LiftMove first next} (same : f.value = g.value) : f = g := by
  cases f
  cases g
  cases same
  rfl

end LiftMove

variable (p)

abbrev lifts : SortCategory.{u,u} where
  Obj := LiftObject p
  Hom := LiftMove
  id _ := ⟨C.id _, C.id_then _⟩
  thenDo a b := ⟨a.value ≫ b.value, (C.assoc _ _ _).trans ((congrArg (a.value ≫ ·) b.reads).trans a.reads)⟩
  id_then _ := LiftMove.ext (C.id_then _)
  then_id _ := LiftMove.ext (C.then_id _)
  assoc _ _ _ := LiftMove.ext (C.assoc _ _ _)

private theorem through {U V R S : C.Obj} (a : C.Hom U V) {b : C.Hom V R} {c : C.Hom R S}
    {e : C.Hom V S} (same : b ≫ c = e) : (a ≫ b) ≫ c = a ≫ e :=
  (C.assoc _ _ _).trans (congrArg (a ≫ ·) same)

private theorem fromPrefix {U V R S : C.Obj} {a : C.Hom U V} {b : C.Hom V R} (c : C.Hom R S)
    {e : C.Hom U R} (same : a ≫ b = e) : a ≫ b ≫ c = e ≫ c :=
  (C.assoc _ _ _).symm.trans (congrArg (· ≫ c) same)

private theorem pullback_ext {R : C.Obj} {first next : C.Hom R p.apex}
    (left : first ≫ p.left = next ≫ p.left) (right : first ≫ p.right = next ≫ p.right) :
    first = next := by
  have same := (through next p.square).trans (C.assoc _ _ _).symm
  exact (p.unique _ _ same first left right).trans (p.unique _ _ same next rfl rfl).symm

private def name (point : Object W d boundary) : C.Hom point.roof.apex p.apex :=
  p.lift point.route.value point.roof.right point.route.right

theorem name_left (point : Object W d boundary) : name p point ≫ p.left = point.route.value :=
  p.lift_left _ _ _

theorem name_right (point : Object W d boundary) : name p point ≫ p.right = point.roof.right :=
  p.lift_right _ _ _

/-- The named whole lift reads both the original comparison's apex
    map and the original right leg exactly. -/
def readObject (point : Object W d boundary) : LiftObject p :=
  ⟨point.roof.apex, name p point,
    (congrArg (· ≫ boundary.left) (name_left p point)).symm ▸ (point.route.left.symm ▸ point.roof.cover)⟩

private theorem name_natural {first next : Object W d boundary} (move : Move first next) :
    move.roof.value ≫ name p next = name p first := by
  apply pullback_ext p
  · exact (through move.roof.value (name_left p next)).trans (move.route.trans (name_left p first).symm)
  · exact (through move.roof.value (name_right p next)).trans (move.roof.right.trans (name_right p first).symm)

def read : Functor (category W d boundary) (lifts p) where
  obj := readObject p
  map f := ⟨f.roof.value, name_natural p f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem assemble_right (data : LiftObject p) :
    (data.whole ≫ p.left) ≫ boundary.right = (data.whole ≫ p.right) ≫ d :=
  (through data.whole p.square).trans (C.assoc _ _ _).symm

/-- Each named lift gives the actual roof and its strict comparison
    into the fixed boundary, without changing the original apex. -/
def assembleObject (data : LiftObject p) : Object W d boundary :=
  ⟨⟨data.apex, (data.whole ≫ p.left) ≫ boundary.left, data.whole ≫ p.right, data.covered⟩,
    ⟨data.whole ≫ p.left, rfl, assemble_right p data⟩⟩

def assemble : Functor (lifts p) (category W d boundary) where
  obj := assembleObject p
  map f :=
    ⟨⟨f.value,
      (C.assoc _ _ _).symm.trans (congrArg (· ≫ boundary.left) (fromPrefix p.left f.reads)),
      fromPrefix p.right f.reads⟩, fromPrefix p.left f.reads⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem object_ext {first next : Object W d boundary} (roof : first.roof = next.roof)
    (route : HEq first.route.value next.route.value) : first = next := by
  cases first
  cases next
  cases roof
  cases Cocycle.Refinement.ext W (eq_of_heq route)
  rfl

private theorem liftObject_ext {first next : LiftObject p} (apex : first.apex = next.apex)
    (whole : HEq first.whole next.whole) : first = next := by
  cases first
  cases next
  cases apex
  cases eq_of_heq whole
  rfl

private theorem roof_ext {S : C.Obj} {a b : C.Hom S X} {f g : C.Hom S A}
    {first : W a} {next : W b} (left : a = b) (right : f = g) :
    (⟨S, a, f, first⟩ : Cocycle W X A) = ⟨S, b, g, next⟩ := by
  cases left
  cases right
  rfl

private theorem assemble_read (point : Object W d boundary) :
    assembleObject p (readObject p point) = point := by
  have left := (congrArg (· ≫ boundary.left) (name_left p point)).trans point.route.left
  have right := name_right p point
  have roofEq : (assembleObject p (readObject p point)).roof = point.roof := by
    exact roof_ext left right
  exact object_ext roofEq (heq_of_eq (name_left p point))

private theorem read_assemble (data : LiftObject p) : readObject p (assembleObject p data) = data :=
  liftObject_ext p rfl (heq_of_eq ((p.unique _ _ (assemble_right p data) data.whole rfl rfl).symm))

private theorem overMoveHEq {first next first' next' : Object W d boundary}
    {a : Move first next} {b : Move first' next'} (source : first = first') (target : next = next')
    (value : HEq a.roof.value b.roof.value) : HEq a b := by
  cases source
  cases target
  exact heq_of_eq (Move.ext (eq_of_heq value))

private theorem liftMoveHEq {first next first' next' : LiftObject p}
    {a : LiftMove first next} {b : LiftMove first' next'} (source : first = first') (target : next = next')
    (value : HEq a.value b.value) : HEq a b := by
  cases source
  cases target
  exact heq_of_eq (LiftMove.ext (eq_of_heq value))

theorem read_assemble_inverse : (read p).comp (assemble p) = Nerve.identity (category W d boundary) :=
  Functor.ext_pointwise (assemble_read p) (fun {first next} _ =>
    overMoveHEq (assemble_read p first) (assemble_read p next) HEq.rfl)

theorem assemble_read_inverse : (assemble p).comp (read p) = Nerve.identity (lifts p) :=
  Functor.ext_pointwise (read_assemble p) (fun {first next} _ =>
    liftMoveHEq p (read_assemble p first) (read_assemble p next) HEq.rfl)

section Graph

variable (W X) (point : C.Hom X D) (marked : W (C.id X))

/-- The actual identity-denominator boundary roof. -/
abbrev graph : Cocycle W X D := ⟨X, C.id X, point, marked⟩

variable (pGraph : Pullback (D := C) point d)
  (terminal : ∀ {R : C.Obj} (first next : C.Hom R X), first = next)

/-- At a terminal graph boundary, a named lift is exactly an actual
    section roof on the pullback object. -/
def liftToSections : Functor (lifts (boundary := graph W X point marked) pGraph) (Cocycle.category W X pGraph.apex) where
  obj data :=
    ⟨data.apex, data.whole ≫ pGraph.left, data.whole,
      (C.then_id (data.whole ≫ pGraph.left)) ▸ data.covered⟩
  map f := ⟨f.value, fromPrefix pGraph.left f.reads, f.reads⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The converse retains the original entire right section and its
    original apex. Its left leg is the unique map to the held base. -/
def sectionsToLift : Functor (Cocycle.category W X pGraph.apex) (lifts (boundary := graph W X point marked) pGraph) where
  obj roof := ⟨roof.apex, roof.right, (terminal roof.left ((roof.right ≫ pGraph.left) ≫ C.id X)) ▸ roof.cover⟩
  map f := ⟨f.value, f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem liftSections_inverse :
    (sectionsToLift W X point marked pGraph terminal).comp (liftToSections W X point marked pGraph) =
      Nerve.identity (Cocycle.category W X pGraph.apex) := by
  refine Functor.ext_pointwise (fun roof => ?_) ?_
  · exact roof_ext (terminal (roof.right ≫ pGraph.left) roof.left) rfl
  · intro first next move
    have ext {a b c e : Cocycle W X pGraph.apex} {f : Cocycle.Refinement W a b} {g : Cocycle.Refinement W c e}
        (atStart : a = c) (atEnd : b = e) (same : HEq f.value g.value) : HEq f g := by
      cases atStart
      cases atEnd
      exact heq_of_eq (Cocycle.Refinement.ext W (eq_of_heq same))
    exact ext (roof_ext (terminal (first.right ≫ pGraph.left) first.left) rfl)
      (roof_ext (terminal (next.right ≫ pGraph.left) next.left) rfl) HEq.rfl

theorem sectionsLift_inverse :
    (liftToSections W X point marked pGraph).comp (sectionsToLift W X point marked pGraph terminal) =
      Nerve.identity (lifts (boundary := graph W X point marked) pGraph) := rfl

include terminal in
/-- The strict over-comma at the specified graph is the original
    section roof category of the actual displayed pullback. -/
def sectionsToComma :
    Functor (Cocycle.category W X pGraph.apex) (category W d (graph W X point marked)) :=
  (sectionsToLift W X point marked pGraph terminal).comp (assemble (boundary := graph W X point marked) pGraph)

def commaToSections :
    Functor (category W d (graph W X point marked)) (Cocycle.category W X pGraph.apex) :=
  (read pGraph).comp (liftToSections W X point marked pGraph)

theorem sectionsComma_inverse :
    (sectionsToComma W X point marked pGraph terminal).comp (commaToSections W X point marked pGraph) =
      Nerve.identity (Cocycle.category W X pGraph.apex) := by
  change (sectionsToLift W X point marked pGraph terminal).comp
    (((assemble (boundary := graph W X point marked) pGraph).comp (read (boundary := graph W X point marked) pGraph)).comp (liftToSections W X point marked pGraph)) = _
  rw [assemble_read_inverse (boundary := graph W X point marked) pGraph]
  exact liftSections_inverse W X point marked pGraph terminal

theorem commaSections_inverse :
    (commaToSections W X point marked pGraph).comp (sectionsToComma W X point marked pGraph terminal) =
      Nerve.identity (category W d (graph W X point marked)) := by
  change (read (boundary := graph W X point marked) pGraph).comp
    (((liftToSections W X point marked pGraph).comp (sectionsToLift W X point marked pGraph terminal)).comp (assemble (boundary := graph W X point marked) pGraph)) = _
  rw [sectionsLift_inverse]
  exact read_assemble_inverse (boundary := graph W X point marked) pGraph

/-- The comparison reads the entire nerve of the strict section roofs,
    naturally in every simplicial restriction. -/
def sectionNerveIso :
    Inverse (E := Simplicial.category) (Simplicial.nerveMap (sectionsToComma W X point marked pGraph terminal)) :=
  ⟨Simplicial.nerveMap (commaToSections W X point marked pGraph),
    congrArg Simplicial.nerveMap (sectionsComma_inverse W X point marked pGraph terminal),
    congrArg Simplicial.nerveMap (commaSections_inverse W X point marked pGraph terminal)⟩

end Graph

variable (W d boundary)

/-- Each comparison into the boundary is a component of this strict
    transformation. On nerves it supplies the actual homotopy cone
    at the fixed boundary, before any assertion about its universality. -/
def toBoundary :
    Transformation ((forget W d boundary).comp (post W X d))
      (constant (category W d boundary) (Cocycle.category W X D) boundary) where
  component point := point.route
  natural f := Cocycle.Refinement.ext W (f.route.trans (C.then_id _).symm)

section GraphComparison

variable (X) (point : C.Hom X D) (marked : W (C.id X)) (pGraph : Pullback (D := C) point d)
  (terminal : ∀ {R : C.Obj} (first next : C.Hom R X), first = next)

private theorem sectionsForget_object (roof : Cocycle W X pGraph.apex) :
    ((sectionsToComma W X point marked pGraph terminal).comp (forget W d (graph W X point marked))).obj roof =
      (post W X pGraph.right).obj roof :=
  roof_ext (terminal ((roof.right ≫ pGraph.left) ≫ C.id X) roof.left) rfl

/-- Forgetting the comparison to the fixed boundary leaves the
    ordinary right-leg postcomposition by the whole-path projection. -/
theorem sectionsForget :
    (sectionsToComma W X point marked pGraph terminal).comp (forget W d (graph W X point marked)) =
      post W X pGraph.right := by
  refine Functor.ext_pointwise (sectionsForget_object W X d point marked pGraph terminal) ?_
  intro first next move
  have ext {a b a' b' : Cocycle W X A} {f : Cocycle.Refinement W a b} {g : Cocycle.Refinement W a' b'}
      (atStart : a = a') (atEnd : b = b') (same : HEq f.value g.value) : HEq f g := by
    cases atStart
    cases atEnd
    exact heq_of_eq (Cocycle.Refinement.ext W (eq_of_heq same))
  exact ext (sectionsForget_object W X d point marked pGraph terminal first)
    (sectionsForget_object W X d point marked pGraph terminal next) HEq.rfl

/-- The actual graph cone is a natural transformation on the named
    pullback section roofs. It gives a whole simplicial homotopy to
    the prescribed boundary after any roof-to-mapping-space entrance. -/
def sectionsToBoundary :
    Transformation ((post W X pGraph.right).comp (post W X d))
      (constant (Cocycle.category W X pGraph.apex) (Cocycle.category W X D) (graph W X point marked)) := by
  rw [← sectionsForget W X d point marked pGraph terminal]
  exact
    { component := fun roof =>
        (toBoundary W d (graph W X point marked)).component ((sectionsToComma W X point marked pGraph terminal).obj roof)
      natural := fun move => (toBoundary W d (graph W X point marked)).natural
        ((sectionsToComma W X point marked pGraph terminal).map move) }

end GraphComparison
end SyntacticCwF.Hammock.RoofEndpointComma
