import CubicalSignatureHypercoverSpanComposition

namespace NatCubical.Glue.Sections.SignatureHypercoverLocalization

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Inverse)
open RoofNerves
open SignatureHypercoverSpanComposition (graph pair compose refine refine_id refine_compose leftUnit rightUnit reassociate)

universe u v x y

variable {D : SortCategory.{u,v}} {W : ∀ {A B : D.Obj}, D.Hom A B → Prop} (system : HypercoverSystem W)

local infixr:70 " ≫ " => D.thenDo

private def product (D : SortCategory.{u,v}) (E : SortCategory.{x,y}) : SortCategory where
  Obj := D.Obj × E.Obj
  Hom first next := D.Hom first.1 next.1 × E.Hom first.2 next.2
  id point := (D.id point.1, E.id point.2)
  thenDo first next := (D.thenDo first.1 next.1, E.thenDo first.2 next.2)
  id_then f := Prod.ext (D.id_then f.1) (E.id_then f.2)
  then_id f := Prod.ext (D.then_id f.1) (E.then_id f.2)
  assoc f g h := Prod.ext (D.assoc f.1 g.1 h.1) (E.assoc f.2 g.2 h.2)

/-- Compose actual marked roofs and both of their refinement legs. The induced nerve map
    composes arbitrary refinement chains. -/
def composeFunctor (A B C : D.Obj) : Functor (product (Cocycle.category W A B) (Cocycle.category W B C))
    (Cocycle.category W A C) where
  obj roofs := compose system roofs.1 roofs.2
  map arrow := refine system arrow.1 arrow.2
  map_id roofs := refine_id system roofs.1 roofs.2
  map_comp f g := refine_compose system f.1 f.2 g.1 g.2

private def leftIn {D : SortCategory.{u,v}} {E : SortCategory.{x,y}} (fixed : E.Obj) :
    Functor D (product D E) where
  obj a := (a, fixed)
  map f := (f, E.id fixed)
  map_id _ := rfl
  map_comp _ _ := Prod.ext rfl (E.id_then _).symm

private def rightIn {D : SortCategory.{u,v}} {E : SortCategory.{x,y}} (fixed : D.Obj) :
    Functor E (product D E) where
  obj b := (fixed, b)
  map f := (D.id fixed, f)
  map_id _ := rfl
  map_comp _ _ := Prod.ext (D.id_then _).symm rfl

/-- Zeroth homotopy of the actual category nerve, including edges in either direction. -/
def connected (Cat : SortCategory) : Setoid Cat.Obj where
  r before after := Nonempty (Nerve.EdgePath Cat before after)
  iseqv := ⟨fun before => ⟨.constant before⟩,
    fun ⟨path⟩ => ⟨path.reverse⟩, fun ⟨first⟩ ⟨next⟩ => ⟨.thenPath first next⟩⟩

variable (W)

abbrev Classes (A B : D.Obj) := Quotient (connected (Cocycle.category W A B))

variable {W} {A B C E : D.Obj}

def ofRoof (roof : Cocycle W A B) : Classes W A B := Quotient.mk _ roof

theorem refine_eq {before after : Cocycle W A B} (step : Cocycle.Refinement W before after) :
    ofRoof before = ofRoof after := by
  apply Quotient.sound
  exact ⟨Nerve.EdgePath.edge (D := Cocycle.category W A B) step⟩

private theorem comp_left_path {first next : Cocycle W A B} (third : Cocycle W B C)
    (path : Nerve.EdgePath (Cocycle.category W A B) first next) :
    ofRoof (compose system first third) = ofRoof (compose system next third) := by
  let f := leftIn (D := Cocycle.category W A B) (E := Cocycle.category W B C) third
  apply Quotient.sound
  exact ⟨path.map (f.comp (composeFunctor system A B C))⟩

private theorem comp_right_path (first : Cocycle W A B) {next last : Cocycle W B C}
    (path : Nerve.EdgePath (Cocycle.category W B C) next last) :
    ofRoof (compose system first next) = ofRoof (compose system first last) := by
  let f := rightIn (D := Cocycle.category W A B) (E := Cocycle.category W B C) first
  apply Quotient.sound
  exact ⟨path.map (f.comp (composeFunctor system A B C))⟩

def thenMap (first : Classes W A B) (next : Classes W B C) : Classes W A C :=
  Quotient.liftOn first
    (fun a => Quotient.liftOn next (fun b => ofRoof (compose system a b))
      (fun _ _ path => path.elim (comp_right_path system a)))
    (fun _ _ path => Quotient.inductionOn next fun b => path.elim (comp_left_path system b))

/-- The connected components of the roof nerves form an actual category. -/
def category : SortCategory where
  Obj := D.Obj
  Hom := Classes W
  id object := ofRoof (graph system (D.id object))
  thenDo := thenMap system
  id_then roof := Quotient.inductionOn roof fun a => refine_eq (leftUnit system a)
  then_id roof := Quotient.inductionOn roof fun a => refine_eq (rightUnit system a)
  assoc first next last := Quotient.inductionOn first fun a => Quotient.inductionOn next fun b =>
    Quotient.inductionOn last fun c => refine_eq (reassociate system a b c)

private def graphComp (f : D.Hom A B) (g : D.Hom B C) :
    Cocycle.Refinement W (compose system (graph system f) (graph system g)) (graph system (f ≫ g)) :=
  let p := pair system (graph system f) (graph system g)
  ⟨p.left, rfl, (D.assoc _ _ _).symm.trans (congrArg (fun arrow => arrow ≫ g)
    (p.square.trans (D.then_id _)))⟩

def includeGraphs : Functor D (category system) where
  obj := id
  map f := ofRoof (graph system f)
  map_id _ := rfl
  map_comp f g := (refine_eq (graphComp system f g)).symm

variable (denominator : D.Hom A B) (marked : W denominator)

def reversedGraph : Cocycle W B A := ⟨A, denominator, D.id A, marked⟩

private def cancelForward : Cocycle.Refinement W (graph system (D.id A))
    (compose system (graph system denominator) (reversedGraph denominator marked)) := by
  let p := pair system (graph system denominator) (reversedGraph denominator marked)
  have check : D.id A ≫ denominator = D.id A ≫ denominator := rfl
  let diagonal := p.lift (D.id A) (D.id A) check
  refine ⟨diagonal, ?_, ?_⟩
  · exact (D.assoc _ _ _).symm.trans ((congrArg (fun map => map ≫ D.id A) (p.lift_left _ _ check)).trans (D.id_then _))
  · exact (D.assoc _ _ _).symm.trans ((congrArg (fun map => map ≫ D.id A) (p.lift_right _ _ check)).trans (D.id_then _))

private def cancelBackward : Cocycle.Refinement W
    (compose system (reversedGraph denominator marked) (graph system denominator)) (graph system (D.id B)) :=
  let p := pair system (reversedGraph denominator marked) (graph system denominator)
  ⟨p.left ≫ denominator, D.then_id _, (D.then_id _).trans
    (congrArg (fun map => map ≫ denominator) ((D.then_id _).symm.trans (p.square.trans (D.then_id _))))⟩

def inverts : Inverse ((includeGraphs system).map denominator) :=
  ⟨ofRoof (reversedGraph denominator marked), (refine_eq (cancelForward system denominator marked)).symm,
    refine_eq (cancelBackward system denominator marked)⟩

private def fractionRefinement (roof : Cocycle W A B) : Cocycle.Refinement W roof
    (compose system (reversedGraph roof.left roof.cover) (graph system roof.right)) := by
  let p := pair system (reversedGraph roof.left roof.cover) (graph system roof.right)
  have check : D.id roof.apex ≫ D.id roof.apex = D.id roof.apex ≫ D.id roof.apex := rfl
  let diagonal := p.lift (D.id roof.apex) (D.id roof.apex) check
  refine ⟨diagonal, ?_, ?_⟩
  · exact (D.assoc _ _ _).symm.trans ((congrArg (fun map => map ≫ roof.left) (p.lift_left _ _ check)).trans (D.id_then _))
  · exact (D.assoc _ _ _).symm.trans ((congrArg (fun map => map ≫ roof.right) (p.lift_right _ _ check)).trans (D.id_then _))

/-- Every roof class is its original right leg composed after the inverse of its original
    marked left leg. -/
theorem fraction (roof : Cocycle W A B) :
    ofRoof roof = (category system).thenDo (inverts system roof.left roof.cover).inv ((includeGraphs system).map roof.right) :=
  refine_eq (fractionRefinement system roof)

section Universal

variable {Target : SortCategory.{x,y}} (F : Functor D Target)
  (markedInverse : ∀ {a b : D.Obj} (f : D.Hom a b), W f → Nonempty (Inverse (F.map f)))

local infixr:70 " ⊙ " => Target.thenDo

private noncomputable def inv {a b : D.Obj} (arrow : D.Hom a b) (marked : W arrow) : Inverse (F.map arrow) :=
  Classical.choice (markedInverse arrow marked)

noncomputable def evaluate (roof : Cocycle W A B) : Target.Hom (F.obj A) (F.obj B) :=
  (inv F markedInverse roof.left roof.cover).inv ⊙ F.map roof.right

theorem evaluate_inverse (roof : Cocycle W A B) (chosen : Inverse (F.map roof.left)) :
    evaluate F markedInverse roof = chosen.inv ⊙ F.map roof.right :=
  congrArg (fun leg => leg ⊙ F.map roof.right) ((inv F markedInverse roof.left roof.cover).unique chosen)

private theorem triangle_map {a b c e : D.Obj} {one : D.Hom a b} {two : D.Hom b e}
    {first : D.Hom a c} {next : D.Hom c e} (same : one ≫ two = first ≫ next) :
    F.map one ⊙ F.map two = F.map first ⊙ F.map next :=
  (F.map_comp one two).symm.trans ((congrArg F.map same).trans (F.map_comp first next))

theorem evaluate_refinement {before after : Cocycle W A B} (move : Cocycle.Refinement W before after) :
    evaluate F markedInverse before = evaluate F markedInverse after := by
  let source := inv F markedInverse before.left before.cover
  let target := inv F markedInverse after.left after.cover
  have left := (F.map_comp move.value after.left).symm.trans (congrArg F.map move.left)
  have right := (F.map_comp move.value after.right).symm.trans (congrArg F.map move.right)
  have inner : source.inv ⊙ F.map move.value = target.inv := by
    apply Inverse.cancel_right target
    exact (Target.assoc _ _ _).trans ((congrArg (Target.thenDo source.inv) left).trans
      (source.inv_forward.trans target.inv_forward.symm))
  calc
    _ = source.inv ⊙ (F.map move.value ⊙ F.map after.right) := congrArg (Target.thenDo source.inv) right.symm
    _ = (source.inv ⊙ F.map move.value) ⊙ F.map after.right := (Target.assoc _ _ _).symm
    _ = _ := congrArg (fun leg => leg ⊙ F.map after.right) inner

private theorem evaluate_path {first next : (Cocycle.category W A B).Obj}
    (path : Nerve.EdgePath (Cocycle.category W A B) first next) :
    evaluate F markedInverse first = evaluate F markedInverse next := by
  induction path with
  | constant _ => rfl
  | edge step => exact evaluate_refinement F markedInverse step
  | backward step => exact (evaluate_refinement F markedInverse step).symm
  | thenPath _ _ before after => exact before.trans after

theorem evaluate_graph (arrow : D.Hom A B) : evaluate F markedInverse (graph system arrow) = F.map arrow :=
  (congrArg (fun map => map ⊙ F.map arrow) ((inv F markedInverse (D.id A) (system.identities A)).inv_of_id
    (F.map_id A))).trans (Target.id_then _)

/-- Evaluate a paired roof in any category inverting the marks. The pullback square identifies the
    middle leg before the outer two legs are composed. -/
theorem evaluate_compose (a : Cocycle W A B) (b : Cocycle W B C) :
    evaluate F markedInverse (compose system a b) = evaluate F markedInverse a ⊙ evaluate F markedInverse b := by
  let p := pair system a b
  let i := inv F markedInverse a.left a.cover
  let j := inv F markedInverse b.left b.cover
  let k := inv F markedInverse p.left (system.baseChange a.right b.left b.cover).property
  let combined := inv F markedInverse (compose system a b).left (compose system a b).cover
  have split : combined.inv = i.inv ⊙ k.inv :=
    Inverse.inverse_comp k i combined (F.map_comp p.left a.left).symm
  have cross : k.inv ⊙ F.map p.right = F.map a.right ⊙ j.inv := by
    apply Inverse.cancel_right j
    calc
      _ = k.inv ⊙ (F.map p.right ⊙ F.map b.left) := Target.assoc _ _ _
      _ = k.inv ⊙ (F.map p.left ⊙ F.map a.right) := congrArg (Target.thenDo k.inv) (triangle_map F p.square).symm
      _ = (k.inv ⊙ F.map p.left) ⊙ F.map a.right := (Target.assoc _ _ _).symm
      _ = F.map a.right := (congrArg (fun leg => leg ⊙ F.map a.right) k.inv_forward).trans (Target.id_then _)
      _ = F.map a.right ⊙ (j.inv ⊙ F.map b.left) :=
        ((congrArg (Target.thenDo (F.map a.right)) j.inv_forward).trans (Target.then_id _)).symm
      _ = _ := (Target.assoc _ _ _).symm
  calc
    _ = (i.inv ⊙ k.inv) ⊙ (F.map p.right ⊙ F.map b.right) :=
      (congrArg (fun leg => leg ⊙ F.map (compose system a b).right) split).trans
        (congrArg (Target.thenDo (i.inv ⊙ k.inv)) (F.map_comp p.right b.right))
    _ = i.inv ⊙ (k.inv ⊙ (F.map p.right ⊙ F.map b.right)) := Target.assoc _ _ _
    _ = i.inv ⊙ ((k.inv ⊙ F.map p.right) ⊙ F.map b.right) := congrArg (Target.thenDo i.inv) (Target.assoc _ _ _).symm
    _ = i.inv ⊙ ((F.map a.right ⊙ j.inv) ⊙ F.map b.right) :=
      congrArg (fun map => i.inv ⊙ (map ⊙ F.map b.right)) cross
    _ = i.inv ⊙ (F.map a.right ⊙ (j.inv ⊙ F.map b.right)) := congrArg (Target.thenDo i.inv) (Target.assoc _ _ _)
    _ = _ := (Target.assoc _ _ _).symm

noncomputable def extend : Functor (category system) Target where
  obj := F.obj
  map roof := Quotient.liftOn roof (evaluate F markedInverse) (fun _ _ paths => paths.elim (evaluate_path F markedInverse))
  map_id a := (evaluate_graph system F markedInverse (D.id a)).trans (F.map_id a)
  map_comp first last := Quotient.inductionOn first fun a => Quotient.inductionOn last fun b =>
    evaluate_compose system F markedInverse a b

theorem extend_graph (arrow : D.Hom A B) : (extend system F markedInverse).map ((includeGraphs system).map arrow) = F.map arrow :=
  evaluate_graph system F markedInverse arrow

theorem factorizes : (includeGraphs system).comp (extend system F markedInverse) = F := by
  apply Functor.ext (first := (includeGraphs system).comp (extend system F markedInverse)) (next := F) rfl
  apply heq_of_eq
  funext a b arrow
  exact extend_graph system F markedInverse arrow

/-- By reading each roof as the fraction of its original legs, the extension is forced on
    every connected component of the actual cocycle nerve. -/
theorem extend_unique (other : Functor (category system) Target) (agrees : (includeGraphs system).comp other = F) :
    other = extend system F markedInverse := by
  subst F
  apply Functor.ext (first := other) (next := extend system ((includeGraphs system).comp other) markedInverse) rfl
  apply heq_of_eq
  funext a b arrow
  refine Quotient.inductionOn arrow (fun roof => ?_)
  let F := (includeGraphs system).comp other
  let left := inverts system roof.left roof.cover
  let chosen := inv F markedInverse roof.left roof.cover
  let lifted : Inverse (F.map roof.left) := {
    inv := other.map left.inv
    forward_inv := (other.map_comp _ _).symm.trans ((congrArg other.map left.forward_inv).trans (other.map_id _))
    inv_forward := (other.map_comp _ _).symm.trans ((congrArg other.map left.inv_forward).trans (other.map_id _)) }
  have factored := congrArg other.map (fraction system roof)
  have paired := other.map_comp left.inv ((includeGraphs system).map roof.right)
  have named := congrArg (fun leg => leg ⊙ F.map roof.right) (lifted.unique chosen)
  exact factored.trans (paired.trans named)

include markedInverse in
theorem universal : ∃ factor : Functor (category system) Target,
    (includeGraphs system).comp factor = F ∧
    ∀ other : Functor (category system) Target, (includeGraphs system).comp other = F → other = factor :=
  ⟨extend system F markedInverse, factorizes system F markedInverse, extend_unique system F markedInverse⟩

end Universal

end NatCubical.Glue.Sections.SignatureHypercoverLocalization
