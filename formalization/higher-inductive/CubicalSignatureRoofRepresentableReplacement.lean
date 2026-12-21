import CubicalSignatureMarkedRoofOverComma
import SyntacticCwFHammockWords

namespace NatCubical.Glue.Sections.SignatureRoofRepresentableReplacement

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open OperationalHypercovers (Cocycle)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureCocycleNerveInitiality (constant)
open SignatureMarkedRoofTargetChange (post)
open SyntacticCwF.Hammock (Marking)

universe u

variable {C : SortCategory.{u,u}} (W : Marking C) (source target : C.Obj)

local infixr:70 " ≫ " => C.thenDo

private abbrev D := SignatureMarkedRoofOverComma.category W.weak source
private abbrev Roof := Cocycle.category W.weak source target

private def leg {n : Nat} (i : Fin (n+1)) : (Nerve.ordinal n).Hom i (Fin.last n) :=
  ⟨Nat.le_of_lt_succ i.isLt⟩

/-- A simplicial replacement of the contravariant diagram of sets of
    arrows from the domains of original covers. It uses the final
    vertex of the actual cover chain. -/
def simplex (n : Nat) := Σ chain : Nerve.Simplex (D W source) n, C.Hom (chain.obj (Fin.last n)).apex target

private def restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) (s : simplex W source target n) : simplex W source target m :=
  ⟨Nerve.restrict s.1 shape, (s.1.map (leg (shape.value (Fin.last m)))).val ≫ s.2⟩

private def coverChain : Functor (Roof W source target) (D W source) where
  obj r := ⟨r.apex, r.left, r.cover⟩
  map m := ⟨m.value, m.left⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Read the last right leg and the entire unchanged chain of strict
    refinements. -/
def read {n : Nat} (r : Nerve.Simplex (Roof W source target) n) : simplex W source target n :=
  ⟨r.comp (coverChain W source target), (r.obj (Fin.last n)).right⟩

private def rightAt {n : Nat} (s : simplex W source target n) (i : Fin (n+1)) : C.Hom (s.1.obj i).apex target :=
  (s.1.map (leg i)).val ≫ s.2

private theorem rightAt_natural {n : Nat} (s : simplex W source target n) {i j : Fin (n+1)}
    (f : (Nerve.ordinal n).Hom i j) : (s.1.map f).val ≫ rightAt W source target s j = rightAt W source target s i := by
  have takes : (Nerve.ordinal n).thenDo f (leg j) = leg i := Subsingleton.elim _ _
  have reads := congrArg (fun m : (D W source).Hom (s.1.obj i) (s.1.obj (Fin.last n)) => m.val)
    ((s.1.map_comp f (leg j)).symm.trans (congrArg s.1.map takes))
  exact (C.assoc _ _ _).symm.trans (congrArg (· ≫ s.2) reads)

/-- Recover the earlier right legs by strict precomposition along
    the corresponding segment of the original cover chain. -/
def draw {n : Nat} (s : simplex W source target n) : Nerve.Simplex (Roof W source target) n where
  obj i := ⟨(s.1.obj i).apex, (s.1.obj i).name, rightAt W source target s i, (s.1.obj i).marked⟩
  map f := ⟨(s.1.map f).val, (s.1.map f).property, rightAt_natural W source target s f⟩
  map_id i := Cocycle.Refinement.ext W.weak (congrArg Subtype.val (s.1.map_id i))
  map_comp f g := Cocycle.Refinement.ext W.weak (congrArg Subtype.val (s.1.map_comp f g))

private theorem read_draw {n : Nat} (s : simplex W source target n) : read W source target (draw W source target s) = s := by
  have terminalIdentity : leg (Fin.last n) = (Nerve.ordinal n).id (Fin.last n) := Subsingleton.elim _ _
  exact Sigma.ext rfl (heq_of_eq ((congrArg (fun f : (Nerve.ordinal n).Hom (Fin.last n) (Fin.last n) =>
    (s.1.map f).val ≫ s.2) terminalIdentity).trans
      ((congrArg (fun a : (D W source).Hom (s.1.obj (Fin.last n)) (s.1.obj (Fin.last n)) => a.val ≫ s.2)
        (s.1.map_id (Fin.last n))).trans (C.id_then _))))

private theorem draw_read {n : Nat} (r : Nerve.Simplex (Roof W source target) n) : draw W source target (read W source target r) = r := by
  have obj (i : Fin (n+1)) : (draw W source target (read W source target r)).obj i = r.obj i :=
    congrArg (fun leg => (⟨(r.obj i).apex, (r.obj i).left, leg, (r.obj i).cover⟩ : (Roof W source target).Obj))
      (r.map (leg i)).right
  apply Functor.ext_pointwise obj
  intro i j f
  have ext {a b a' b' : (Roof W source target).Obj} (left : a = a') (right : b = b')
      (x : (Roof W source target).Hom a b) (y : (Roof W source target).Hom a' b')
      (same : HEq x.value y.value) : HEq x y := by
    cases left
    cases right
    exact heq_of_eq (Cocycle.Refinement.ext W.weak (eq_of_heq same))
  exact ext (obj i) (obj j) _ _ HEq.rfl

private theorem read_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) (r : Nerve.Simplex (Roof W source target) n) :
    read W source target (Nerve.restrict r shape) = restrict W source target shape (read W source target r) :=
  Sigma.ext rfl (heq_of_eq ((r.map (leg (shape.value (Fin.last m)))).right).symm)

/-- The last-vertex model of the simplicial replacement, including
    restriction at every ordinal map. -/
def replacement : Simplicial.{u} where
  grade := simplex W source target
  restrict := restrict W source target
  ident s := (congrArg (restrict W source target _) (read_draw W source target s)).symm.trans
    ((read_restrict W source target _ _).symm.trans (read_draw W source target s))
  comp a b s := by
    let r := draw W source target s
    have named := read_draw W source target s
    calc
      _ = restrict W source target a (restrict W source target b (read W source target r)) :=
        congrArg (fun t => restrict W source target a (restrict W source target b t)) named.symm
      _ = read W source target (Nerve.restrict (Nerve.restrict r b) a) :=
        (congrArg (restrict W source target a) (read_restrict W source target b r)).symm.trans
          (read_restrict W source target a (Nerve.restrict r b)).symm
      _ = restrict W source target (a.comp b) (read W source target r) :=
        (congrArg (read W source target) (Nerve.restrict_comp r b a)).trans
          (read_restrict W source target (a.comp b) r)
      _ = _ := congrArg (restrict W source target (a.comp b)) named

/-- The cocycle nerve is strictly the last-vertex simplicial
    replacement, before taking its colimit in spaces. -/
def chart : Simplicial.Map (Simplicial.nerve (Roof W source target)) (replacement W source target) :=
  ⟨read W source target, read_restrict W source target⟩

def chartInverse : Inverse (E := Simplicial.category) (chart W source target) := by
  let inv : Simplicial.Map (replacement W source target) (Simplicial.nerve (Roof W source target)) :=
    ⟨draw W source target, fun shape s => by
      have same := (congrArg (restrict W source target shape) (read_draw W source target s)).symm.trans
        (read_restrict W source target shape (draw W source target s)).symm
      exact (congrArg (draw W source target) same).trans (draw_read W source target _)⟩
  exact ⟨inv, Simplicial.Map.ext (draw_read W source target), Simplicial.Map.ext (read_draw W source target)⟩

variable {target}

/-- The comparison at the identity cover uses an original arrow and
    its actual graph. -/
def graph : Simplicial.Map (Simplicial.constant (C.Hom source target)) (Simplicial.nerve (Roof W source target)) :=
  ⟨fun f => constant (Nerve.ordinal _) (Roof W source target) ⟨source, C.id source, f, W.identity source⟩, fun _ _ => rfl⟩

theorem graph_reads {n : Nat} (f : C.Hom source target) :
    (chart W source target).apply (n := n) ((graph W source).apply f) =
      ⟨constant (Nerve.ordinal n) (D W source) ⟨source, C.id source, W.identity source⟩, f⟩ := rfl

/-- Postcomposition acts on the last right leg in the replacement. -/
def targetChange {Y : C.Obj} (f : C.Hom target Y) :
    Simplicial.Map (replacement W source target) (replacement W source Y) where
  apply s := ⟨s.1, s.2 ≫ f⟩
  natural _ _ := Sigma.ext rfl (heq_of_eq (C.assoc _ _ _))

theorem chart_post {Y : C.Obj} (f : C.Hom target Y) :
    (Simplicial.nerveMap (post W.weak source f)).thenMap (chart W source Y) =
      (chart W source target).thenMap (targetChange W source f) := rfl

section Compare

variable {E : SortCategory.{u,u}} (V : Marking E) (F : Functor C E)
  (preserves : ∀ {A B} (f : C.Hom A B), W.weak f → V.weak (F.map f))

private theorem id_heq {Q : SortCategory} {x y : Q.Obj} (same : x = y) : HEq (Q.id x) (Q.id y) := by
  cases same
  rfl

/-- A marked comparison sends the graph of a strict arrow to the
    graph of its actual image, in every simplex degree. -/
theorem render_graph {n : Nat} (f : C.Hom source target) :
    (Simplicial.nerveMap (SignatureGraphRoofPostcomparison.render F W.weak V.weak preserves source target)).apply
        (n := n) ((graph W source).apply f) = (graph V (F.obj source)).apply (F.map f) := by
  let G := SignatureGraphRoofPostcomparison.render F W.weak V.weak preserves source target
  let g : Cocycle (D := C) W.weak source target := ⟨source, C.id source, f, W.identity source⟩
  let h : Cocycle (D := E) V.weak (F.obj source) (F.obj target) :=
    ⟨F.obj source, E.id _, F.map f, V.identity _⟩
  let before : {m : E.Hom (F.obj source) (F.obj source) // V.weak m} :=
    ⟨F.map (C.id source), preserves _ (W.identity source)⟩
  let after : {m : E.Hom (F.obj source) (F.obj source) // V.weak m} := ⟨E.id _, V.identity _⟩
  have obj : G.obj g = h :=
    congrArg (fun (left : {m : E.Hom (F.obj source) (F.obj source) // V.weak m}) =>
      (⟨F.obj source, left.val, F.map f, left.property⟩ : Cocycle (D := E) V.weak (F.obj source) (F.obj target)))
      (Subtype.ext (a1 := before) (a2 := after) (F.map_id source))
  have readId : HEq (G.map ((Roof W source target).id g)) ((Cocycle.category V.weak (F.obj source) (F.obj target)).id h) :=
    (heq_of_eq (G.map_id g)).trans (id_heq obj)
  exact Functor.ext_pointwise (fun _ => obj) (fun _ => readId)

end Compare

end NatCubical.Glue.Sections.SignatureRoofRepresentableReplacement
