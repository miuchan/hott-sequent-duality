import SyntacticCwFHammockGeneratorIndex
import CubicalSignatureSimplicialLastVertex
import CubicalSignatureSimplicialBarComma
import SyntacticCwFHammockDerivedRoofEntrance

namespace SyntacticCwF.Hammock.BarPresentation

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open RoofNerves
open SignatureSimplicialRealization (Simplicial Realization)
open SyntacticCwF.QuillenB (fibre FibreObject FibreMove)
open RepresentableDegrees (Generator Names domain read write read_write write_read write_restrict read_restrict restrictedGenerator write_post nameLast)

universe u v w
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

private abbrev P := GeneratorIndex.domains M X
private abbrev space := mappingSpace M X Y
private abbrev actual := SignatureSimplicialLastVertex.category (space M X Y)
private abbrev factors := fibre (P M X) Y

private def generatorOf (x : (actual M X Y).Obj) : (GeneratorIndex.category M X).Obj :=
  ⟨x.rank, (read M X x.value).1⟩

private theorem names_agree {x y : (actual M X Y).Obj} (f : (actual M X Y).Hom x y) :
    (⟨(restrictedGenerator M X (SignatureSimplicialLastVertex.shape (space M X Y) f) (read M X y.value).1).1,
      C.thenDo (restrictedGenerator M X (SignatureSimplicialLastVertex.shape (space M X Y) f) (read M X y.value).1).2 (read M X y.value).2⟩ : Names M X Y x.rank) =
        read M X x.value :=
  (read_restrict M X (SignatureSimplicialLastVertex.shape (space M X Y) f) y.value).symm.trans (congrArg (read M X) (SignatureSimplicialLastVertex.shape_reads (space M X Y) f))

private theorem name_agree_right {n : Nat} {a b : Names M X Y n} (same : a = b) :
    GeneratorIndex.domainArrow M X (congrArg Sigma.fst same) a.2 = b.2 := by cases same; rfl

private theorem post_domainArrow {n : Nat} {a b : Generator M X n} (same : a = b) {U V : C.Obj}
    (first : C.Hom (domain M X a) U) (next : C.Hom U V) :
    C.thenDo (GeneratorIndex.domainArrow M X same first) next =
      GeneratorIndex.domainArrow M X same (C.thenDo first next) := by cases same; rfl

private def forwardArrow {x y : (actual M X Y).Obj} (f : (actual M X Y).Hom x y) :
    (GeneratorIndex.category M X).Hom (generatorOf M X Y x) (generatorOf M X Y y) :=
  GeneratorIndex.arrow M X (SignatureSimplicialLastVertex.shape (space M X Y) f) (congrArg Sigma.fst (names_agree M X Y f))

/-- The simplex category of the actual full hammock maps to the
    over-comma of the actual generator domains, retaining each
    ordinal operator and its exact right arrow. -/
def intoFactors : Functor (actual M X Y) (factors M X Y) where
  obj x := ⟨generatorOf M X Y x, (read M X x.value).2⟩
  map f := ⟨forwardArrow M X Y f, (post_domainArrow M X _ _ _).trans (name_agree_right M X Y (names_agree M X Y f))⟩
  map_id _ := FibreMove.ext (GeneratorIndex.arrow_ext M X rfl)
  map_comp _ _ := FibreMove.ext (GeneratorIndex.arrow_ext M X rfl)

private def wordOf (x : (factors M X Y).Obj) : (actual M X Y).Obj :=
  ⟨x.source.rank, write M X ⟨x.source.shape, x.route⟩⟩

private theorem names_of_move {x y : (factors M X Y).Obj} (f : (factors M X Y).Hom x y) :
    (⟨(restrictedGenerator M X f.source.down.val y.source.shape).1,
      C.thenDo (restrictedGenerator M X f.source.down.val y.source.shape).2 y.route⟩ : Names M X Y x.source.rank) =
      ⟨x.source.shape, x.route⟩ := by
  apply Sigma.ext f.source.down.property
  have reads := (post_domainArrow M X f.source.down.property _ y.route).symm.trans f.square
  have choose {a b : Generator M X x.source.rank} (same : a = b) (q : C.Hom (domain M X a) Y) :
      HEq q (GeneratorIndex.domainArrow M X same q) := by cases same; rfl
  exact (choose f.source.down.property _).trans (heq_of_eq reads)

private def formOperator {x y : (factors M X Y).Obj} (f : (factors M X Y).Hom x y) :
    (actual M X Y).Hom (wordOf M X Y x) (wordOf M X Y y) :=
  SignatureSimplicialLastVertex.arrow (space M X Y) f.source.down.val
    ((write_restrict M X f.source.down.val y.source.shape y.route).trans (congrArg (write M X) (names_of_move M X Y f)))

/-- Rebuild each full hammock simplex using its reduced prefix and
    the named last arrow. The original ordinal operators commute. -/
def outOfFactors : Functor (factors M X Y) (actual M X Y) where
  obj := wordOf M X Y
  map := formOperator M X Y
  map_id _ := SignatureSimplicialLastVertex.arrow_ext (space M X Y) rfl
  map_comp _ _ := SignatureSimplicialLastVertex.arrow_ext (space M X Y) rfl

private theorem simplex_ext {S : Simplicial.{u}} {a b : SignatureSimplicialLastVertex.Simplex S}
    (size : a.rank = b.rank) (value : HEq a.value b.value) : a = b := by
  cases a
  cases b
  cases size
  cases value
  rfl

private theorem fibre_ext {a b : (factors M X Y).Obj} (base : a.source = b.source) (leg : HEq a.route b.route) : a = b := by
  cases a
  cases b
  cases base
  cases leg
  rfl

private theorem from_then_into_object (x : (factors M X Y).Obj) :
    (intoFactors M X Y).obj ((outOfFactors M X Y).obj x) = x := by
  obtain ⟨⟨n, g⟩, f⟩ := x
  exact congrArg (fun w : Names M X Y n => (⟨⟨n, w.1⟩, w.2⟩ : (factors M X Y).Obj)) (read_write M X ⟨g, f⟩)

theorem into_out : (intoFactors M X Y).comp (outOfFactors M X Y) = Nerve.identity (actual M X Y) := by
  have vertices (j : (actual M X Y).Obj) : (outOfFactors M X Y).obj ((intoFactors M X Y).obj j) = j :=
    simplex_ext rfl (heq_of_eq (write_read M X j.value))
  have morphisms {a b a' b' : (actual M X Y).Obj} (sameA : a = a') (sameB : b = b')
      (f : (actual M X Y).Hom a b) (g : (actual M X Y).Hom a' b')
      (sameShape : HEq (SignatureSimplicialLastVertex.shape (space M X Y) f) (SignatureSimplicialLastVertex.shape (space M X Y) g)) : HEq f g := by
    cases sameA
    cases sameB
    exact heq_of_eq (SignatureSimplicialLastVertex.arrow_ext _ (eq_of_heq sameShape))
  exact Functor.ext_pointwise vertices fun {a b} f => morphisms (vertices a) (vertices b) _ _ HEq.rfl

theorem out_into : (outOfFactors M X Y).comp (intoFactors M X Y) = Nerve.identity (factors M X Y) := by
  have vertices := from_then_into_object M X Y
  have morphisms {a b a' b' : (factors M X Y).Obj} (sameA : a = a') (sameB : b = b')
      (f : (factors M X Y).Hom a b) (g : (factors M X Y).Hom a' b')
      (sameShape : HEq f.source.down.val g.source.down.val) : HEq f g := by
    cases sameA
    cases sameB
    exact heq_of_eq (FibreMove.ext (GeneratorIndex.arrow_ext M X (eq_of_heq sameShape)))
  exact Functor.ext_pointwise vertices fun {a b} f => morphisms (vertices a) (vertices b) _ _ HEq.rfl

def readIndex : Simplicial.Map ((SignatureSimplicialRepresentableBar.diagram (P M X)).obj Y) (space M X Y) :=
  ((SignatureSimplicialBarComma.chartInverse (P M X) Y).inv.thenMap (Simplicial.nerveMap (outOfFactors M X Y))).thenMap
    (SignatureSimplicialLastVertex.lastVertex (space M X Y))

/-- The actual reduced hammock at the chosen endpoints is realized
    by the explicit bar of its generator domains, through the
    original last-vertex map. No marking is enlarged. -/
def realizedComparison {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) :
    Inverse (eval.functor.map (readIndex M X Y)) := by
  let chart := SignatureSimplicialBarComma.chartInverse (P M X) Y
  let leave := outOfFactors M X Y
  let enter := intoFactors M X Y
  apply eval.composed
  · exact eval.composed (eval.strictInverse chart.inv _ chart.inv_forward chart.forward_inv)
      (eval.strictInverse (Simplicial.nerveMap leave) (Simplicial.nerveMap enter)
        (congrArg Simplicial.nerveMap (out_into M X Y)) (congrArg Simplicial.nerveMap (into_out M X Y)))
  · exact SignatureSimplicialLastVertex.realizedInverse (space M X Y) eval

private theorem targetOut {Z : C.Obj} (f : C.Hom Y Z) :
    (SyntacticCwF.QuillenB.transport (P M X) f).comp (outOfFactors M X Z) =
      (outOfFactors M X Y).comp (SignatureSimplicialLastVertex.mapCategory (space M X Y) (postPoint M X (forward M f))) := by
  have atObject (j : (factors M X Y).Obj) :
      (outOfFactors M X Z).obj ((SyntacticCwF.QuillenB.transport (P M X) f).obj j) =
        (SignatureSimplicialLastVertex.mapCategory _ (postPoint M X (forward M f))).obj ((outOfFactors M X Y).obj j) :=
    simplex_ext rfl (heq_of_eq (write_post M X j.source.shape j.route f).symm)
  have arrows {a b a' b' : (actual M X Z).Obj} (first : a = a') (last : b = b')
      {u : (actual M X Z).Hom a b} {v : (actual M X Z).Hom a' b'}
      (same : HEq (SignatureSimplicialLastVertex.shape (space M X Z) u)
        (SignatureSimplicialLastVertex.shape (space M X Z) v)) : HEq u v := by
    cases first
    cases last
    exact heq_of_eq (SignatureSimplicialLastVertex.arrow_ext _ (eq_of_heq same))
  exact Functor.ext_pointwise atObject (fun {a b} _ => arrows (atObject a) (atObject b) HEq.rfl)

private theorem barBackTarget {Z : C.Obj} (f : C.Hom Y Z) :
    (SignatureSimplicialBarComma.chartInverse (P M X) Y).inv.thenMap
        (Simplicial.nerveMap (SyntacticCwF.QuillenB.transport (P M X) f)) =
      ((SignatureSimplicialRepresentableBar.diagram (P M X)).map f).thenMap (SignatureSimplicialBarComma.chartInverse (P M X) Z).inv :=
  let A := SignatureSimplicialBarComma.chartInverse (P M X) Y
  let B := SignatureSimplicialBarComma.chartInverse (P M X) Z
  let right := (SignatureSimplicialRepresentableBar.diagram (P M X)).map f
  Inverse.cancel_right B ((congrArg A.inv.thenMap (SignatureSimplicialBarComma.target_natural (P M X) Y f)).trans
    ((congrArg (fun m => m.thenMap right) A.inv_forward).trans (congrArg right.thenMap B.inv_forward).symm))

set_option maxHeartbeats 1200000 in
private theorem readIndex_natural {Z : C.Obj} (f : C.Hom Y Z) :
    ((SignatureSimplicialRepresentableBar.diagram (P M X)).map f).thenMap (readIndex M X Z) =
      (readIndex M X Y).thenMap (postPoint M X (forward M f)) := by
  apply Simplicial.Map.ext
  intro n x
  let toY := (SignatureSimplicialBarComma.chartInverse (P M X) Y).inv
  let toZ := (SignatureSimplicialBarComma.chartInverse (P M X) Z).inv
  let old := Simplicial.nerveMap (outOfFactors M X Y)
  let new := Simplicial.nerveMap (outOfFactors M X Z)
  let bar := (SignatureSimplicialRepresentableBar.diagram (P M X)).map f
  let post := postPoint M X (forward M f)
  let under := Simplicial.nerveMap (SyntacticCwF.QuillenB.transport (P M X) f)
  let postIndex := Simplicial.nerveMap (SignatureSimplicialLastVertex.mapCategory _ post)
  let terminalY := SignatureSimplicialLastVertex.lastVertex (space M X Y)
  let terminalZ := SignatureSimplicialLastVertex.lastVertex (space M X Z)
  have first : toZ.apply (bar.apply x) = under.apply (toY.apply x) :=
    (congrArg (fun (m : Simplicial.Map ((SignatureSimplicialRepresentableBar.diagram (P M X)).obj Y)
      (Simplicial.nerve (factors M X Z))) => m.apply x) (barBackTarget M X Y f)).symm
  have next : new.apply (under.apply (toY.apply x)) = postIndex.apply (old.apply (toY.apply x)) :=
    congrArg (fun (m : Simplicial.Map (Simplicial.nerve (factors M X Y)) (Simplicial.nerve (actual M X Z))) =>
      m.apply (toY.apply x)) (congrArg Simplicial.nerveMap (targetOut M X Y f))
  have last : terminalZ.apply (postIndex.apply (old.apply (toY.apply x))) =
      post.apply (terminalY.apply (old.apply (toY.apply x))) :=
    (congrArg (fun (m : Simplicial.Map (Simplicial.nerve (actual M X Y)) (space M X Z)) =>
      m.apply (old.apply (toY.apply x))) (SignatureSimplicialLastVertex.lastVertex_natural (space M X Y) post)).symm
  exact (congrArg terminalZ.apply ((congrArg new.apply first).trans next)).trans last

/-- The bar comparison uses the exact strict target actions, with
    the original represented right arrow preserved. -/
def comparison : Transformation (SignatureSimplicialRepresentableBar.diagram (P M X)) (DerivedRoofEntrance.hammockDiagram M X) where
  component := readIndex M X
  natural f := readIndex_natural M X _ f

/-- The identity indexing cell of the original source. -/
def origin : GeneratorIndex.Index M X :=
  ⟨0, ⟨Column.constant M 0 X, ⟨Word.Reduced.identity _, by simp [Word.FinalForward.lastSign, Word.Reduced.identity]⟩⟩⟩

/-- Include the covariant representable of the original source at
    the identity generator of the hammock bar. -/
def summand : Transformation (SignatureSimplicialRepresentableBar.representable X)
    (SignatureSimplicialRepresentableBar.diagram (P M X)) where
  component _ :=
    ⟨fun {n} f => ⟨(Simplicial.vertex (D := GeneratorIndex.category M X) (origin M X)).apply (n := n) PUnit.unit, f⟩,
      fun _ _ => Sigma.ext rfl (heq_of_eq
        ((congrArg (fun a => C.thenDo a _) ((P M X).map_id (origin M X))).trans (C.id_then _))).symm⟩
  natural _ := rfl

/-- This is the original-index summand of the generic bar calculus. -/
theorem summand_at : summand M X = SignatureSimplicialBarMapping.summandAt (P M X) (origin M X) := rfl

private theorem vertexMap {A B : SortCategory.{u,u}} (F : Functor A B) (x : A.Obj) (n : Nat) :
    (Simplicial.nerveMap F).apply ((Simplicial.vertex x).apply (n := n) PUnit.unit) =
      (Simplicial.vertex (F.obj x)).apply (n := n) PUnit.unit :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => heq_of_eq (F.map_id x))

private theorem originWord (f : C.Hom X Y) :
    write M X ⟨(origin M X).shape, f⟩ = (forward M f).apply (n := 0) PUnit.unit := by
  have convert : nameLast M f = Column.constantHom M 0 f := Column.hom_ext fun _ => C.id_then _
  exact congrArg (fun e => Word.reduce (Word.FinalForward.forwardEdge e)) convert

/-- The identity-generator summand is sent to the literal forward
    column of each original arrow, in every simplicial degree. -/
theorem summand_reads (f : C.Hom X Y) (n : Nat) :
    (readIndex M X Y).apply (((summand M X).component Y).apply (n := n) f) = (forward M f).apply PUnit.unit := by
  let vertex : (factors M X Y).Obj := ⟨origin M X, f⟩
  let q : (actual M X Y).Obj := (outOfFactors M X Y).obj vertex
  let original := (Simplicial.vertex (D := factors M X Y) vertex).apply (n := n) PUnit.unit
  let toComma := (SignatureSimplicialBarComma.chartInverse (P M X) Y)
  have reads : toComma.inv.apply (((summand M X).component Y).apply (n := n) f) = original :=
    (congrArg toComma.inv.apply (SignatureSimplicialBarComma.chart_vertex (P M X) Y vertex).symm).trans
      (congrArg (fun m => m.apply original) toComma.forward_inv)
  change (SignatureSimplicialLastVertex.lastVertex (space M X Y)).apply
    ((Simplicial.nerveMap (outOfFactors M X Y)).apply (toComma.inv.apply (((summand M X).component Y).apply f))) = _
  rw [reads, vertexMap (outOfFactors M X Y) vertex n]
  erw [SignatureSimplicialLastVertex.lastVertex_vertex (space M X Y) q]
  exact (congrArg ((space M X Y).restrict _) (originWord M X Y f)).trans ((forward M f).natural _ PUnit.unit).symm

end
end SyntacticCwF.Hammock.BarPresentation
