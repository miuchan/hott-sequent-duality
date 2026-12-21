import SyntacticCwFHammockMarkedRoofDiagram
import CubicalSignatureSimplicialBarIndexMotion

namespace SyntacticCwF.Hammock.MovingCutDiagram

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)
open SignatureSimplicialRepresentableBar (Simplex diagram toLast)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureSimplicialBarChange (reindex names)
open SignatureSimplicialBarIndexMotion (diagramMotion)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

local infixr:70 " ≫ " => C.thenDo

structure Cut where
  obj : C.Obj
  front : C.Hom X obj

structure CutMove (a b : Cut (C := C) X) where
  value : C.Hom a.obj b.obj
  marked : M.weak value
  reads : a.front ≫ value = b.front

private theorem CutMove.ext {a b : Cut (C := C) X} {f g : CutMove M X a b}
    (same : f.value = g.value) : f = g := by cases f; cases g; cases same; rfl

/-- The actual first forward column, admitting an arbitrary forward
    arrow on each row and only originally marked vertical moves. -/
def cuts : SortCategory.{u,u} where
  Obj := Cut (C := C) X
  Hom := CutMove M X
  id _ := ⟨C.id _, M.identity _, C.then_id _⟩
  thenDo f g := ⟨f.value ≫ g.value, M.compose f.marked g.marked,
    (C.assoc _ _ _).symm.trans ((congrArg (· ≫ g.value) f.reads).trans g.reads)⟩
  id_then f := CutMove.ext M X (C.id_then f.value)
  then_id f := CutMove.ext M X (C.then_id f.value)
  assoc _ _ _ := CutMove.ext M X (C.assoc _ _ _)

def cutDomains : Functor (cuts M X) C := ⟨Cut.obj, CutMove.value, fun _ => rfl, fun _ _ => rfl⟩

structure Cospan where
  cut : Cut (C := C) X
  apex : C.Obj
  back : C.Hom apex cut.obj
  marked : M.weak back

structure CospanMove (a b : Cospan M X) where
  cut : CutMove M X a.cut b.cut
  apex : C.Hom a.apex b.apex
  marked : M.weak apex
  square : a.back ≫ cut.value = apex ≫ b.back

private theorem CospanMove.ext {a b : Cospan M X} {f g : CospanMove M X a b}
    (cut : f.cut = g.cut) (apex : f.apex = g.apex) : f = g := by cases f; cases g; cases cut; cases apex; rfl

/-- Moving cospans with their literal strict squares. The backward
    legs and both sets of vertical arrows have the original marks. -/
def cospans : SortCategory.{u,u} where
  Obj := Cospan M X
  Hom := CospanMove M X
  id a := ⟨(cuts M X).id a.cut, C.id _, M.identity _, (C.then_id _).trans (C.id_then _).symm⟩
  thenDo f g := ⟨(cuts M X).thenDo f.cut g.cut, f.apex ≫ g.apex, M.compose f.marked g.marked,
    (C.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g.cut.value) f.square).trans ((C.assoc _ _ _).trans
        ((congrArg (C.thenDo f.apex) g.square).trans (C.assoc _ _ _).symm)))⟩
  id_then f := CospanMove.ext M X ((cuts M X).id_then f.cut) (C.id_then f.apex)
  then_id f := CospanMove.ext M X ((cuts M X).then_id f.cut) (C.then_id f.apex)
  assoc f g h := CospanMove.ext M X ((cuts M X).assoc f.cut g.cut h.cut) (C.assoc _ _ _)

def apexDomains : Functor (cospans M X) C := ⟨Cospan.apex, CospanMove.apex, fun _ => rfl, fun _ _ => rfl⟩

def forget : Functor (cospans M X) (cuts M X) := ⟨Cospan.cut, CospanMove.cut, fun _ => rfl, fun _ _ => rfl⟩

def identityTail : Functor (cuts M X) (cospans M X) where
  obj a := ⟨a, a.obj, C.id _, M.identity _⟩
  map f := ⟨f, f.value, f.marked, (C.id_then _).trans (C.then_id _).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every cospan maps by its original marked backward arrow to the
    identity tail of that same moving cut. -/
def toIdentity : Transformation (Nerve.identity (cospans M X)) ((forget M X).comp (identityTail M X)) where
  component a := ⟨(cuts M X).id a.cut, a.back, a.marked, rfl⟩
  natural f := CospanMove.ext M X
    (((cuts M X).then_id f.cut).trans ((cuts M X).id_then f.cut).symm) f.square.symm

def matchCut : Transformation (apexDomains M X) ((forget M X).comp (cutDomains M X)) :=
  ⟨Cospan.back, fun f => f.square.symm⟩

abbrev cutBar := diagram (cutDomains M X)
abbrev cospanBar := diagram (apexDomains M X)

def includeIdentity : Transformation (cutBar M X) (cospanBar M X) :=
  reindex (identityTail M X) (apexDomains M X)

section Render

private abbrev slots := (forget M X).comp (cutDomains M X)

private def cutColumn {n : Nat} (s : Nerve.Simplex (cospans M X) n) : Column M n :=
  ⟨s.comp (slots M X), fun arrow => (s.map arrow).cut.marked⟩

private def apexColumn {n : Nat} (s : Nerve.Simplex (cospans M X) n) : Column M n :=
  ⟨s.comp (apexDomains M X), fun arrow => (s.map arrow).marked⟩

private def front {n : Nat} (s : Nerve.Simplex (cospans M X) n) :
    Edge (Column.marking M n) .forward (Column.constant M n X) (cutColumn M X s) :=
  ⟨fun i => (s.obj i).cut.front, fun f =>
    (C.id_then _).trans (CospanMove.cut (s.map f)).reads.symm⟩

private def back {n : Nat} (s : Nerve.Simplex (cospans M X) n) :
    Edge (Column.marking M n) .backward (cutColumn M X s) (apexColumn M X s) :=
  ⟨⟨fun i => (s.obj i).back, fun f => (s.map f).square.symm⟩, fun i => (s.obj i).marked⟩

private def word {Y : C.Obj} {n : Nat} (s : Simplex (apexDomains M X) Y n) :
    Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) :=
  .cons .forward (front M X s.1) (.cons .backward (back M X s.1)
    (.cons .forward (RepresentableDegrees.nameLast M s.2) (.nil _)))

private theorem word_restrict {Y : C.Obj} {m n : Nat} (a : Nerve.OrdinalMap m n) (s : Simplex (apexDomains M X) Y n) :
    (word M X s).map (Column.marking M m) (Column.restrictFunctor M a) (fun _ h => Column.restrict_marked a h) =
      word M X (SignatureSimplicialRepresentableBar.restrict (apexDomains M X) a s) := by
  let leg := (Column.restrictFunctor M a).map (RepresentableDegrees.nameLast M (A := apexColumn M X s.1) s.2)
  have same : leg = RepresentableDegrees.nameLast M (SignatureSimplicialRepresentableBar.restrict (apexDomains M X) a s).2 :=
    (RepresentableDegrees.readLast_names M leg).symm
  exact congrArg (fun r => Word.cons .forward (front M X (Nerve.restrict s.1 a))
    (.cons .backward (back M X (Nerve.restrict s.1 a)) (.cons .forward r (.nil _)))) same

private def render (Y : C.Obj) : Simplicial.Map ((cospanBar M X).obj Y) (mappingSpace M X Y) :=
  ⟨fun s => Word.reduce (word M X s), fun a s =>
    ((restrict_word M a (word M X s)).trans (congrArg Word.reduce (word_restrict M X a s))).symm⟩

private theorem render_post {Y Z : C.Obj} (f : C.Hom Y Z) :
    ((cospanBar M X).map f).thenMap (render M X Z) =
      (render M X Y).thenMap (postPoint M X (forward M f)) := by
  apply Simplicial.Map.ext
  intro n s
  let right : Edge (Column.marking M n) .forward (apexColumn M X s.1) (Column.constant M n Y) :=
    RepresentableDegrees.nameLast M s.2
  let original := word M X s
  let next := forwardWord M n f
  have fused : Word.Step (original.append next)
      (.cons .forward (front M X s.1) (.cons .backward (back M X s.1)
        (.cons .forward (Column.thenDo right (Column.constantHom M n f)) (.nil _)))) :=
    .inside (front M X s.1) (.inside (back M X s.1) (.fuse right (Column.constantHom M n f) (.nil _)))
  have combines : Column.thenDo right (Column.constantHom M n f) =
      RepresentableDegrees.nameLast M (C.thenDo s.2 f) := Column.hom_ext fun _ => C.assoc _ _ _
  exact (congrArg (fun r => Word.reduce (.cons .forward (front M X s.1)
    (.cons .backward (back M X s.1) (.cons .forward r (.nil _))))) combines).symm.trans
      ((Word.reduce_eq_of_steps (.single fused)).symm.trans (Word.reduce_append original next).symm)

/-- Render a moving forward-backward pair and an arbitrary final
    forward arrow into the original reduced hammock. -/
def toHammock : Transformation (cospanBar M X) (DerivedRoofEntrance.hammockDiagram M X) :=
  ⟨render M X, render_post M X⟩

/-- The identity-tail locus reads the forward composite using the
    last vertex of the moving intermediate column. -/
def cutRead : Transformation (cutBar M X) (homDiagram X) where
  component _ := ⟨fun x => (x.1.obj (Fin.last _)).front ≫ x.2, fun a x =>
    (C.assoc _ _ _).symm.trans (congrArg (· ≫ x.2) (x.1.map (toLast a)).reads)⟩
  natural _ := Simplicial.Map.ext fun _ => (C.assoc _ _ _).symm

private theorem unitTail_front {Y : C.Obj} {n : Nat} (s : Simplex (cutDomains M X) Y n) :
    Column.thenDo (front M X (s.1.comp (identityTail M X)))
      (RepresentableDegrees.nameLast M (A := apexColumn M X (s.1.comp (identityTail M X))) s.2) =
      Column.constantHom M n ((s.1.obj (Fin.last n)).front ≫ s.2) := by
  apply Column.hom_ext
  intro i
  let leg : (Nerve.ordinal n).Hom i (Fin.last n) := ⟨Nat.le_of_lt_succ i.isLt⟩
  change (s.1.obj i).front ≫ (s.1.map leg).value ≫ s.2 = _
  exact (C.assoc _ _ _).symm.trans (congrArg (· ≫ s.2) (s.1.map leg).reads)

theorem includeIdentity_hammock :
    compose (includeIdentity M X) (toHammock M X) =
      compose (cutRead M X) (RepresentableWeight.forwardGraph M X) := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n s
  let f : Edge (Column.marking M n) .forward (Column.constant M n X) (cutColumn M X (s.1.comp (identityTail M X))) :=
    front M X (s.1.comp (identityTail M X))
  let g : Edge (Column.marking M n) .forward (cutColumn M X (s.1.comp (identityTail M X))) (Column.constant M n Y) :=
    RepresentableDegrees.nameLast M s.2
  change Word.reduce (.cons .forward f (.cons .backward
      (Edge.identity (Column.marking M n) .backward _) (.cons .forward g (.nil _)))) =
    Word.reduce (forwardWord M n ((s.1.obj (Fin.last n)).front ≫ s.2))
  exact (Word.reduce_eq_of_steps (.more (.inside f (.drop .backward (.cons .forward g (.nil _))))
    (.single (.fuse f g (.nil _))))).trans
      (congrArg (fun r => Word.reduce (.cons .forward r (.nil _))) (unitTail_front M X s))

private def initialIdentity : Functor (MarkedRoofDiagram.index M X) (cospans M X) where
  obj a := ⟨⟨X, C.id X⟩, a.apex, a.name, a.marked⟩
  map f := ⟨(cuts M X).id _, f.val.val, f.property, (C.then_id _).trans f.val.property.symm⟩
  map_id _ := rfl
  map_comp _ _ := CospanMove.ext M X ((cuts M X).id_then _).symm rfl

/-- Insert the original identity as the entire first forward column
    of a short marked roof, preserving its original refinements. -/
def includeInitialIdentity : Transformation (MarkedRoofDiagram.markedRoofs M X) (cospanBar M X) :=
  reindex (initialIdentity M X) (apexDomains M X)

def cutIdentity :
    Transformation (homDiagram X) (cutBar M X) :=
  SignatureSimplicialBarMapping.summandAt (cutDomains M X) ⟨X, C.id X⟩

theorem bothIdentity :
    compose (MarkedRoofDiagram.graph M X) (includeInitialIdentity M X) =
      compose (cutIdentity M X) (includeIdentity M X) := rfl

theorem cutIdentity_reads : compose (cutIdentity M X) (cutRead M X) =
    ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩ :=
  transformation_ext fun _ => Simplicial.Map.ext fun f => C.id_then f

theorem includeInitialIdentity_hammock :
    compose (includeInitialIdentity M X) (toHammock M X) = MarkedRoofDiagram.toHammock M X := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n s
  let w := BackwardForwardWords.word (Column.marking M n) (MarkedRoofDiagram.chartRoof M X s)
  exact (Word.reduce_eq_of_steps (.single (.drop .forward w))).trans (MarkedRoofDiagram.toHammock_word M X s).symm

end Render

end
end SyntacticCwF.Hammock.MovingCutDiagram
