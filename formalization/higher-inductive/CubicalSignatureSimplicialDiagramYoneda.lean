import CubicalSignatureSimplicialRepresentableBar

namespace NatCubical.Glue.Sections.SignatureSimplicialDiagramYoneda

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (product)
open SignatureSimplicialDiagramMapping (Diagram tensor mapping transformation_ext)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram

universe u

private abbrev delta := SignatureBisimplicialSkeletalAttachment.representable.{u}
private def generic (n : Nat) : (delta n).grade n := ⟨Nerve.OrdinalMap.identity n⟩

variable {C : SortCategory.{u,u}} (X : C.Obj) (H : Diagram.{u,u} C)

/-- Read the natural map on the actual identity generator of the
    representable and on its entire simplicial parameter. -/
def read : Simplicial.Map (mapping (homDiagram X) H) (H.obj X) where
  apply {n} t := (t.component X).apply (C.id X, generic n)
  natural a t := ((t.component X).natural a (C.id X, generic _))

private def extend {n : Nat} (point : (H.obj X).grade n) :
    Transformation (tensor (homDiagram X) (delta n)) H where
  component Y :=
    ⟨fun x => (H.map x.1).apply ((H.obj X).restrict x.2.down point), fun a x => by
      exact (congrArg (H.map x.1).apply ((H.obj X).comp a x.2.down point).symm).trans
        ((H.map x.1).natural a ((H.obj X).restrict x.2.down point))⟩
  natural f := by
    apply Simplicial.Map.ext
    intro _ input
    exact congrArg (fun (m : Simplicial.Map (H.obj X) (H.obj _)) =>
      m.apply ((H.obj X).restrict input.2.down point)) (H.map_comp input.1 f)

/-- Name the whole simplex by applying the diagram action to its
    restriction along the supplied parameter simplex. -/
def name : Simplicial.Map (H.obj X) (mapping (homDiagram X) H) where
  apply := extend X H
  natural a value := transformation_ext fun _ => Simplicial.Map.ext fun p =>
    congrArg (H.map p.1).apply ((H.obj X).comp p.2.down a value)

private theorem name_read {n : Nat} (x : (H.obj X).grade n) :
    (read X H).apply ((name X H).apply x) = x := by
  change (H.map (C.id X)).apply ((H.obj X).restrict (Nerve.OrdinalMap.identity n) x) = x
  exact (congrArg (fun (m : Simplicial.Map (H.obj X) (H.obj X)) =>
    m.apply ((H.obj X).restrict (Nerve.OrdinalMap.identity n) x)) (H.map_id X)).trans ((H.obj X).ident x)

private theorem read_name {n : Nat} (t : (mapping (homDiagram X) H).grade n) :
    (name X H).apply ((read X H).apply t) = t := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro m x
  have sample : (H.obj X).restrict x.2.down ((read X H).apply t) =
      (t.component X).apply (C.id X, x.2) := ((t.component X).natural x.2.down (C.id X, generic n)).symm
  have move : (t.component Y).apply (C.thenDo (C.id X) x.1, x.2) =
      (H.map x.1).apply ((t.component X).apply (C.id X, x.2)) :=
    congrArg (fun (f : Simplicial.Map (product (Simplicial.constant (C.Hom X X)) (delta n)) (H.obj Y)) =>
      f.apply (C.id X, x.2)) (t.natural x.1)
  exact (congrArg (H.map x.1).apply sample).trans (move.symm.trans
    (congrArg (fun a => (t.component Y).apply (a, x.2)) (C.id_then x.1)))

/-- Enriched Yoneda is strict for the represented simplicial mapping
    object, including every simplex restriction. -/
def chart : Inverse (E := Simplicial.category) (read X H) :=
  ⟨name X H, Simplicial.Map.ext (read_name X H), Simplicial.Map.ext (name_read X H)⟩

end NatCubical.Glue.Sections.SignatureSimplicialDiagramYoneda
