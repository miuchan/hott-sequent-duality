import CubicalSignatureSimplicialConstantWeightedLimit
import CubicalSignatureSimplicialBarMapping
import CubicalSignatureMarkedRoofOverComma

namespace NatCubical.Glue.Sections.SignatureRoofWeightedGraphEvaluation

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram mapping pre post)
open SignatureSimplicialRepresentableBar (sliceWeight diagram Simplex)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureSimplicialConstantWeightedLimit (Terminal coefficients evaluate evaluate_reads)

universe u

variable {D C : SortCategory.{u,u}} (center : Terminal D)

private abbrev atTerminal (n : Nat) : Nerve.Simplex D n := (Simplicial.vertex center.obj).apply PUnit.unit

private abbrev terminalName (n : Nat) : Simplex (Nerve.identity D) center.obj n :=
  ⟨atTerminal center n, D.id center.obj⟩

/-- Read any weighted family at the terminal constant chain, with its
    identity arrow retained. -/
def read (H : Diagram.{u,u} D) : Simplicial.Map (mapping (sliceWeight D) H) (H.obj center.obj) where
  apply {n} t := (t.component center.obj).apply (terminalName center n, ⟨Nerve.OrdinalMap.identity n⟩)
  natural {m n} shape t := by
    have tail : (SignatureSimplicialRepresentableBar.restrict (Nerve.identity D) shape
        (terminalName center n)) = terminalName center m :=
      Sigma.ext rfl (heq_of_eq (D.id_then _))
    exact (congrArg (fun word => (t.component center.obj).apply (word, ⟨shape⟩)) tail).symm.trans
      ((t.component center.obj).natural shape (terminalName center n, ⟨Nerve.OrdinalMap.identity n⟩))

theorem read_constant (K : Simplicial.{u}) : read center (coefficients K) = evaluate center K :=
  Simplicial.Map.ext (fun family => (evaluate_reads center K family).symm)

theorem read_natural {H K : Diagram.{u,u} D} (move : Transformation H K) :
    (post (F := sliceWeight D) move).thenMap (read center K) =
      (read center H).thenMap (move.component center.obj) :=
  rfl

/-- The original identity summand of the bar names the complete
    constant chain of its terminal index, with the original arrow unchanged. -/
def summand (P : Functor D C) : Transformation (homDiagram (P.obj center.obj)) (diagram P) where
  component _ :=
    ⟨fun {n} arrow => ⟨atTerminal center n, arrow⟩, fun _ _ =>
      Sigma.ext rfl (heq_of_eq ((congrArg (fun map => C.thenDo map _) (P.map_id _)).trans (C.id_then _))).symm⟩
  natural _ := rfl

/-- Under the strict weighted adjunction, the terminal evaluation is
    precisely precomposition with the original identity summand followed by Yoneda. -/
theorem compare_read (P : Functor D C) (H : Diagram.{u,u} C) :
    (SignatureSimplicialBarMapping.compare P H).thenMap (read center (P.comp H)) =
      (pre (G := H) (summand center P)).thenMap (SignatureSimplicialDiagramYoneda.read (P.obj center.obj) H) := by
  apply Simplicial.Map.ext
  intro n family
  exact congrArg (fun arrow => (family.component (P.obj center.obj)).apply
    (⟨atTerminal center n, arrow⟩, ⟨Nerve.OrdinalMap.identity n⟩)) (P.map_id center.obj)

/-- The actual covered slice is terminal at the identity denominator. -/
def coveredTerminal (marks : ∀ {A B : C.Obj}, C.Hom A B → Prop) (source : C.Obj)
    (identity : marks (C.id source)) : Terminal (SignatureMarkedRoofOverComma.category marks source) where
  obj := ⟨source, C.id source, identity⟩
  arrow Q := ⟨Q.name, C.then_id _⟩
  unique f := Subtype.ext ((C.then_id f.val).symm.trans f.property)

end NatCubical.Glue.Sections.SignatureRoofWeightedGraphEvaluation
