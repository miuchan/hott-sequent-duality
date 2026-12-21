import CubicalVertexLabelKernel
import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.SignatureNativeVertexExtentFilling

open BoundSides (CubeSub)
open VertexLabelKernel (Vertex vertexSub evaluate pre vertex_square)
open DependentVectors.RecursiveCircle (booleanVertexSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

noncomputable section

variable {A : Context.{0}} {Label : Type}

abbrev family (A : Context.{0}) (Label : Type) : Fibrant.{1,0} A :=
  (VertexLabelKernel.family Label).reindex ⟨fun _ => (), fun _ _ => rfl⟩

private theorem restrict_vertex {d : Nat} (vertex : Vertex d) : pre (vertexSub vertex) Fin.elim0 = vertex := by
  funext name
  unfold pre
  cases shown : vertex name <;> simp [vertexSub, booleanVertexSub, CubeSub.fromBasic, evaluate, shown]

private def select {d : Nat} {face : Extent d} (boundary : Partial (family A Label).family.total face)
    (default : Label) (vertex : Vertex d) : Label := by
  classical
  exact if seen : face.holds (vertexSub vertex) then (boundary.value (vertexSub vertex) seen).2 Fin.elim0 else default

private theorem select_pull {d e : Nat} {face : Extent d} (boundary : Partial (family A Label).family.total face)
    (default : Label) (sub : CubeSub d e) (vertex : Vertex e) :
    select boundary default (pre sub vertex) = select (boundary.pull sub) default vertex := by
  classical
  let fromBefore := vertexSub (pre sub vertex)
  let fromAfter := sub.thenDo (vertexSub vertex)
  have same : CubeEquivalent fromAfter fromBefore := vertex_square sub vertex
  change (if seen : face.holds fromBefore then (boundary.value fromBefore seen).2 Fin.elim0 else default) =
    (if seen : face.holds fromAfter then (boundary.value fromAfter seen).2 Fin.elim0 else default)
  by_cases before : face.holds fromBefore
  · have after := (face.congruent same).mpr before
    rw [dite_eq_left before, dite_eq_left after]
    exact congrArg (fun value => value.2 Fin.elim0) (boundary.congruent same after before).symm
  · have after := fun seen => before ((face.congruent same).mp seen)
    rw [dite_eq_right before, dite_eq_right after]

private theorem select_agrees {d e : Nat} {face : Extent d} (boundary : Partial (family A Label).family.total face)
    (default : Label) (sub : CubeSub d e) (seen : face.holds sub) (vertex : Vertex e) :
    select boundary default (pre sub vertex) = (boundary.value sub seen).2 vertex := by
  classical
  have after := face.stable seen (vertexSub vertex)
  have before := (face.congruent (vertex_square sub vertex)).mp after
  unfold select
  rw [dite_eq_left before]
  have reads := congrArg (fun value => value.2 Fin.elim0) (boundary.natural sub (vertexSub vertex) seen after)
  change (boundary.value sub seen).2 (pre (vertexSub vertex) Fin.elim0) =
    (boundary.value (sub.thenDo (vertexSub vertex)) after).2 Fin.elim0 at reads
  rw [restrict_vertex vertex] at reads
  exact (congrArg (fun value => value.2 Fin.elim0)
    (boundary.congruent (vertex_square sub vertex) after before)).symm.trans reads.symm

/-- The actual vertex-table display permits lifts along every stable
    extent. On each vertex, read a prescribed entry when visible and use
    the chosen default otherwise. Naturality uses the vertex square for
    the full signed cube substitution. -/
def uniform (cof : Cofibrations) (default : Label) :
    UniformFillers (over := (family A Label).family.projection) cof where
  lifts _ _ base boundary over :=
    ⟨⟨base, select boundary default⟩, rfl, fun sub seen =>
      Sigma.ext (over sub seen).symm (heq_of_eq (funext (select_agrees boundary default sub seen)))⟩
  natural _ _ boundary _ sub _ :=
    Sigma.ext rfl (heq_of_eq (funext (select_pull boundary default sub)))

end
end NatCubical.Glue.Sections.SignatureNativeVertexExtentFilling
