import CubicalSignatureNativeCheckedTorusRecordedArrows
import CubicalSignatureOperationalHypercovers
import CubicalSignatureNativeCheckedTorusOrdinalFunctor

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedRoofAssembly

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open OperationalHypercovers (Cocycle)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow models)
open SignatureNativeCheckedTorusOrdinalMatching (ranked)

universe u a b

section Diagram

variable {C : SortCategory.{a,b}} (D : Diagram.{u,a,b} C)
  (marked : ∀ {A B : RecordedModel D}, RecordedArrow D A B → Prop)
  {J : SortCategory.{u+1,u+1}} (original : Shape J)

/-- Actual recorded names and proper arrows on the index category with
    its two outer vertices adjoined. The marks are required at left legs. -/
structure Data where
  vertex : Sum original.Node Bool → RecordedModel D
  refine : ∀ {i j : original.Node}, original.Edge i j → RecordedArrow D (vertex (.inl i)) (vertex (.inl j))
  leg : ∀ (i : original.Node) (side : Bool), RecordedArrow D (vertex (.inl i)) (vertex (.inr side))
  refine_comp : ∀ {i j k : original.Node} (first : original.Edge i j) (next : original.Edge j k),
    refine (original.compose first next) = (refine first).thenMap (refine next)
  triangle : ∀ {i j : original.Node} (edge : original.Edge i j) (side : Bool),
    (refine edge).thenMap (leg j side) = leg i side
  leftMarked : ∀ i : original.Node, marked (leg i false)

variable {D marked original} (table : Data D (@marked) original)

/-- The selected name and original marked left leg give a genuine
    object of the recorded roof category. -/
def roof (i : original.Node) : Cocycle (D := models D) (@marked) (table.vertex (.inr false)) (table.vertex (.inr true)) where
  apex := table.vertex (.inl i)
  left := table.leg i false
  right := table.leg i true
  cover := table.leftMarked i

/-- Both outer triangles are the original strict line coherences. -/
def refine {i j : original.Node} (edge : original.Edge i j) :
    Cocycle.Refinement (D := models D) (@marked) (roof table i) (roof table j) where
  value := table.refine edge
  left := table.triangle edge false
  right := table.triangle edge true

theorem refine_comp {i j k : original.Node} (first : original.Edge i j) (next : original.Edge j k) :
    refine table (original.compose first next) = @Cocycle.Refinement.compose (models D) (@marked)
      (table.vertex (.inr false)) (table.vertex (.inr true)) (roof table i) (roof table j) (roof table k)
      (refine table first) (refine table next) :=
  @Cocycle.Refinement.ext (models D) (@marked) (table.vertex (.inr false)) (table.vertex (.inr true))
    (roof table i) (roof table k) _ _ (table.refine_comp first next)

end Diagram

variable {C : SortCategory.{a,b}} {D : Diagram.{u,a,b} C}
  {marked : ∀ {A B : RecordedModel D}, RecordedArrow D A B → Prop}
  (n : Nat) (table : Data D (@marked) (ranked.{u} n))

/-- A whole selected ordinal diagram is a strict functor to actual
    recorded roofs with both strict triangles and all identities. -/
def chain := @SignatureNativeCheckedTorusOrdinalFunctor.extend n
  (Cocycle.category (D := models D) (@marked) (table.vertex (.inr false)) (table.vertex (.inr true)))
  (roof table) (fun {_ _} edge => refine table edge) (fun {_ _ _} first next => refine_comp table first next)

theorem chain_map {i j : (ranked.{u} n).Node} (edge : (ranked.{u} n).Edge i j) :
    (chain n table).map ((ranked.{u} n).arrow edge) = refine table edge :=
  @SignatureNativeCheckedTorusOrdinalFunctor.map_proper n
    (Cocycle.category (D := models D) (@marked) (table.vertex (.inr false)) (table.vertex (.inr true)))
    (roof table) (fun {_ _} edge => refine table edge) (fun {_ _ _} first next => refine_comp table first next) i j edge

end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedRoofAssembly
