import CubicalSignatureNativePrefixMemberIdentitySemantics

namespace NatCubical.Glue.Sections.SignatureNativePrefixMemberIdentitySections

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixRelativeIdentityRequests (identity parameter whole)
open SignatureNativePrefixMemberIdentitySemantics (family presentation proofLine proofLine_end proofLine_projects)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths endpoint constant applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S E I : Shape P} {over : Morphism E I} (display : Presentation over)
  (index : Morphism S I) (ends : Bool → Morphism S E) (typed : ∀ side, (ends side).thenMap over = index)
  (X : C.Obj)

variable (over) in
/-- Complete checked paths at the demanded indices, with the original
    endpoint sections and the full constant index line. -/
structure Lines where
  value : Map (S.space X) (paths (E.space X))
  signed : ∀ side, value.thenMap (endpoint (E.space X) side) = (ends side).map X
  project : value.thenMap (applyPaths (over.map X)) = (index.map X).thenMap (constant (I.space X))

namespace Lines

theorem ext {first next : Lines over index ends X} (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

end Lines

abbrev Proofs := FamilyMap (Map.identityMap (S.space X))
  (family display index ends typed X).family.projection (Map.identityMap (S.space X))

private def pair (lines : Lines over index ends X) :
    Map (S.space X) ((identity over index ends typed).space X) where
  apply point := ⟨(point, lines.value.apply point), Subtype.ext (Prod.ext
    (funext fun side => congrArg (fun map => map.apply point) (lines.signed side.down))
    (congrArg (fun map => map.apply point) lines.project))⟩
  natural point sub := Subtype.ext (Prod.ext rfl (lines.value.natural point sub))

private abbrev represented := presentation display index ends typed

/-- A member of the compact proof display is determined by its actual
    parameter and entire line, including all higher coordinates. -/
theorem proof_ext {d : Nat} {first next : (family display index ends typed X).family.total.At d}
    (sameBase : (family display index ends typed X).family.projection.apply first =
      (family display index ends typed X).family.projection.apply next)
    (sameLine : (proofLine display index ends typed X).apply first =
      (proofLine display index ends typed X).apply next) :
    first = next := by
  let chart := (represented display index ends typed).read X
  have reads := (represented display index ends typed).over X
  have base : (chart.forward.apply first).val.1 = (chart.forward.apply next).val.1 :=
    (congrArg (fun map => map.apply first) reads).trans
      (sameBase.trans (congrArg (fun map => map.apply next) reads).symm)
  have same : chart.forward.apply first = chart.forward.apply next := Subtype.ext (Prod.ext base sameLine)
  exact (chart.backward_forward first).symm.trans ((congrArg chart.backward.apply same).trans (chart.backward_forward next))

/-- Pair each original parameter with the proposed complete path and
    name it in the actual small relative proof family. -/
def name (lines : Lines over index ends X) : Proofs display index ends typed X where
  value := (pair index ends typed X lines).thenMap (((represented display index ends typed).read X).backward)
  over point := by
    let original := (pair index ends typed X lines).apply point
    let read := (represented display index ends typed).read X
    exact (congrArg (fun map => map.apply (read.backward.apply original)) ((represented display index ends typed).over X)).symm.trans
      (congrArg ((parameter over index ends typed).map X).apply (read.forward_backward original))

/-- Section evaluation exposes the old two endpoints and the complete
    index line on every exterior cube. -/
def read (proof : Proofs display index ends typed X) : Lines over index ends X where
  value := proof.value.thenMap (proofLine display index ends typed X)
  signed side := by
    have base : proof.value.thenMap (family display index ends typed X).family.projection =
        Map.identityMap (S.space X) := Map.equal_of_apply_eq proof.over
    exact (congrArg proof.value.thenMap (proofLine_end display index ends typed X side)).trans
      (congrArg (fun move => move.thenMap ((ends side).map X)) base)
  project := by
    have base : proof.value.thenMap (family display index ends typed X).family.projection =
        Map.identityMap (S.space X) := Map.equal_of_apply_eq proof.over
    exact (congrArg proof.value.thenMap (proofLine_projects display index ends typed X)).trans
      (congrArg (fun move => (move.thenMap (index.map X)).thenMap (constant (I.space X))) base)

theorem read_name (lines : Lines over index ends X) : read display index ends typed X (name display index ends typed X lines) = lines := by
  apply Lines.ext
  apply Map.equal_of_apply_eq
  intro d point
  let original := (pair index ends typed X lines).apply point
  let chart := (represented display index ends typed).read X
  change ((whole over index ends typed).map X).apply (chart.forward.apply (chart.backward.apply original)) =
    ((whole over index ends typed).map X).apply original
  exact congrArg ((whole over index ends typed).map X).apply
    (chart.forward_backward original)

theorem name_read (proof : Proofs display index ends typed X) :
    name display index ends typed X (read display index ends typed X proof) = proof := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let chosen := proof.value.apply point
  let chart := (represented display index ends typed).read X
  have base : (chart.forward.apply chosen).val.1 = point :=
    (congrArg (fun map => map.apply chosen) ((represented display index ends typed).over X)).trans (proof.over point)
  have agrees : (pair index ends typed X (read display index ends typed X proof)).apply point = chart.forward.apply chosen := by
    apply Subtype.ext
    refine Prod.ext base.symm ?_
    change (proofLine display index ends typed X).apply chosen = ((whole over index ends typed).map X).apply (chart.forward.apply chosen)
    rfl
  exact (congrArg chart.backward.apply agrees).trans (chart.backward_forward chosen)

end
end NatCubical.Glue.Sections.SignatureNativePrefixMemberIdentitySections
