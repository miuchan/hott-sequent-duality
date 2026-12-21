import CubicalSignatureNativeRelativeReedyRecordedSelection
import CubicalSignatureNativeCheckedTorusProfileTableBoundary

namespace NatCubical.Glue.Sections.SignatureNativeRelativeReedyRecordedSelection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow models)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusProfileTableBoundary (refinement_heq)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeRelativeReedyProfileSelection (shape normalized boundary_selected)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownOutgoingMatchingKan (Assoc)

universe u a b

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))
  (input : BrownDiagramMatching.Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (assoc : Assoc input) (cut extra : Nat)
  (boundaryLeft : ∀ j, input.rank j < cut →
    (input.sort j).left.display.value.Preserves (input.sort j).apex.family.kan (geometric site host converts X).family.kan)
  (boundaryRight : ∀ j, input.rank j < cut →
    (input.sort j).right.display.value.Preserves (input.sort j).apex.family.kan (geometric site host converts Y).family.kan)
  (boundaryEdges : ∀ {j k : input.Node} (edge : input.Edge j k), input.rank j < cut →
    (input.arrow edge).value.display.value.Preserves (input.sort j).apex.family.kan (input.sort k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, input.Edge j k))
  (bound : ∀ i, input.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ input.rank i → BoundaryCase site.input Globular.{u} input assoc cut extra i (bound i))
  (checks : ∀ i, input.rank i < cut → ChecksJ site host converts (input.sort i).apex)

local notation "S" => shape site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage

private abbrev presetRoofs (X Y : RecordedModel (D site host converts)) :=
  Cocycle (D := models (D site host converts)) (fun {_ _} f => (installed site host converts).Marked f.old) X Y

private abbrev atNode : input.Node → presetRoofs site host converts X Y := roof site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks

local notation "R" => atNode site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks

local notation "O" => SignatureNativeRelativeReedyProfileSelection.original site host converts X Y input assoc cut extra boundaryLeft
  boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage

/-- The whole selected name at a retained vertex agrees with its original cap. -/
theorem kept_name (i : input.Node) (hit : input.rank i < cut) : ((R) i).apex.geometry.map.value = (O i).map.value :=
  congrArg (fun line => line.endpoint true)
    (SignatureNativeRelativeReedyProfileSelection.fixed_line site host converts X Y input assoc cut extra
      boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks i hit)

private theorem sameCap {A B : RecordedModel (D site host converts)}
    (old : A.old = B.old) (cap : HEq A.geometry.map.value B.geometry.map.value) : A = B := by
  rcases A with ⟨a, ⟨am, amCheck⟩⟩
  rcases B with ⟨b, ⟨bm, bmCheck⟩⟩
  change a = b at old
  subst b
  have nameEq : am = bm := FamilyMap.equal_of_value_eq fun p =>
    congrArg (fun map => map.apply p) (eq_of_heq cap)
  subst bm
  rfl

private theorem sameRecordedRoof {C : PrincipalMatching.SortCategory.{a,b}}
    {native : SignatureNativeCheckedTorusFifthStrict.Diagram.{u,a,b} C}
    {source target : RecordedModel native} {mark : ∀ {A B : C.Obj}, C.Hom A B → Prop}
    {A B : Cocycle (D := models native) (fun {_ _} f => mark f.old) source target}
    (cap : A.apex = B.apex) (left : HEq A.left.old B.left.old) (right : HEq A.right.old B.right.old) : A = B := by
  rcases A with ⟨a, al, ar, coverA⟩
  rcases B with ⟨b, bl, br, coverB⟩
  change a = b at cap
  subst b
  cases (RecordedArrow.ext (eq_of_heq left) : al = bl)
  cases (RecordedArrow.ext (eq_of_heq right) : ar = br)
  rfl

/-- A prescribed recorded boundary roof is returned intact when the
    original raw name and two strict prefix legs specify that roof. -/
theorem kept_recorded_roof (i : input.Node) (hit : input.rank i < cut)
    (preset : presetRoofs site host converts X Y)
    (old : ((R) i).apex.old = preset.apex.old)
    (cap : HEq (O i).map.value preset.apex.geometry.map.value)
    (left : HEq ((R) i).left.old preset.left.old) (right : HEq ((R) i).right.old preset.right.old) :
    (R) i = preset :=
  sameRecordedRoof
    (sameCap site host converts old
      ((heq_of_eq (kept_name site host converts X Y input assoc cut extra boundaryLeft boundaryRight
        (@boundaryEdges) smallArity smallSlots bound coverage checks i hit)).trans cap))
    left right

/-- Once the retained roofs are read, an edge with the prescribed
    original prefix map is exactly the original recorded refinement. -/
theorem kept_recorded_refinement {i j : input.Node} (edge : input.Edge i j)
    {presetI presetJ : presetRoofs site host converts X Y}
    (source : (R) i = presetI) (target : (R) j = presetJ)
    (preset : Cocycle.Refinement (D := models (D site host converts))
      (fun {_ _} f => (installed site host converts).Marked f.old) presetI presetJ)
    (old : HEq (refinement site host converts X Y input assoc cut extra boundaryLeft boundaryRight
      (@boundaryEdges) smallArity smallSlots bound coverage checks edge).value.old preset.value.old) :
    HEq (refinement site host converts X Y input assoc cut extra boundaryLeft boundaryRight
      (@boundaryEdges) smallArity smallSlots bound coverage checks edge) preset :=
  refinement_heq (D site host converts) X Y (@(installed site host converts).Marked) source target old

end
end NatCubical.Glue.Sections.SignatureNativeRelativeReedyRecordedSelection
