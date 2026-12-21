import CubicalSignatureNativeSignedSpanGlueLine

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueNaturality

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder reindexArrow reindexArrow_apply_project reindexArrow_then)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeSignedSpanGlueData (face ambient forward_base forward_value)
open SignatureNativeSignedSpanGlueLine (line raw rawSigned newLineToRaw newLineToRaw_over include_reads)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove Line spans category)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u

noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A)

abbrev EndpointCategory := SignatureNativeUniverseRoofs.category A

/-- A marked endpoint span equipped with two literal sections. These
    are data on the actual span, rather than presumed natural choices
    of section for arbitrary original refinements. -/
structure SectionedSpan where
  span : EndpointSpan ends
  sections : ∀ side, Arrow (ends side) span.apex
  split : ∀ side, (sections side).thenFamily (span.leg side) = (EndpointCategory (A := A)).id (ends side)

structure Move (first next : SectionedSpan ends) where
  span : SpanMove ends first.span next.span
  preserves : ∀ side, (first.sections side).thenFamily span.value = next.sections side

variable {ends}

theorem Move.ext {X Y : SectionedSpan ends} {first next : Move ends X Y}
    (same : first.span.value = next.span.value) : first = next := by
  have sameSpan := SpanMove.ext ends same
  cases first
  cases next
  cases sameSpan
  rfl

variable (ends)

def sectionedCategory : SortCategory where
  Obj := SectionedSpan ends
  Hom := Move ends
  id X := ⟨(spans ends).id X.span, fun side => (EndpointCategory (A := A)).then_id (X.sections side)⟩
  thenDo {X _ _} first next := ⟨(spans ends).thenDo first.span next.span, fun side =>
    ((EndpointCategory (A := A)).assoc (X.sections side) first.span.value next.span.value).symm.trans
      ((congrArg (fun f => f.thenFamily next.span.value) (first.preserves side)).trans (next.preserves side))⟩
  id_then f := Move.ext ((EndpointCategory (A := A)).id_then f.span.value)
  then_id f := Move.ext ((EndpointCategory (A := A)).then_id f.span.value)
  assoc f g h := Move.ext ((EndpointCategory (A := A)).assoc f.span.value g.span.value h.span.value)

variable {ends}

abbrev glueData (X : SectionedSpan ends) := raw X.span X.sections

abbrev extension (X : SectionedSpan ends) :=
  SignatureNativeSignedSpanGlueFibreExtension.extension X.span X.sections X.split

abbrev realize (X : SectionedSpan ends) := line X.span X.sections (extension X)

private abbrev chart (X : SectionedSpan ends) := newLineToRaw X.span X.sections (extension X)

section Raw

variable {X Y Z : SectionedSpan ends} (f : Move ends X Y)

private abbrev apexMap := reindexArrow (intervalDrop A) f.span.value
private abbrev apexChart (S : SectionedSpan ends) := S.span.apex.family.reindexFamilyMap (intervalDrop A)

private theorem forward_reads {d : Nat} (point : (glueData X).Part.At d) :
    (apexMap f).value.apply ((glueData X).forward.apply point) = (glueData Y).forward.apply point := by
  apply (Y.span.apex.family.reindexLift (intervalDrop A)).ext
  · exact ((apexMap f).over ((glueData X).forward.apply point)).trans
      ((forward_base ends X.span X.sections point).trans (forward_base ends Y.span Y.sections point).symm)
  · exact (reindexArrow_apply_project (intervalDrop A) f.span.value ((glueData X).forward.apply point)).trans
      ((congrArg f.span.value.value.apply (forward_value ends X.span X.sections point)).trans
        ((congrArg (fun arrow : Arrow (ends point.1) Y.span.apex => arrow.value.apply point.2)
          (f.preserves point.1)).trans (forward_value ends Y.span Y.sections point).symm))

/-- The original raw Glue comparison keeps the signed input exactly
    fixed and acts on the base by the original reindexed apex arrow. -/
def rawComparison : Data.GlueComparison (glueData X) (glueData Y) (Map.identityMap (Cylinder A)) where
  face _ := Iff.rfl
  base := apexMap f
  part := FamilyMap.identityFamily (glueData X).partOver
  forward := forward_reads f

abbrev rawMap : Map (glueData X).glued (glueData Y).glued := (rawComparison f).familyMap.value

theorem rawMap_signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (rawMap f).apply ((rawSigned X.span X.sections side).value.apply point) =
      (rawSigned Y.span Y.sections side).value.apply point := by
  refine Sigma.ext rfl (heq_of_eq (Data.Value.ext_components (forward_reads f ⟨side, point⟩) ?_))
  intro e sub active
  rfl

theorem rawMap_id {d : Nat} (point : (glueData X).glued.At d) :
    (rawMap ((sectionedCategory ends).id X)).apply point = point := by
  refine Sigma.ext rfl (heq_of_eq (Data.Value.ext_components ?_ (fun _ _ => rfl)))
  change (apexMap ((sectionedCategory ends).id X)).value.apply point.2.base = point.2.base
  let origin := point.2.base
  apply (X.span.apex.family.reindexLift (intervalDrop A)).ext
  · exact (apexMap ((sectionedCategory ends).id X)).over origin
  · exact reindexArrow_apply_project (intervalDrop A) ((EndpointCategory (A := A)).id X.span.apex) origin

theorem rawMap_comp (g : Move ends Y Z) {d : Nat} (point : (glueData X).glued.At d) :
    (rawMap ((sectionedCategory ends).thenDo f g)).apply point = (rawMap g).apply ((rawMap f).apply point) := by
  refine Sigma.ext rfl (heq_of_eq (Data.Value.ext_components ?_ (fun _ _ => rfl)))
  exact congrArg (fun m : Arrow (ambient ends X.span) (ambient ends Z.span) => m.value.apply point.2.base)
    (reindexArrow_then (intervalDrop A) f.span.value g.span.value)

end Raw

section Lines

variable {X Y Z : SectionedSpan ends} (f : Move ends X Y)

private theorem chartBack_base {d : Nat} (point : (glueData X).glued.At d) :
    ((chart X).backward.apply point).1 = point.1 := congrArg Sigma.fst ((chart X).forward_backward point)

/-- Use the two exact whole-line charts around the raw comparison. The
    resulting arrow strictly preserves each original signed inclusion. -/
def mapLine : SignatureNativeFixedCodeLineTransport.Move ends (realize X) (realize Y) where
  whole := ⟨(chart X).forward.thenMap ((rawMap f).thenMap (chart Y).backward), fun point => chartBack_base _⟩
  signed side := Map.equal_of_apply_eq fun point => by
    change (chart Y).backward.apply ((rawMap f).apply
      ((chart X).forward.apply (((realize X).include side).value.apply point))) =
      ((realize Y).include side).value.apply point
    rw [show (chart X).forward.apply (((realize X).include side).value.apply point) = _ from
      include_reads X.span X.sections (extension X) side point, rawMap_signed f side point]
    exact (congrArg (chart Y).backward.apply (include_reads Y.span Y.sections (extension Y) side point).symm).trans
      ((chart Y).backward_forward _)

theorem mapLine_id (X : SectionedSpan ends) :
    mapLine ((sectionedCategory ends).id X) = (category ends).id (realize X) := by
  apply SignatureNativeFixedCodeLineTransport.Move.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  change (chart X).backward.apply ((rawMap ((sectionedCategory ends).id X)).apply ((chart X).forward.apply point)) = point
  rw [rawMap_id]
  exact (chart X).backward_forward point

theorem mapLine_comp (g : Move ends Y Z) :
    mapLine ((sectionedCategory ends).thenDo f g) = (category ends).thenDo (mapLine f) (mapLine g) := by
  apply SignatureNativeFixedCodeLineTransport.Move.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  let old := (chart X).forward.apply point
  change (chart Z).backward.apply ((rawMap ((sectionedCategory ends).thenDo f g)).apply old) =
    (chart Z).backward.apply ((rawMap g).apply ((chart Y).forward.apply ((chart Y).backward.apply ((rawMap f).apply old))))
  rw [rawMap_comp, (chart Y).forward_backward]

end Lines

/-- The native fixed-endpoint realization is strictly functorial on
    the original span maps that preserve the specified sections. -/
def realizationFunctor (ends : Bool → Model A) : Functor (sectionedCategory ends) (category ends) where
  obj := realize
  map := mapLine
  map_id := mapLine_id
  map_comp := mapLine_comp

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueNaturality
