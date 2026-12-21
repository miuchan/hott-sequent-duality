import CubicalSignatureNativeKanGraphFactorization

namespace NatCubical.Glue.Sections.SignatureNativeKanGraphRefinementReflection

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanGraphFactorization (nativeModel nativeLeft nativeLeft_preserves nativeLeft_reads nativeSeed)

universe u

noncomputable section

section Split

variable {E F S T A B : Context.{u}} {p : Map E A} {q : Map F B} {a : Map S A} {b : Map T B} {change : Map A B}
    (before : FamilyMap p a (Map.identityMap A)) (after : FamilyMap q b (Map.identityMap B))
    (lower : FamilyMap a b change) (upper : FamilyMap p q change)
    (incl : FamilyMap a p (Map.identityMap A)) (split : incl.value.thenMap before.value = Map.identityMap S)
    (square : upper.value.thenMap after.value = before.value.thenMap lower.value)
    (firstKan : Kan Cofibrations.original p) (nextKan : Kan Cofibrations.original q)
    (sourceKan : Kan Cofibrations.original a) (targetKan : Kan Cofibrations.original b)

include split in
private theorem section_box {d : Nat} (box : Box a d) : before.mapBox (incl.mapBox box) = box :=
  let equal : incl.thenFamily before = FamilyMap.identityFamily a :=
    FamilyMap.equal_of_value_eq fun site => congrArg (fun map => map.apply site) split
  (FamilyMap.mapBox_then incl before box).trans
    ((congrArg (fun map => map.mapBox box) equal).trans (FamilyMap.mapBox_identity box))

include square in
private theorem square_box {d : Nat} (box : Box p d) :
    after.mapBox (upper.mapBox box) = lower.mapBox (before.mapBox box) :=
  let same : upper.thenFamily after = before.thenFamily lower :=
    FamilyMap.equal_of_value_eq fun site => congrArg (fun map => map.apply site) square
  (FamilyMap.mapBox_then upper after box).trans
    ((congrArg (fun map => map.mapBox box) same).trans (FamilyMap.mapBox_then before lower box).symm)

include split square in
/-- If both left projections and their comparison preserve chosen Kan,
    the old refinement preserves chosen Kan as soon as the source left
    projection has a strict section on the underlying family. -/
theorem reflects (first : before.Preserves firstKan sourceKan) (next : after.Preserves nextKan targetKan)
    (keeps : upper.Preserves firstKan nextKan) : lower.Preserves sourceKan targetKan := by
  intro d box allowed
  let raised := incl.mapBox box
  have read : before.mapBox raised = box := section_box before incl split box
  calc
    lower.value.apply (sourceKan.compose box allowed) =
        lower.value.apply (sourceKan.compose (before.mapBox raised) allowed) :=
      congrArg lower.value.apply (sourceKan.compose_equal read.symm _ _)
    _ = lower.value.apply (before.value.apply (firstKan.compose raised allowed)) :=
      congrArg lower.value.apply (first raised allowed).symm
    _ = after.value.apply (upper.value.apply (firstKan.compose raised allowed)) :=
      (congrArg (fun map => map.apply (firstKan.compose raised allowed)) square).symm
    _ = after.value.apply (nextKan.compose (upper.mapBox raised) allowed) :=
      congrArg after.value.apply (keeps raised allowed)
    _ = targetKan.compose (after.mapBox (upper.mapBox raised)) allowed := next _ _
    _ = targetKan.compose (lower.mapBox box) allowed :=
      targetKan.compose_equal ((square_box before after lower upper square raised).trans (congrArg lower.mapBox read)) _ _

end Split

section Graph

variable {S T R W A B C D : Context.{u}} {first : Map S A} {target : Map T B}
    {next : Map R C} {nextTarget : Map W D} {base : Map A B} {nextBase : Map C D} {change : Map A C}
    (oldGraph : FamilyMap first target base) (newGraph : FamilyMap next nextTarget nextBase)
    (firstKan : Kan Cofibrations.original first) (targetKan : Kan Cofibrations.original target)
    (nextKan : Kan Cofibrations.original next) (nextTargetKan : Kan Cofibrations.original nextTarget)
    (smallS : Small.{u} S) (smallT : Small.{u} T) (smallR : Small.{u} R) (smallW : Small.{u} W)

private abbrev before := nativeModel oldGraph firstKan targetKan smallS smallT
private abbrev after := nativeModel newGraph nextKan nextTargetKan smallR smallW
private abbrev left := nativeLeft oldGraph firstKan targetKan smallS smallT
private abbrev last := nativeLeft newGraph nextKan nextTargetKan smallR smallW

private def sectionMap : FamilyMap first (before oldGraph firstKan targetKan smallS smallT).family.projection (Map.identityMap A) where
  value := nativeSeed oldGraph firstKan targetKan smallS smallT
  over old :=
    ((left oldGraph firstKan targetKan smallS smallT).over ((nativeSeed oldGraph firstKan targetKan smallS smallT).apply old)).symm.trans
      (congrArg (fun value => first.apply (value.apply old)) (nativeLeft_reads oldGraph firstKan targetKan smallS smallT))

variable (original : FamilyMap first next change)
    (compare : FamilyMap (before oldGraph firstKan targetKan smallS smallT).family.projection
      (after newGraph nextKan nextTargetKan smallR smallW).family.projection change)

/-- For the exact small graph completions, preserving the chosen
    operations along a comparison over the old source forces the old
    source arrow itself to preserve the chosen operations. -/
theorem native_reflects
    (triangle : compare.value.thenMap (last newGraph nextKan nextTargetKan smallR smallW).value =
      (left oldGraph firstKan targetKan smallS smallT).value.thenMap original.value)
    (keeps : compare.Preserves (before oldGraph firstKan targetKan smallS smallT).kan
      (after newGraph nextKan nextTargetKan smallR smallW).kan) : original.Preserves firstKan nextKan :=
  reflects (left oldGraph firstKan targetKan smallS smallT) (last newGraph nextKan nextTargetKan smallR smallW)
    original compare (sectionMap oldGraph firstKan targetKan smallS smallT)
    (nativeLeft_reads oldGraph firstKan targetKan smallS smallT) triangle
    (before oldGraph firstKan targetKan smallS smallT).kan (after newGraph nextKan nextTargetKan smallR smallW).kan
    firstKan nextKan (nativeLeft_preserves oldGraph firstKan targetKan smallS smallT)
    (nativeLeft_preserves newGraph nextKan nextTargetKan smallR smallW) keeps

end Graph
end
end NatCubical.Glue.Sections.SignatureNativeKanGraphRefinementReflection
