import CubicalRussellUaPatchReindex
import CubicalFibrantReindexIso
import CubicalRussellDirectConnectionPath

namespace NatCubical.Glue.Sections.Russell.UaReindex

open BoundSides (CubeSub)

universe u

variable {d : Nat} (A B : RussellCode.{u} d) (equivalence : RelativeEquivalence A B)

abbrev path :=
  uaPathOfEquivalence A B equivalence.forward equivalence.fibreExtension

abbrev code := (path A B equivalence).value

variable {e : Nat} (sub : CubeSub d e)

private abbrev newInput :=
  patchedInput (source sub A) (target sub B) (equivalence.reindex (cubeMap sub))

private abbrev oldPresentation := (patchedInput A B equivalence).normalizedPresentation

private abbrev newPresentation := (newInput A B equivalence sub).normalizedPresentation

def toDisplayed :
    FamilyMap (code (source sub A) (target sub B) (equivalence.reindex (cubeMap sub))).family.projection
      (code A B equivalence).family.projection (cubeMap sub.lift) :=
  ((newPresentation A B equivalence sub).encode.thenFamily (patchedComparison sub A B equivalence).familyMap).thenFamily
    (oldPresentation A B equivalence).decode

def toDisplayed_lift : (toDisplayed A B equivalence sub).Lift :=
  let first := newPresentation A B equivalence sub
  let last := oldPresentation A B equivalence
  let inverse : FamilyMap.Presentation (patchedInput A B equivalence).normalizedGlueFamily.projection
      (patchedInput A B equivalence).glueData.contextMap :=
    { encode := last.decode
      decode := last.encode
      encode_decode := last.decode_encode
      decode_encode := last.encode_decode }
  (first.exactLift.thenLift (patchedLift sub A B equivalence)).thenLift inverse.exactLift

theorem toDisplayed_preserves :
    (toDisplayed A B equivalence sub).Preserves
      (code (source sub A) (target sub B) (equivalence.reindex (cubeMap sub))).kan (code A B equivalence).kan := by
  intro f box allowed
  exact (FamilyMap.Preserves.thenFamily
    (FamilyMap.Preserves.thenFamily
      ((newPresentation A B equivalence sub).encode_preserves
        (patchedRawKan (source sub A) (target sub B) (equivalence.reindex (cubeMap sub))))
      (patchedRawKan_pull sub A B equivalence))
    ((oldPresentation A B equivalence).decode_preserves (patchedRawKan A B equivalence))) box allowed

/-- Rebuilding ua after a name substitution and reindexing the actual
    old ua code give the same chosen Kan operation through an exact iso. -/
def uaReindexIso :
    FibrantIso (code (source sub A) (target sub B) (equivalence.reindex (cubeMap sub)))
      (russellUniverse.restrict (code A B equivalence) sub.lift) :=
  Fibrant.reindexIso (toDisplayed A B equivalence sub) (toDisplayed_lift A B equivalence sub)
    (toDisplayed_preserves A B equivalence sub)

private theorem cast_heq {first next : Type u} (same : first = next) (value : first) : HEq (cast same value) value := by
  subst next
  rfl

private theorem toDisplayed_active {f : Nat} (site : (representable (e+1)).At f)
    (active : (uaExtent e).asFace.holds site)
    (before : (code (source sub A) (target sub B) (equivalence.reindex (cubeMap sub))).family.fibre site)
    (after : (code A B equivalence).family.fibre ((cubeMap sub.lift).apply site)) (same : HEq before after) :
    (toDisplayed A B equivalence sub).value.apply ⟨site, before⟩ = ⟨(cubeMap sub.lift).apply site, after⟩ := by
  let first := newInput A B equivalence sub
  let next := patchedInput A B equivalence
  let compare := patchedComparison sub A B equivalence
  let newSite := (cubeMap sub.lift).apply site
  let visible := (compare.face site).mp active
  let oldMember := cast (first.normalizedGlueFibre_active site active) before
  let newMember := cast (next.normalizedGlueFibre_active newSite visible) after
  let oldPart : first.glueData.PartAt site := ⟨⟨⟨site, active⟩, oldMember⟩, rfl⟩
  let newPart : next.glueData.PartAt newSite := ⟨⟨⟨newSite, visible⟩, newMember⟩, rfl⟩
  have partEq : compare.mapPartAt oldPart = newPart := by
    apply Subtype.ext
    apply Sigma.ext
    · exact Subtype.ext (compare.part.over oldPart.val)
    · exact ((uaPart A B).family.realizedMap_value (faceMap sub)
        (congrArg Fibrant.family (part_pull sub A B)) oldPart.val).trans
          ((cast_heq _ _).trans (same.trans (cast_heq _ _).symm))
  have beforeRaw : first.normalizedGlueEncode.apply ⟨site, before⟩ = ⟨site, first.glueData.fromPart oldPart⟩ :=
    Sigma.ext rfl (heq_of_eq (first.normalizedGlueEncodeAt_active before active))
  have afterRaw : next.normalizedGlueEncode.apply ⟨newSite, after⟩ = ⟨newSite, next.glueData.fromPart newPart⟩ :=
    Sigma.ext rfl (heq_of_eq (next.normalizedGlueEncodeAt_active after visible))
  have rawEq : compare.familyMap.value.apply ⟨site, first.glueData.fromPart oldPart⟩ =
      ⟨newSite, next.glueData.fromPart newPart⟩ := by
    refine Sigma.ext ?_ ?_
    · rfl
    · exact heq_of_eq ((compare.map_fromPart oldPart).trans (congrArg next.glueData.fromPart partEq))
  have encoded : compare.familyMap.value.apply (first.normalizedGlueEncode.apply ⟨site, before⟩) =
      next.normalizedGlueEncode.apply ⟨newSite, after⟩ :=
    (congrArg compare.familyMap.value.apply beforeRaw).trans (rawEq.trans afterRaw.symm)
  exact (congrArg next.normalizedGlueDecode.apply encoded).trans
    ((oldPresentation A B equivalence).decode_encode ⟨newSite, after⟩)

theorem uaReindexIso_active {f : Nat} (site : (representable (e+1)).At f)
    (active : (uaExtent e).asFace.holds site)
    (before : (code (source sub A) (target sub B) (equivalence.reindex (cubeMap sub))).family.fibre site)
    (after : (russellUniverse.restrict (code A B equivalence) sub.lift).family.fibre site)
    (same : HEq before after) :
    (uaReindexIso A B equivalence sub).forward.value.apply ⟨site, before⟩ = ⟨site, after⟩ := by
  apply ((code A B equivalence).family.reindexLift (cubeMap sub.lift)).ext
  · exact (uaReindexIso A B equivalence sub).forward.over ⟨site, before⟩
  · exact (Fibrant.reindexIso_forward_project (toDisplayed A B equivalence sub)
        (toDisplayed_lift A B equivalence sub) (toDisplayed_preserves A B equivalence sub) ⟨site, before⟩).trans
      (toDisplayed_active A B equivalence sub site active before after same)

private theorem endpoint_active (edge : Bool) : (uaExtent e).holds (CubeSub.close edge) := by
  cases edge
  · exact Or.inl (Extent.newest_close_active e false)
  · exact Or.inr (Extent.newest_close_active e true)

/-- The presentation comparison is an actual higher path over the fixed
    endpoint codes. The literal code reindex equality used for path to
    equivalence is replaced here by a relative chosen-Kan isomorphism. -/
def uaReindexHomotopy :
    CodeSquare.Homotopy (path (source sub A) (target sub B) (equivalence.reindex (cubeMap sub)))
      (restrictCodePath A B (path A B equivalence) sub) := by
  let first := path (source sub A) (target sub B) (equivalence.reindex (cubeMap sub))
  let next := restrictCodePath A B (path A B equivalence) sub
  let comparison := uaReindexIso A B equivalence sub
  apply CodeSquare.asPath first next (IsoPath.code comparison)
  · intro side
    cases side
    · exact IsoPath.code_endpoint comparison false
    · exact IsoPath.code_endpoint comparison true
  · intro side
    let closed : CubeSub (e+1) e := CubeSub.close side
    have named := codePath_end (source sub A) (target sub B) next side
    have equal := (codePath_end (source sub A) (target sub B) first side).trans named.symm
    refine (IsoPath.code_relative comparison closed equal ?_).trans ?_
    · intro f site name compared before after agree
      have visible : (uaExtent e).asFace.holds ((cubeMap closed).apply name) := by
        induction name using Quot.ind with
        | mk later => exact (uaExtent e).stable (endpoint_active side) later
      exact uaReindexIso_active A B equivalence sub site (compared ▸ visible) before after agree
    · exact congrArg (fun endpoint : RussellCode.{u} e => endpoint.reindex (uaExterior e)) named

end NatCubical.Glue.Sections.Russell.UaReindex
