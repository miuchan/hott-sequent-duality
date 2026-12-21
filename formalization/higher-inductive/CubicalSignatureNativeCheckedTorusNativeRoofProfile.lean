import CubicalSignatureNativeCheckedTorusRoofRetag

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusNativeRoofProfile

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg recover_selected)
open SignatureNativeCheckedTorusShapeModels (forgetPrefix)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u a b

noncomputable section

section Cast

variable {C : SortCategory.{a,b}} {U V X Y : C.Obj} (target : X = Y)
  (first : C.Hom U V) (next : C.Hom V X)

private theorem cast_target_comp :
    cast (congrArg (C.Hom U) target) (C.thenDo first next) = C.thenDo first (cast (congrArg (C.Hom V) target) next) := by
  cases target
  rfl

end Cast

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev attached := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)
private abbrev C := (installed site host converts).models
private abbrev rendered (X : RecordedModel (D site host converts)) : Model (attached site) :=
  (@global K P scope site host (@converts)).obj X

private abbrev prefixFunctor := @forgetPrefix K P scope site host (@converts) Globular.{u} globularWedge.{u}

variable {A B : Model (attached site)} {X : RecordedModel (D site host converts)}
  (edge : Arrow A B) (first : Arrow A (rendered site host converts X)) (next : Arrow B (rendered site host converts X))

/-- A strict geometric refinement triangle recovers its actual strict
    triangle in the original four-declaration prefix category. -/
theorem nativeLeg_triangle (same : edge.thenDo next = first) :
    (C site host converts).thenDo (@checkedArrow K P scope site host (@converts) A B edge)
      (@nativeLeg K P scope site host (@converts) B X next) = @nativeLeg K P scope site host (@converts) A X first := by
  let view := prefixFunctor site host converts
  let endpoint := @recover_selected K P scope site host (@converts) X
  have comp : (C site host converts).thenDo (view.map edge) (view.map next) = view.map first :=
    (view.map_comp edge next).symm.trans (congrArg view.map same)
  exact (cast_target_comp endpoint (view.map edge) (view.map next)).symm.trans
    (congrArg (cast (congrArg ((C site host converts).Hom (view.obj A)) endpoint)) comp)


end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusNativeRoofProfile
