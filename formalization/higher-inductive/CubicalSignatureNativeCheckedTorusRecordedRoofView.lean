import CubicalSignatureNativeCheckedTorusRecordedGlobal
import CubicalSignatureNativeSmallAttachmentRoofConnector
import CubicalSignatureOperationalHypercovers

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedRoofView

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u x y p q

noncomputable section

section General

variable {S : SortCategory.{x,y}} {C : SortCategory.{p,q}} (F : Functor S C)
  (weak : ∀ {A B : S.Obj}, S.Hom A B → Prop) (marked : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  (preserves : ∀ {A B : S.Obj} (edge : S.Hom A B), weak edge → marked (F.map edge))
  (X Y : S.Obj)

private def viewRoof (R : Cocycle weak X Y) : Cocycle marked (F.obj X) (F.obj Y) :=
  ⟨F.obj R.apex, F.map R.left, F.map R.right, preserves R.left R.cover⟩

private def viewArrow {A B : Cocycle weak X Y} (edge : Cocycle.Refinement weak A B) :
    Cocycle.Refinement marked (viewRoof F weak marked (@preserves) X Y A) (viewRoof F weak marked (@preserves) X Y B) :=
  ⟨F.map edge.value,
    (F.map_comp edge.value B.left).symm.trans (congrArg F.map edge.left),
    (F.map_comp edge.value B.right).symm.trans (congrArg F.map edge.right)⟩

/-- Render every original marked roof and strict refinement, preserving
    both of its actual triangles before localization. -/
def render : Functor (Cocycle.category weak X Y) (Cocycle.category marked (F.obj X) (F.obj Y)) where
  obj := viewRoof F weak marked (@preserves) X Y
  map := viewArrow F weak marked (@preserves) X Y
  map_id roof := Cocycle.Refinement.ext marked (F.map_id roof.apex)
  map_comp first next := Cocycle.Refinement.ext marked (F.map_comp first.value next.value)

variable (injects : Function.Injective F.obj)
  (reflects : ∀ {A B : S.Obj} {first next : S.Hom A B}, F.map first = F.map next → first = next)

include injects reflects in
/-- Rendering reflects exact equality of a kept whole roof. -/
theorem render_injective : Function.Injective (render F weak marked (@preserves) X Y).obj := by
  rintro ⟨a, l, r, cover⟩ ⟨b, l', r', cover'⟩ same
  have apex : a = b := injects (congrArg Cocycle.apex same)
  subst b
  have leftRead : HEq (F.map l) (F.map l') := by
    exact (Cocycle.mk.inj same).2.1
  have rightRead : HEq (F.map r) (F.map r') := by
    exact (Cocycle.mk.inj same).2.2
  cases reflects (eq_of_heq leftRead)
  cases reflects (eq_of_heq rightRead)
  rfl

include reflects in
/-- Rendering also reflects exact equality of the kept strict refinement. -/
theorem render_faithful {A B : Cocycle weak X Y} {first next : Cocycle.Refinement weak A B}
    (same : (render F weak marked (@preserves) X Y).map first = (render F weak marked (@preserves) X Y).map next) : first = next :=
  Cocycle.Refinement.ext weak (reflects (congrArg Cocycle.Refinement.value same))

end General

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeTorusRecordedModels (Globular)

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)
private abbrev weak := @RecordedMarked K P scope site host (@converts)
private abbrev geoMark := @Marks K P site.input Globular.{u}

variable (X Y : RecordedModel (D site host converts))

/-- Render the native selected roof category over its two original endpoints. -/
def geometric := render (view site host converts) (@weak K P scope site host (@converts)) (geoMark site)
  (fun {A B} edge proof => (@mark_agrees K P scope site host (@converts) A B edge).mpr proof) X Y


end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedRoofView
