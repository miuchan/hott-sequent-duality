import CubicalSignatureNativeSmallKanDisplay
import CubicalSignatureNativeTorusHornPreservation
import CubicalSignatureNativeCheckedTorusWedgeAgreement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusShapeKanBridge

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallKanDisplay (model encode decode encode_decode map_preserves namedUniform)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open PrincipalMatching (SortCategory)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixUniverseModels (matchingMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor)

universe u

noncomputable section

private def swap {A C : Context.{u}} : Map (Product A C) (Product C A) :=
  ⟨Prod.swap, fun _ _ => rfl⟩

section Shape

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths) (cell : Context.{u}) (old : P.models.Obj)
  {E : Context.{u}} (over : Map E (arity.space old)) (small : Small.{u} E)
  (chosen : Kan Cofibrations.original over)
  (name : FamilyMap (snd cell (arity.space old)) over (Map.identityMap _))

/-- Install a refined total display and an entire shape name over the
    original arity. The lower-universe chart retains the chosen Kan. -/
def nameModel : Model (attachment arity cell) where
  display := ⟨old, model over small chosen⟩
  name := ⟨(swap.thenMap name.value).thenMap (encode over small).value, fun point => name.over point.swap⟩

variable {target : Model (attachment arity cell)} (base : P.models.Hom old target.old)
  (value : FamilyMap over target.project (arity.change base))
  (reads : name.value.thenMap value.value =
    (tensor (Map.identityMap cell) (arity.change base)).thenMap (swap.thenMap target.name.value))

/-- Conjugate a leg of a refined total presheaf to the literal
    reified display and use the unchanged strict whole-name equation. -/
def nameArrow : Arrow (nameModel arity cell old over small chosen name) target where
  display := ⟨base, (decode over small).thenFamily value⟩
  reads :=
    (congrArg (fun map => ((swap.thenMap name.value).thenMap map).thenMap value.value) (encode_decode over small)).trans
      (congrArg swap.thenMap reads)

theorem nameArrow_preserves (preserves : value.Preserves chosen target.family.kan) :
    (nameArrow arity cell old over small chosen name base value reads).display.value.Preserves
      (nameModel arity cell old over small chosen name).family.kan target.family.kan :=
  map_preserves over small chosen value target.family.kan preserves

/-- The raw leg's literal matching map over the original apex arity. -/
def rawMatch : Map E ((arity.change base).pullback target.project) where
  apply point := ⟨(value.value.apply point, over.apply point), (value.over point).symm⟩
  natural point sub := Subtype.ext (Prod.ext (value.value.natural point sub) (over.natural point sub))

private theorem matching_chart :
    matchingMap (nameArrow arity cell old over small chosen name base value reads).display =
      (decode over small).value.thenMap (rawMatch arity cell old over base value) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl ((decode over small).over point).symm)

/-- A uniform left matching lift remains a uniform lift after the
    exact small-display reification. -/
def nameArrow_uniform (uniform : UniformFillers (over := rawMatch arity cell old over base value) Cofibrations.original) :
    UniformFillers (over := matchingMap (nameArrow arity cell old over small chosen name base value reads).display)
      Cofibrations.original :=
  (matching_chart arity cell old over small chosen name base value reads).symm ▸
    namedUniform over small (rawMatch arity cell old over base value) uniform

theorem nameArrow_marked (marked : P.Marked base)
    (uniform : UniformFillers (over := rawMatch arity cell old over base value) Cofibrations.original) :
    Marked (attachment arity cell) (nameArrow arity cell old over small chosen name base value reads) :=
  ⟨marked, ⟨nameArrow_uniform arity cell old over small chosen name base value reads uniform⟩⟩

end Shape

section Native

open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusWedge (readFunctor read)
open SignatureNativeCheckedTorusShapeModels (forgetPrefix forget_reads geometricBoundary)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open SignatureNativeTorusHornPreservation (native_preserves_horns)
open SignatureNativeCheckedTorusRecordedArrows (PreservesHorns)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

private abbrev globularModels := category (attachment site.input Globular.{u})
private abbrev oldPrefix := forgetPrefix site host converts globularWedge

/-- Forgetting the larger named shape recovers a checked four-model
    with exactly the original displayed family. -/
theorem recovered_display (Y : (globularModels site).Obj) :
    display site host converts ((oldPrefix site host converts).obj Y) = Y.display :=
  congrArg (fun view => (view.obj Y).display) (forget_reads site host converts globularWedge)

private theorem displayed_map_heq {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}
    {applied : SignatureNativeSmallAttachmentModels.Attachment arity}
    {X Y X' Y' : Model applied} (source : X = X') (target : Y = Y') {first : Arrow X Y} {next : Arrow X' Y'}
    (same : HEq first next) : HEq first.display next.display := by
  cases source
  cases target
  exact heq_of_eq (congrArg Arrow.display (eq_of_heq same))

private theorem map_heq {C D : SortCategory} {F G : Functor C D} (same : F = G)
    {X Y : C.Obj} (f : C.Hom X Y) : HEq (F.map f) (G.map f) := by
  cases same
  rfl

variable {Y Z : (globularModels site).Obj} (f : Arrow Y Z)

abbrev checkedArrow := (oldPrefix site host converts).map (a := Y) (b := Z) f

/-- The actual four-model arrow retains the entire original geometric
    family arrow, with only its displayed endpoints relabelled. -/
theorem recovered_family :
    HEq (familyArrow site host converts (checkedArrow site host converts f)) f.display :=
  let same := forget_reads site host converts globularWedge
  displayed_map_heq (congrArg (fun view => view.obj Y) same) (congrArg (fun view => view.obj Z) same)
    (map_heq same f)

private theorem preserves_heq {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}
    {X Y X' Y' : SignatureNativePrefixUniverseModels.Model arity}
    {first : SignatureNativePrefixUniverseModels.Arrow X Y} {next : SignatureNativePrefixUniverseModels.Arrow X' Y'}
    (source : X = X') (target : Y = Y') (whole : HEq first next)
    (preserves : next.value.Preserves X'.family.kan Y'.family.kan) :
    first.value.Preserves X.family.kan Y.family.kan := by
  cases source
  cases target
  cases eq_of_heq whole
  exact preserves

/-- Exact chosen Kan preservation survives recovery of the native
    four-model arrow on the same displayed map. -/
theorem preserves_kan (preserves : f.display.value.Preserves Y.family.kan Z.family.kan) :
    (familyArrow site host converts (checkedArrow site host converts f)).value.Preserves
      (display site host converts ((oldPrefix site host converts).obj Y)).family.kan
      (display site host converts ((oldPrefix site host converts).obj Z)).family.kan :=
  preserves_heq (recovered_display site host converts Y) (recovered_display site host converts Z)
    (recovered_family site host converts f) preserves

/-- A geometric leg preserving the chosen display operations preserves
    both checker-selected horns on its actual recovered native prefix. -/
abbrev preserves_horns (preserves : f.display.value.Preserves Y.family.kan Z.family.kan) :=
  native_preserves_horns site host converts (checkedArrow site host converts f)
    (preserves_kan site host converts f preserves)

end Native
end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusShapeKanBridge
