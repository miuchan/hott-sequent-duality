import CubicalSignatureNativePrefixExternalBindings
import CubicalSignatureNativeDependentSortDisplays
import CubicalSignatureKaposiKovacsDisplayedProductRecursion
import CubicalSignatureKaposiKovacsDisplayedPathOverChange

namespace NatCubical.Glue.Sections.SignatureNativePrefixLexicalSites

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawType)
open SignatureSurface (Term)
open SignatureNativePrefixPaths (Paths Index Total)
open SignatureNativePrefixExpressions (Shape Morphism external indices totals projection)
open SignatureNativePrefixArityLimits (pullback left right square)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeDependentSortDisplays (fibrant classify decode_classify pack unpack
  pack_projection unpack_projection pack_unpack unpack_pack)
open SignatureNativePrefixExternalBindings (reindexIso reindexIso_old reindexIso_external lexicalChart
  lexicalChart_old lexicalChart_external)
open SignatureKaposiKovacsDisplayedPathOverChange (classify_relative ambient_universal)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

/-- A uniform arity, with a chart into the actual checked two-zone scope
    at each chosen model. Charts are required to retain the external profile. -/
structure Site (P : Paths carrier) (scope : Scope.{u}) where
  input : Shape P
  generated : Generated P input
  parameter : Morphism input (external P scope.base)
  chart : ∀ X, Map (input.space X) scope.total
  over : ∀ X, (chart X).thenMap scope.parameters = parameter.map X

namespace Site

variable {scope : Scope.{u}} (site : Site P scope)

def externalBinder (domain : Fibrant.{u+1,u} scope.base) : Site P (scope.underExternal domain) where
  input := SignatureNativePrefixExternalBindings.bind site.parameter domain
  generated := SignatureNativePrefixExternalBindings.generated site.parameter domain site.generated
  parameter := SignatureNativePrefixExternalBindings.newParameter site.parameter domain
  chart X := lexicalChart scope domain (site.parameter.map X) (site.chart X) (site.over X)
  over X := lexicalChart_external scope domain (site.parameter.map X) (site.chart X) (site.over X)

theorem external_chart_old (domain : Fibrant.{u+1,u} scope.base) (X : C.Obj) :
    ((site.externalBinder domain).chart X).thenMap (domain.reindex scope.parameters).family.projection =
      ((SignatureNativePrefixExternalBindings.oldInput site.parameter domain).map X).thenMap (site.chart X) :=
  lexicalChart_old scope domain (site.parameter.map X) (site.chart X) (site.over X)

section Positive

variable (index : Morphism site.input (indices P))

def selectedInput : Shape P := pullback index (projection P)

def selectedOld : Morphism (site.selectedInput index) site.input := left index (projection P)

def selectedMember : Morphism (site.selectedInput index) (totals P) := right index (projection P)

private abbrev relativeDisplay (X : C.Obj) := fibrant (carrier.obj X)

private abbrev literal (X : C.Obj) :=
  (relativeDisplay (carrier := carrier) X).family.projection.pullback (index.map X)

private def packInput (X : C.Obj) : Map ((site.selectedInput index).space X) (literal site index X) where
  apply point := ⟨(point.val.1, (pack (carrier.obj X)).apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) (pack_projection (carrier.obj X))).trans point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((pack (carrier.obj X)).natural point.val.2 sub))

private def unpackInput (X : C.Obj) : Map (literal site index X) ((site.selectedInput index).space X) where
  apply point := ⟨(point.val.1, (unpack (carrier.obj X)).apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) (unpack_projection (carrier.obj X))).trans point.property⟩
  natural _ _ := rfl

/-- Both the selected native member and its old argument are retained by the literal
    comparison with the actual reindexed small display. -/
def selectedIso (X : C.Obj) :
    Iso ((site.selectedInput index).space X) ((relativeDisplay (carrier := carrier) X).reindex (index.map X)).family.total where
  forward := (packInput site index X).thenMap (reindexIso (relativeDisplay X) (index.map X)).forward
  backward := (reindexIso (relativeDisplay X) (index.map X)).backward.thenMap (unpackInput site index X)
  backward_forward point := by
    change (unpackInput site index X).apply ((reindexIso (relativeDisplay X) (index.map X)).backward.apply
      ((reindexIso (relativeDisplay X) (index.map X)).forward.apply ((packInput site index X).apply point))) = point
    rw [(reindexIso (relativeDisplay X) (index.map X)).backward_forward]
    exact Subtype.ext (Prod.ext rfl (unpack_pack (carrier.obj X) point.val.2))
  forward_backward point := by
    let iso := reindexIso (relativeDisplay (carrier := carrier) X) (index.map X)
    have packBack : (packInput site index X).apply ((unpackInput site index X).apply (iso.backward.apply point)) =
        iso.backward.apply point :=
      Subtype.ext (Prod.ext rfl (pack_unpack (carrier.obj X) (iso.backward.apply point).val.2))
    exact (congrArg iso.forward.apply packBack).trans (iso.forward_backward point)

theorem selected_original (X : C.Obj) :
    (site.selectedIso index X).forward.thenMap ((relativeDisplay (carrier := carrier) X).reindex (index.map X)).family.projection =
      (site.selectedOld index).map X :=
  congrArg (packInput site index X).thenMap (reindexIso_old (relativeDisplay X) (index.map X))

theorem selected_payload (X : C.Obj) :
    ((site.selectedIso index X).forward.thenMap
      ((relativeDisplay (carrier := carrier) X).family.reindexFamilyMap (index.map X)).value).thenMap (unpack (carrier.obj X)) =
      (site.selectedMember index).map X := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (unpack (carrier.obj X)).apply
    (congrArg (fun map => map.apply ((packInput site index X).apply point))
      (reindexIso_external (relativeDisplay X) (index.map X)))).trans
    (unpack_pack (carrier.obj X) point.val.2)

end Positive

section CheckedPositive

variable (code : Term scope.total russellUniverse.{u}) (index : Morphism site.input (indices P))
  (forModel : ∀ X, (site.chart X).thenMap code.name = (index.map X).thenMap (classify (carrier.obj X)))

private abbrev sourceFamily := Russell.decodeFibrant code.name

include forModel in
private theorem fibreAgreement (X : C.Obj) :
    (relativeDisplay (carrier := carrier) X).reindex (index.map X) =
      (sourceFamily code).reindex (site.chart X) :=
  (congrArg (fun family => family.reindex (index.map X)) (decode_classify (carrier.obj X)).symm).trans
    ((Russell.decodeFibrant_reindex _ _).trans
      ((congrArg Russell.decodeFibrant (forModel X).symm).trans (Russell.decodeFibrant_reindex _ _).symm))

private def castDisplay {T : Presheaf.{u+1}} {F G : Fibrant.{u+1,u} T} (same : F = G) :
    Map F.family.total G.family.total := same ▸ Map.identityMap _

private theorem castDisplay_over {T : Presheaf.{u+1}} {F G : Fibrant.{u+1,u} T} (same : F = G) :
    (castDisplay same).thenMap G.family.projection = F.family.projection := by
  cases same
  rfl

private def positiveChart (X : C.Obj) : Map ((site.selectedInput index).space X) (scope.decoded code).total :=
  ((site.selectedIso index X).forward.thenMap (castDisplay (fibreAgreement site code index forModel X))).thenMap
    ((sourceFamily code).family.reindexFamilyMap (site.chart X)).value

theorem positive_chart_old (X : C.Obj) :
    (positiveChart site code index forModel X).thenMap (sourceFamily code).family.projection =
      ((site.selectedOld index).map X).thenMap (site.chart X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let native := (site.selectedIso index X).forward.apply point
  let typed := (castDisplay (fibreAgreement site code index forModel X)).apply native
  exact (((sourceFamily code).family.reindexFamilyMap (site.chart X)).over typed).trans
    (congrArg (site.chart X).apply
      ((congrArg (fun map => map.apply native) (castDisplay_over (fibreAgreement site code index forModel X))).trans
        (congrArg (fun map => map.apply point) (site.selected_original index X))))

/-- The independent checked code selects the native relative member through
    the common Russell chart. The earlier lexical argument is unchanged. -/
def positiveBinder : Site P (scope.decoded code) where
  input := site.selectedInput index
  generated := .compatible index (projection P) site.generated .total .index
  parameter := (site.selectedOld index).thenMap site.parameter
  chart := positiveChart site code index forModel
  over X := (congrArg (fun map => map.thenMap scope.parameters) (positive_chart_old site code index forModel X)).trans
    (congrArg ((site.selectedOld index).map X).thenMap (site.over X))

private theorem castDisplay_classify {T : Presheaf.{u+1}} {F G : Fibrant.{u+1,u} T} (same : F = G) :
    (castDisplay same).thenMap (Russell.classifyTotal G).value = (Russell.classifyTotal F).value := by
  cases same
  rfl

/-- Both presentations of the bound value read the same whole universal decoded member. -/
theorem positive_chart_payload (X : C.Obj) :
    ((site.positiveBinder code index forModel).chart X).thenMap (Russell.decoded.reindexFamilyMap code.name).value =
      (((site.selectedMember index).map X).thenMap (pack (carrier.obj X))).thenMap
        (Russell.classifyTotal (fibrant (carrier.obj X))).value := by
  let native := relativeDisplay (carrier := carrier) X
  let pull := native.reindex (index.map X)
  let selected := (site.selectedIso index X).forward
  let same := fibreAgreement site code index forModel X
  let includeNative := (native.family.reindexFamilyMap (index.map X)).value
  have selectedPacked : selected.thenMap includeNative =
      ((site.selectedMember index).map X).thenMap (pack (carrier.obj X)) :=
    congrArg (packInput site index X).thenMap (reindexIso_external native (index.map X))
  calc
    _ = (selected.thenMap (castDisplay same)).thenMap
        (Russell.classifyTotal ((sourceFamily code).reindex (site.chart X))).value :=
      congrArg (selected.thenMap (castDisplay same)).thenMap (classify_relative code.name (site.chart X)).symm
    _ = selected.thenMap (Russell.classifyTotal pull).value :=
      congrArg selected.thenMap (castDisplay_classify same)
    _ = (selected.thenMap includeNative).thenMap (Russell.classifyTotal native).value :=
      congrArg selected.thenMap (ambient_universal native pull (index.map X) rfl).symm
    _ = _ := congrArg (fun map => map.thenMap (Russell.classifyTotal native).value) selectedPacked

end CheckedPositive

end Site

end
end NatCubical.Glue.Sections.SignatureNativePrefixLexicalSites
