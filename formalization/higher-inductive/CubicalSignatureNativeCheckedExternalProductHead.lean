import CubicalSignatureNativeCheckedMixedTelescope
import CubicalSignatureNativePrefixExternalProductShapes

namespace NatCubical.Glue.Sections.SignatureNativeCheckedExternalProductHead

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm RawSignature checkSignature)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativeCheckedMixedTelescope (Checked)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration next weakenSite freshValue)
open SignatureNativePrefixGuardedEndpoints (constructor_over weakenMap)
open SignatureNativePrefixDecodedMemberSites (lexicalDisplay)
open SignatureNativePrefixProductBinderSections (bindExternal external_checked checked_head)
open SignatureNativePrefixExternalProductShapes (opened product abstractProduct abstractProduct_base abstractProduct_beta)
open SignatureNativePrefixExpressions (Morphism)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {scope : Scope.{u}} {host : Host.{u}}
  (site : Site old.paths scope) (domain : Fibrant.{u+1,u} scope.base)
  {source : RawTerm}
  {code : Meaning host (site.externalBinder domain) source} {motion : Motions code.endpoint}
  {boundary : Boundary code motion} (chosen : Declaration code motion boundary)

abbrev earlier := weakenSite chosen site

abbrev bodyType := TypeForm.decoded code.code

abbrev formation := TypeForm.externalProduct (domain.reindex scope.parameters) (bodyType site domain (code := code))

abbrev finish := scope.bind (formation site domain (code := code))

private abbrev q := domain.family.projection

private abbrev selectedProjection := weakenMap boundary.rule chosen.naming (projection code.endpoint motion)

/-- The opened-body field of the extended model is the exact selected
    constructor, before any abstraction of external arguments. -/
def selectedBody (X : (next chosen).models.Obj) :
    Graph (bodyType site domain (code := code)) (((earlier site domain chosen).externalBinder domain).chart X) where
  value := X.value.thenMap (lexicalDisplay code X.old).value
  over := Map.equal_of_apply_eq fun point =>
    ((lexicalDisplay code X.old).over (X.value.apply point)).trans
      (congrArg ((site.externalBinder domain).chart X.old).apply (congrArg (fun map => map.apply point) X.over))

/-- The installed model's real guarded body curries into the fresh
    lexical slot of the original external-product declaration. -/
def bind : Site (next chosen).paths (finish site domain (code := code)) :=
  bindExternal (earlier site domain chosen) domain (bodyType site domain (code := code)) (selectedBody site domain chosen)

/-- The actual chosen body is a strict section over the opened caller. -/
theorem sectionAt :
    (freshValue chosen).thenMap (selectedProjection site domain chosen) =
      Morphism.id (opened (q domain) (earlier site domain chosen).parameter) :=
  constructor_over boundary.rule chosen.naming

/-- The selected external table is natural for arbitrary strict arrows
    of the new prefix and preserves the complete chosen mapping path. -/
def strictProduct :
    Morphism (earlier site domain chosen).input (product (q domain) (earlier site domain chosen).parameter (selectedProjection site domain chosen)) :=
  abstractProduct (q domain) (earlier site domain chosen).parameter (selectedProjection site domain chosen) (freshValue chosen)
    (sectionAt site domain chosen)

theorem strictProduct_base :
    (strictProduct site domain chosen).thenMap
      (SignatureNativePrefixExternalProductShapes.productBase (q domain) (earlier site domain chosen).parameter (selectedProjection site domain chosen)) =
      Morphism.id (earlier site domain chosen).input :=
  abstractProduct_base (q domain) (earlier site domain chosen).parameter (selectedProjection site domain chosen)
    (freshValue chosen) (sectionAt site domain chosen)

/-- Every generalized entry of the selected table is literally the
    installed guarded value at the same opened point and external slot. -/
theorem strictProduct_reads (X : (next chosen).models.Obj) {d e : Nat}
    (point : ((earlier site domain chosen).input.space X).At d)
    (sub : CubeSub d e) (slot : domain.family.total.At e)
    (fits : domain.family.projection.apply slot =
      scope.base.restrict (((earlier site domain chosen).parameter.map X).apply point) sub) :
    (((strictProduct site domain chosen).map X).apply point).val.2.2.apply sub slot fits =
      X.value.apply ⟨(((earlier site domain chosen).input.space X).restrict point sub, slot),
        fits.trans (((earlier site domain chosen).parameter.map X).natural point sub)⟩ :=
  rfl

/-- One actual layer adjoins the body at every opened argument. It is
    interpreted as one external-product source declaration. -/
def modelHead : Telescope old (next chosen) :=
  .endpointGuard boundary.rule chosen.naming chosen.fibres (old.generated_supported (site.externalBinder domain).generated)
    chosen.support (.endAt _)

theorem modelHead_length : (modelHead site domain chosen).length = 1 := rfl

theorem formation_checked {token : Nat} (lookup : host.external.type scope.base token = some domain) :
    RawType.Derives host scope (.externalProduct token (.decode source)) (formation site domain (code := code)) :=
  external_checked domain (bodyType site domain (code := code)) lookup (.decode code.checked)

section Tail

variable {token : Nat} (lookup : host.external.type scope.base token = some domain)
  {terminal : Prefix B} {endScope : Scope.{u}} {destination : Site terminal.paths endScope}
  {rest : RawSignature}
  (tail : Checked host (bind site domain chosen) rest destination)

/-- The ordinary mixed telescope suffix starts at the literal product
    scope and over the actual accepted guarded model prefix. -/
def models : Telescope old terminal := (modelHead site domain chosen).append tail.models

theorem models_length : (models site domain chosen tail).length = (.externalProduct token (.decode source) :: rest).length := by
  change tail.models.length + 1 = rest.length + 1
  rw [tail.length]

include lookup tail in
theorem replay : checkSignature host scope (.externalProduct token (.decode source) :: rest) = some endScope :=
  (checked_head (formation_checked site domain (code := code) lookup) rest).trans tail.checks

end Tail
end
end NatCubical.Glue.Sections.SignatureNativeCheckedExternalProductHead
