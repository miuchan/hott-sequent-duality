import CubicalSignatureNativeSupportedCodeJResolution
import CubicalSignatureNativePrefixExternalBindings
import CubicalSignatureKaposiKovacsDisplayedLocalCodes
import CubicalSignatureNativePrefixExternalPiMatching

namespace NatCubical.Glue.Sections.SignatureNativeSupportedExternalMotive

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExternalBindings (bind externalProjection oldInput newParameter lexicalChart lexicalChart_old lexicalChart_external)
open SignatureNativePrefixShapePullbacks (compatibility_pullback)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixExternalEndpointArguments (Frame)
open SignatureNativePrefixExternalEndpointArguments.Native (lower readOpened)
open SignatureNativePrefixExternalPiMotions.Native (Compact piMotions)
open SignatureNativePrefixExternalPiMatching (supportWith)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureKaposiKovacsDisplayedExternal (arguments smallProduct)
open SmallDisplayedProducts (fibrant)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeSupportedBasedCodeMotive (Site)
open SignatureNativeSupportedCodeJResolution (Body)

universe u

noncomputable section
set_option maxHeartbeats 1000000

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P scope)
  (domain : Fibrant.{u+1,u} scope.base)

/-- The external opening is the native pullback at its actual parameter.
Its matching follows from the supported caller and the two fixed shapes. -/
def opened : Site P (scope.underExternal domain) where
  input := bind site.parameter domain
  supported a b fib := compatibility_pullback (P.pullback a b fib).1.cone site.parameter (externalProjection domain)
    (site.supported a b fib) (P.generated_supported (.fixed domain.family.total) a b fib)
    (P.generated_supported (.fixed scope.base) a b fib)
  parameter := newParameter site.parameter domain
  chart X := lexicalChart scope domain (site.parameter.map X) (site.chart X) (site.over X)
  over X := lexicalChart_external scope domain (site.parameter.map X) (site.chart X) (site.over X)

abbrev prior := oldInput site.parameter domain

theorem chart_old (X : P.models.Obj) :
    ((opened site domain).chart X).thenMap (domain.reindex scope.parameters).family.projection =
      ((prior site domain).map X).thenMap (site.chart X) :=
  lexicalChart_old scope domain (site.parameter.map X) (site.chart X) (site.over X)

variable {host : Host.{u}} {slot : Nat} (body : Body host site (.variable slot))

private abbrev shifted := (ScopeWeakening.external scope domain).variable_code body.checked

/-- The original local retains its address under the external binder.
Both its interpretation and matching are pulled back along the same
strict projection as its actual lexical weakening. -/
def retain : Body host (opened site domain) (.variable slot) where
  code := Classical.choose (shifted site domain body)
  checked := (Classical.choose_spec (shifted site domain body)).1
  endpoint := reindex body.endpoint (prior site domain)
  motion := reindexMotions body.endpoint (prior site domain) body.motion
  matching := reindexSupport (prior site domain) body.endpoint (opened site domain).supported site.supported body.matching
  names X := (classify_reindex _ _).trans ((congrArg ((prior site domain).map X).thenMap (body.names X)).trans
    ((congrArg (fun map => map.thenMap body.code.name) (chart_old site domain X).symm).trans
      (congrArg ((opened site domain).chart X).thenMap (Classical.choose_spec (shifted site domain body)).2.symm)))

abbrev Slots (host : Host.{u}) (site : Site P scope) := (slot : Nat) → Option (Body host site (.variable slot))

def openSlots (slots : Slots host site) : Slots host (opened site domain) :=
  fun address => (slots address).map (retain site domain)

theorem openSlots_replays (slots : Slots host site) {found : Body host site (.variable slot)}
    (lookup : slots slot = some found) : openSlots site domain slots slot = some (retain site domain found) := by
  rw [openSlots, lookup, Option.map_some]

section Product

abbrev frame : Frame P.paths scope := ⟨site.input, site.parameter⟩

private theorem arguments_exact (X : P.models.Obj) :
    arguments scope domain (site.chart X) = (lower (frame site) domain).family X :=
  (domain.reindex_compose scope.parameters (site.chart X)).trans (congrArg domain.reindex (site.over X))

private theorem cast_parameter {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) {d : Nat}
    (point : G.family.total.At d) : ((readSame same).apply point).1 = point.1 := by
  cases same
  rfl

private theorem cast_payload {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) {d : Nat}
    (point : G.family.total.At d) : HEq ((readSame same).apply point).2 point.2 := by
  cases same
  rfl

private theorem lexical_reads (X : P.models.Obj) :
    (readOpened (frame site) domain X).thenMap ((opened site domain).chart X) =
      (readSame (arguments_exact site domain X)).thenMap (SignatureKaposiKovacsDisplayedExternal.retain scope domain (site.chart X)).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let before := (readSame (arguments_exact site domain X)).apply point
  let actual := (readOpened (frame site) domain X).apply point
  let lexical := ((opened site domain).chart X).apply actual
  let retained := (SignatureKaposiKovacsDisplayedExternal.retain scope domain (site.chart X)).value.apply before
  let slot := (domain.family.reindexFamilyMap (site.parameter.map X)).value
  apply (domain.family.reindexLift scope.parameters).ext
  · exact (congrArg (fun map => map.apply actual) (chart_old site domain X)).trans
      (congrArg (site.chart X).apply (cast_parameter (arguments_exact site domain X) point)).symm
  · have observed : (scope.underExternal domain).parameters.apply lexical = slot.apply point :=
      congrArg (fun map => map.apply actual) ((opened site domain).over X)
    have matchingBase : scope.parameters.apply ((site.chart X).apply before.1) = (site.parameter.map X).apply point.1 :=
      (congrArg (fun map => map.apply before.1) (site.over X)).trans
        (congrArg (site.parameter.map X).apply (cast_parameter (arguments_exact site domain X) point))
    have aligned : (scope.underExternal domain).parameters.apply retained = slot.apply point :=
      Sigma.ext matchingBase (cast_payload (arguments_exact site domain X) point)
    exact observed.trans aligned.symm

private theorem alignProduct {T : Context.{u}} {F G : Fibrant.{u+1,u} T}
    (oldBody : Fibrant.{u+1,u} F.family.total) (newBody : Fibrant.{u+1,u} G.family.total)
    (same : F = G) (aligned : oldBody.reindex (readSame same) = newBody) :
    fibrant F oldBody = fibrant G newBody := by
  cases same
  have comparison := oldBody.reindex_identity.symm.trans aligned
  cases comparison
  rfl

variable {source : RawTerm} (inner : Body host (opened site domain) source)

private abbrev lexicalProduct := smallProduct (scope := scope) (domain := domain) inner.code

private theorem product_family (X : P.models.Obj) :
    (Compact (frame site) domain inner.endpoint).family X =
      Russell.decodeFibrant ((site.chart X).thenMap (lexicalProduct site domain inner).form.name) := by
  let code := lexicalProduct site domain inner
  let atSite := site.chart X
  let lowerFamily := code.domain.reindex atSite
  let sourceBody := code.codomain.reindex (SignatureKaposiKovacsDisplayedExternal.retain scope domain atSite).value
  let actualBody := (inner.endpoint.family X).reindex (readOpened (frame site) domain X)
  let same : lowerFamily = (lower (frame site) domain).family X := arguments_exact site domain X
  have innerFamily : Russell.decodeFibrant (((opened site domain).chart X).thenMap inner.code.name) = inner.endpoint.family X :=
    (congrArg Russell.decodeFibrant (inner.names X).symm).trans (Russell.decodeFibrant_classify _)
  have reads : sourceBody.reindex (readSame same) = actualBody :=
    (code.codomain.reindex_compose (SignatureKaposiKovacsDisplayedExternal.retain scope domain atSite).value (readSame same)).trans
      ((congrArg code.codomain.reindex (lexical_reads site domain X).symm).trans
        ((code.codomain.reindex_compose ((opened site domain).chart X) (readOpened (frame site) domain X)).symm.trans
          (congrArg (fun family => family.reindex (readOpened (frame site) domain X))
            ((Russell.decodeFibrant_reindex inner.code.name ((opened site domain).chart X)).trans innerFamily))))
  exact (alignProduct sourceBody actualBody same reads).symm.trans
    ((StrictSmallProductKan.reindex_fibrant atSite code.domain code.codomain).symm.trans
      ((congrArg (fun family => family.reindex atSite) code.form_decodes.symm).trans
        (Russell.decodeFibrant_reindex code.form.name atSite)))

variable {token : Nat} (selected : host.external.type scope.base token = some domain)

include selected in
private theorem product_checked : RawTerm.code host scope (.infinitaryProduct token source) = some (lexicalProduct site domain inner).form := by
  have written := (RawTerm.infinitary_product_iff host scope token source _).mpr
    ⟨domain, selected, inner.code, inner.checked, rfl⟩
  change ((RawTerm.elaborate host scope (.infinitaryProduct token source)).bind Host.asCode) = _
  rw [written]
  rfl

/-- The product interprets the original checked body over its supported
external opening, retaining the compact Π family, motion, and matching. -/
def externalProduct : Body host site (.infinitaryProduct token source) where
  code := (lexicalProduct site domain inner).form
  checked := product_checked site domain inner selected
  endpoint := Compact (frame site) domain inner.endpoint
  motion := piMotions (frame site) domain inner.endpoint inner.motion
  names X := (congrArg Fibrant.classify (product_family site domain inner X)).trans (Russell.classify_decodeFibrant _)
  matching := supportWith P ⟨frame site, site.supported⟩ domain inner.endpoint inner.matching

end Product

variable {site}

/-- Every nested external product opens the actual native arity before
reading its body. Variables use the reached supported code table. -/
def read : {scope : Scope.{u}} → {site : Site P scope} → Slots host site → (source : RawTerm) → Option (Body host site source)
  | _, _, slots, .variable address => slots address
  | current, site, slots, .infinitaryProduct token body =>
    (host.external.type current.base token).attach.bind fun domain =>
      (read (openSlots site domain.val slots) body).map (fun inner => externalProduct site domain.val inner domain.property)
  | _, _, _, _ => none
termination_by structural _ _ _ source => source

theorem read_product_replays (slots : Slots host site) {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {body : RawTerm}
    (selected : host.external.type scope.base token = some domain) {inner : Body host (opened site domain) body}
    (accepted : read (openSlots site domain slots) body = some inner) :
    read slots (.infinitaryProduct token body) = some (externalProduct site domain inner selected) := by
  rw [read, Option.attach_eq_some _ ⟨domain, selected⟩, Option.bind_some, accepted, Option.map_some]

end
end NatCubical.Glue.Sections.SignatureNativeSupportedExternalMotive

namespace NatCubical.Glue.Sections.SignatureNativeSupportedCodeJResolution.Body

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeSupportedBasedCodeMotive (Site)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P scope}

abbrev externalProduct {token : Nat} {domain : Fibrant.{u+1,u} scope.base}
    (selected : host.external.type scope.base token = some domain)
    {source : RawTerm} (inner : Body host (SignatureNativeSupportedExternalMotive.opened site domain) source) :
    Body host site (.infinitaryProduct token source) :=
  SignatureNativeSupportedExternalMotive.externalProduct site domain inner selected

end

end NatCubical.Glue.Sections.SignatureNativeSupportedCodeJResolution.Body
