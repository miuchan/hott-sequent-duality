import CubicalSignatureNativePrefixExternalEndpointArguments
import CubicalSignatureNativePrefixComputedCodeIdentitySource
import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation

namespace NatCubical.Glue.Sections.SignatureNativePrefixInfinitaryCodeSemantics

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixComputedCodeIdentitySource (Action familyAt)
open SignatureNativePrefixExternalEndpointArguments
  (lower cartesian opened upper readOpened arguments_exact lexical_reads openedChart openedChart_lexical)
open SignatureNativePrefixPiEndpoints (pi)
open SignatureKaposiKovacsDisplayedExternal (retain smallProduct)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (compile)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedScopedEvaluation (Reader readCode readCode_infinitaryProduct_succ)
open SmallDisplayedProducts (fibrant)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} (host : Host.{u}) (site : Site P scope)

/-- A lexical term has an original checked code and a strict action on its
    actual decoded family at the evaluated arity. -/
structure Meaning (source : RawTerm) where
  code : Term scope.total russellUniverse.{u}
  checked : RawTerm.code host scope source = some code
  action : Action site code

namespace Meaning

variable {host site} {source : RawTerm} (meaning : Meaning host site source)

abbrev endpoint : Endpoint site.input := meaning.action.endpoint

theorem decodes (X : C.Obj) :
    meaning.endpoint.family X = Russell.decodeFibrant ((site.chart X).thenMap meaning.code.name) :=
  rfl

theorem selected_code {X : C.Obj} (selected : CheckedCode host (site.chart X) source) :
    selected.code = meaning.code :=
  Option.some.inj (selected.checked.symm.trans meaning.checked)

/-- Any successful actual code read decodes to this same chosen family. -/
theorem selected_family {X : C.Obj} (selected : CheckedCode host (site.chart X) source) :
    meaning.endpoint.family X = Russell.decodeFibrant ((site.chart X).thenMap selected.code.name) :=
  (meaning.decodes X).trans
    (congrArg (fun code : Term scope.total russellUniverse.{u} =>
      Russell.decodeFibrant ((site.chart X).thenMap code.name)) (meaning.selected_code selected).symm)

end Meaning

section Product

variable {host site} {domain : Fibrant.{u+1,u} scope.base} {token : Nat}
  (external : host.external.type scope.base token = some domain)
  {source : RawTerm} (body : Meaning host (opened site domain) source)

private abbrev native := smallProduct (domain := domain) body.code

include external in
private theorem product_checks :
    RawTerm.code host scope (.infinitaryProduct token source) = some (native body).form := by
  have raw := (RawTerm.infinitary_product_iff host scope token source _).mpr
    ⟨domain, external, body.code, body.checked, rfl⟩
  change ((RawTerm.elaborate host scope (.infinitaryProduct token source)).bind Host.asCode) = _
  rw [raw]
  rfl

abbrev productEndpoint : Endpoint site.input :=
  pi (lower site domain) (upper site domain body.endpoint) (cartesian site domain)

private theorem alignPi {T : Context.{u}} {F G : Fibrant.{u+1,u} T}
    (oldBody : Fibrant.{u+1,u} F.family.total) (newBody : Fibrant.{u+1,u} G.family.total)
    (same : F = G) (align : oldBody.reindex (readSame same) = newBody) :
    fibrant F oldBody = fibrant G newBody := by
  cases same
  have comparison := (oldBody.reindex_identity).symm.trans align
  cases comparison
  rfl

/-- The actual product of the interpreted body is exactly the decoder of
    the written product after the original lexical chart, with chosen Kan. -/
theorem product_family (X : C.Obj) :
    (productEndpoint body).family X = Russell.decodeFibrant ((site.chart X).thenMap (native body).form.name) := by
  let code := native body
  let atSite := site.chart X
  let first := code.domain.reindex atSite
  let oldBody := code.codomain.reindex (retain scope domain atSite).value
  let second := (body.endpoint.family X).reindex (readOpened site domain X)
  let same : first = (lower site domain).family X := arguments_exact site domain X
  have reads : oldBody.reindex (readSame same) = second := by
    exact (code.codomain.reindex_compose (retain scope domain atSite).value (readSame same)).trans
      ((congrArg code.codomain.reindex (lexical_reads site domain X).symm).trans
        ((code.codomain.reindex_compose ((opened site domain).chart X) (readOpened site domain X)).symm.trans
          (congrArg (fun fam => fam.reindex (readOpened site domain X))
            ((Russell.decodeFibrant_reindex body.code.name ((opened site domain).chart X)).trans (body.decodes X).symm))))
  exact (alignPi oldBody second same reads).symm.trans
    ((StrictSmallProductKan.reindex_fibrant atSite code.domain code.codomain).symm.trans
      ((congrArg (fun family => family.reindex atSite) code.form_decodes.symm).trans
        (Russell.decodeFibrant_reindex code.form.name atSite)))

private theorem product_names (X : C.Obj) :
    ((productEndpoint body).family X).classify = (site.chart X).thenMap (native body).form.name :=
  (congrArg Fibrant.classify (product_family body X)).trans (Russell.classify_decodeFibrant _)

/-- The product step requires the host lookup and the recursively
    interpreted opened body. Its semantic action is determined by the
    dependent product, with no local action supplied at this syntax node. -/
def product : Meaning host site (.infinitaryProduct token source) :=
  ⟨(native body).form, product_checks external body, Action.ofEndpoint site (productEndpoint body) (product_names body)⟩

theorem product_endpoint : (product external body).endpoint = productEndpoint body :=
  Action.ofEndpoint_exact site (productEndpoint body) (product_names body)

section Scoped

variable {X : C.Obj} (reader : Reader host (site.chart X)) (depth : Nat)
  {selected : CheckedCode host (scope := scope.underExternal domain) (retain scope domain (site.chart X)).value source}

/-- The ordinary scoped reader opens the same written body. Its actual
    result decodes to the chosen product endpoint, regardless of how the
    recursive displayed body witness was read. -/
theorem product_scoped (bodyRead : readCode depth (reader.openExternal domain) source = some selected) :
    readCode (depth+1) reader (.infinitaryProduct token source) = some (compile (site.chart X) external selected) ∧
      ((product external body).endpoint.family X) =
        Russell.decodeFibrant ((site.chart X).thenMap (compile (site.chart X) external selected).code.name) :=
  ⟨readCode_infinitaryProduct_succ reader depth external bodyRead,
    (product external body).selected_family (compile (site.chart X) external selected)⟩

end Scoped
end Product

/-- A finite nesting of actual written external small products can be
    interpreted recursively. Only a leaf needs a supplied interpretation. -/
inductive Recipe : ∀ {scope : Scope.{u}}, Site P scope → RawTerm → Type (max (u+2) x y) where
  | leaf {scope : Scope.{u}} {site : Site P scope} {source : RawTerm} :
      Meaning host site source → Recipe site source
  | product {scope : Scope.{u}} {site : Site P scope} {token : Nat}
      {domain : Fibrant.{u+1,u} scope.base} {source : RawTerm} :
      host.external.type scope.base token = some domain →
      Recipe (opened site domain) source → Recipe site (.infinitaryProduct token source)

section Ambient

variable {site} (X : C.Obj) {T : Context.{u}} (erase : Map T scope.total)

/-- A displayed reader may run over an ambient chart with more data
    than the currently interpreted arity. -/
structure Location where
  chart : Map T (site.input.space X)
  reads : chart.thenMap (site.chart X) = erase

namespace Location

variable {X erase} (loc : Location (site := site) X erase)

def enterExternal (domain : Fibrant.{u+1,u} scope.base) :
    Location (site := opened site domain) X (retain scope domain erase).value :=
  ⟨openedChart site domain loc.chart loc.reads, openedChart_lexical site domain loc.chart loc.reads⟩

end Location
end Ambient

namespace Recipe

variable {host}

def meaning : ∀ {scope : Scope.{u}} {site : Site P scope} {source : RawTerm},
    Recipe host site source → Meaning host site source
  | _, _, _, .leaf interpreted => interpreted
  | _, _, _, .product external body => SignatureNativePrefixInfinitaryCodeSemantics.product external (meaning body)

/-- Only the selected leaf readers are premises. Every product step uses
    the real external reading scope and computes the selected checked output. -/
inductive Reads : ∀ {scope : Scope.{u}} {site : Site P scope} {source : RawTerm},
    Recipe host site source → ∀ {X : C.Obj} {T : Context.{u}} {erase : Map T scope.total},
      Location (site := site) X erase → Reader host erase →
      Nat → CheckedCode host erase source → Prop where
  | leaf {scope : Scope.{u}} {site : Site P scope} {source : RawTerm} {data : Meaning host site source}
      {X : C.Obj} {T : Context.{u}} {erase : Map T scope.total} {loc : Location (site := site) X erase}
      {reader : Reader host erase} {depth : Nat} {selected : CheckedCode host erase source} :
      readCode depth reader source = some selected → Reads (.leaf data) loc reader depth selected
  | product {scope : Scope.{u}} {site : Site P scope} {token : Nat} {source : RawTerm}
      {domain : Fibrant.{u+1,u} scope.base} {lookup : host.external.type scope.base token = some domain}
      {body : Recipe host (opened site domain) source} {X : C.Obj} {T : Context.{u}} {erase : Map T scope.total}
      {loc : Location (site := site) X erase} {reader : Reader host erase} {depth : Nat}
      {selected : CheckedCode host (scope := scope.underExternal domain) (retain scope domain erase).value source} :
      Reads body (loc.enterExternal domain) (reader.openExternal domain) depth selected →
      Reads (.product lookup body) loc reader (depth+1) (compile erase lookup selected)

variable {site} {source : RawTerm} {recipe : Recipe host site source}
  {X : C.Obj} {T : Context.{u}} {erase : Map T scope.total} {loc : Location (site := site) X erase}
  {reader : Reader host erase} {depth : Nat} {selected : CheckedCode host erase source}

theorem Reads.replay (chosen : Reads recipe loc reader depth selected) :
    readCode depth reader source = some selected := by
  induction chosen with
  | leaf found => exact found
  | product found recursive => exact readCode_infinitaryProduct_succ _ _ _ recursive

/-- Structural success returns the interpreted chosen family also in the
    actual ambient chart, with no requirement to compare displayed witnesses. -/
theorem Reads.semantic (chosen : Reads recipe loc reader depth selected) :
    readCode depth reader source = some selected ∧
      (recipe.meaning.endpoint.family X).reindex loc.chart = Russell.decodeFibrant (erase.thenMap selected.code.name) := by
  refine ⟨chosen.replay, ?_⟩
  have code := Option.some.inj (recipe.meaning.checked.symm.trans selected.checked)
  exact ((Russell.decodeFibrant_reindex _ _)).trans
    ((congrArg Russell.decodeFibrant (congrArg (fun chart => chart.thenMap recipe.meaning.code.name) loc.reads)).trans
      (congrArg (fun term : Term scope.total russellUniverse.{u} => Russell.decodeFibrant (erase.thenMap term.name)) code))

end Recipe

end
end NatCubical.Glue.Sections.SignatureNativePrefixInfinitaryCodeSemantics
