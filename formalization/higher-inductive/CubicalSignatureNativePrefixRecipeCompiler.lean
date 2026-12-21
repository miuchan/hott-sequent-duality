import CubicalSignatureNativePrefixSourceIdentity
import CubicalSignatureNativeCompiledTelescope

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecipeCompiler

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint binder binder_checks sourceType)
open SignatureNativePrefixExpressions (Morphism indices totals)
open SignatureNativePrefixRuleCompilation (arity guardShape)
open SignatureNativeGuardedCellFilling (inclusion)
open SignatureNativeCompiledTelescope (Prefix Declaration)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}}

/-- A checked binder spine can be lowered when each read positive domain
    and the decoded result are realized by a native fibre on the same chart. -/
inductive Layout (P : Prefix B) (host : Host.{u}) :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    Recipe host scope written formed → Site P.paths scope → Type (u+2) where
  | decoded {scope : Scope.{u}} {written code} (read : RawTerm.code host scope written = some code)
      (site : Site P.paths scope) (result : Morphism site.input (indices P.paths))
      (agrees : ∀ X, (site.chart X).thenMap code.name =
        (result.map X).thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X))) :
      Layout P host (.decoded read) site
  | positive {scope : Scope.{u}} {written body code codomain}
      (read : RawTerm.code host scope written = some code)
      (tail : Recipe host (scope.decoded code) body codomain)
      (site : Site P.paths scope) (index : Morphism site.input (indices P.paths))
      (agrees : ∀ X, (site.chart X).thenMap code.name =
        (index.map X).thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X))) :
      Layout P host tail (site.positiveBinder code index agrees) →
      Layout P host (.positive read tail) site
  | external {scope : Scope.{u}} {token body domain codomain}
      (read : host.external.type scope.base token = some domain)
      (tail : Recipe host (scope.underExternal domain) body codomain) (site : Site P.paths scope) :
      Layout P host tail (site.externalBinder domain) →
      Layout P host (.external read tail) site

  | relativeIdentity {scope : Scope.{u}} {written first last : RawTerm} {site : Site P.paths scope}
      (code : CodeRead host site written) (a : Endpoint code first) (b : Endpoint code last)
      {body codomain} (tail : Recipe host (scope.decoded (sourceType code a b)) body codomain) :
      Layout P host tail (binder code a b) →
      Layout P host (.positive (binder_checks code a b) tail) site

structure Result (P : Prefix B) where
  scope : Scope.{u}
  site : Site P.paths scope
  code : Term scope.total russellUniverse.{u}
  index : Morphism site.input (indices P.paths)
  agrees : ∀ X, (site.chart X).thenMap code.name =
    (index.map X).thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X))

/-- Recursion runs on the checked binding tree and changes the actual
    lexical scope and generated arity together. -/
def lower : ∀ {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} {site : Site P.paths scope}, Layout P host recipe site → Result P
  | _, _, _, _, _, .decoded (code := code) _ site result agrees => ⟨_, site, code, result, agrees⟩
  | _, _, _, _, _, .positive _ _ _ _ _ child => lower child
  | _, _, _, _, _, .external _ _ _ child => lower child
  | _, _, _, _, _, .relativeIdentity _ _ _ _ child => lower child

variable {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}

structure Compiled (host : Host.{u}) (scope : Scope.{u}) (written : RawType) (formed : TypeForm scope.total) (P : Prefix B) where
  source : RawType.elaborate host scope written = some formed
  result : Result P

def compile (recipe : Recipe host scope written formed) {site : Site P.paths scope}
    (layout : Layout P host recipe site) : Compiled host scope written formed P :=
  ⟨recipe.source_replay, lower layout⟩

namespace Result

variable (field : Result P)

/-- The emitted arity and index have already been compiled from the binder
    tree. A typed boundary at a declared face makes this a guarded declaration. -/
def declaration (face : CofibrantParameterFace Cofibrations.original field.scope.base)
    (boundary : Morphism (guardShape field.site.input field.site.parameter face) (totals P.paths))
    (over : ∀ X, (boundary.map X).thenMap (P.carrier.obj X).projection.value =
      (inclusion ((arity field.site.input field.site.parameter face).face X)).thenMap (field.index.map X)) :
    Declaration P :=
  ⟨field.site.input, field.site.generated, field.scope.base, field.site.parameter, face, field.index, boundary, over⟩

private def emptyFace (K : Context.{u}) : CofibrantParameterFace Cofibrations.original K where
  extent {d} _ := Extent.empty d
  pull _ sub := Extent.ext_holds fun next =>
    ⟨fun active => (Extent.empty_elim (sub := sub.thenDo next) active).elim, fun active => (Extent.empty_elim active).elim⟩
  allows {d} _ := Extent.empty_allowed d
  test _ _ := isFalse Extent.empty_elim

private abbrev noGuard := guardShape field.site.input field.site.parameter (emptyFace field.scope.base)

private theorem empty_read {X : P.models.Obj} {d : Nat} (v : (field.noGuard.space X).At d) : False :=
  Extent.empty_elim v.property

/-- A point constructor with no written boundary needs only its decoded
    result and the actual compiled argument telescope. -/
def point : Declaration P :=
  field.declaration (emptyFace field.scope.base) {
    map _ := ⟨fun q => (field.empty_read q).elim, fun q _ => (field.empty_read q).elim⟩
    natural _ := Map.equal_of_apply_eq fun q => (field.empty_read q).elim
    preserves _ := Map.equal_of_apply_eq fun q => (field.empty_read q).elim
  } (fun _ => Map.equal_of_apply_eq fun q => (field.empty_read q).elim)

end Result

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecipeCompiler
