import CubicalSignatureNativeCheckedOpeningCartesian
import CubicalSignatureNativePrefixCompatibleUniformity
import CubicalSignatureNativeGuardedCoverInitiality

namespace NatCubical.Glue.Sections.SignatureNativeCheckedOpeningUniformity

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism projection)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Positive Opening)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativePrefixRelativeInputUniformity (matchingMap matchingTarget relativeIso request)
open SignatureNativeCheckedOpeningCartesian (Cartesian externalBinder)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPathFibration (relativeEndsMap)
open RoofLocalization (Functor)

universe u x y

noncomputable section

section Geometry

variable {B : Context.{u}} {C : SortCategory.{x,y}} {carrier : Functor C (SignatureNativeDependentSorts.category B)}
  {P : Paths carrier} {X Y : C.Obj} (f : C.Hom X Y) {F E D : Shape P}

abbrev Uniform (term : Morphism F D) := UniformFillers (over := matchingMap term f) Cofibrations.original

variable (term : Morphism F D)

private def swap {A B T : Context.{u}} (left : Map A T) (right : Map B T) :
    Map (right.pullback left) (left.pullback right) where
  apply point := ⟨(point.val.2, point.val.1), point.property.symm⟩
  natural _ _ := rfl

/-- A literal Cartesian square gives the relative uniform lift. -/
def ofCartesian (cart : Cartesian f term) : Uniform f term :=
  UniformFillers.retract (larger := Map.identityMap (matchingTarget term f))
    { intoDomain := matchingMap term f
      backDomain := (swap (term.map Y) (D.change f)).thenMap cart.unpack
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point := Subtype.ext (Prod.ext
        (congrArg (fun map => map.apply ((swap (term.map Y) (D.change f)).apply point)) cart.unpack_right)
        (congrArg (fun map => map.apply ((swap (term.map Y) (D.change f)).apply point)) cart.unpack_left))
      domainCancel point := cart.unpack_pair point
      baseCancel _ := rfl }
    (UniformFillers.identity _ Cofibrations.original)

section Composition

variable (inner : Morphism F E) (outer : Morphism E D)

private def compositeRequest : Map (matchingTarget (inner.thenMap outer) f) (matchingTarget outer f) where
  apply point := ⟨((inner.map Y).apply point.val.1, point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext ((inner.map Y).natural point.val.1 sub) rfl)

private abbrev staged := (matchingMap outer f).pullback (compositeRequest f inner outer)

private def pack : Map (matchingTarget inner f) (staged f inner outer) where
  apply point := ⟨(⟨(point.val.1, (outer.map X).apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) (outer.natural f)).trans
      (congrArg (outer.map Y).apply point.property)⟩, point.val.2),
      Subtype.ext (Prod.ext point.property rfl)⟩
  natural point sub := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ((outer.map X).natural point.val.2 sub))) rfl)

private def unpack : Map (staged f inner outer) (matchingTarget inner f) where
  apply point := ⟨(point.val.1.val.1, point.val.2), congrArg (fun value => value.val.1) point.property⟩
  natural _ _ := rfl

/-- Uniform matching lifts compose through the same original middle
    argument, without uniqueness of the lifts. -/
def thenMap (before : Uniform f inner) (later : Uniform f outer) :
    Uniform f (inner.thenMap outer) :=
  let projection := (matchingMap outer f).pullbackProjection (compositeRequest f inner outer)
  let larger := (matchingMap inner f).thenMap ((pack f inner outer).thenMap projection)
  have middle : UniformFillers (over := (pack f inner outer).thenMap projection) Cofibrations.original :=
    UniformFillers.retract (larger := projection) {
      intoDomain := pack f inner outer
      backDomain := unpack f inner outer
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point := Subtype.ext (Prod.ext rfl (congrArg (fun value => value.val.2) point.property))
      domainCancel _ := rfl
      baseCancel _ := rfl }
      (later.pullback (compositeRequest f inner outer))
  let whole : UniformFillers (over := larger) Cofibrations.original := before.compose middle
  have same : larger = matchingMap (inner.thenMap outer) f :=
    Map.equal_of_apply_eq fun _ => rfl
  show UniformFillers (over := matchingMap (inner.thenMap outer) f) Cofibrations.original from same ▸ whole

end Composition
end Geometry


section Checked

variable {B : Context.{u}} {P : Prefix B} {X Y : P.models.Obj} (f : P.models.Hom X Y)
  (marked : P.Marked f) {host : Host.{u}}

/-- Every checked positive binder admits original-face uniform matching
    lifts along a marked map. Both signed endpoints of a relative proof
    are prescribed, with the entire checked proof as the target. -/
def positive {scope : Scope.{u}} {site : Site P.paths scope}
    {written : SignatureKaposiKovacsSyntax.RawTerm}
    {code : SignatureSurface.Term scope.total russellUniverse.{u}} (checked : Positive host site written code) :
    Uniform f checked.prior := by
  let native : Uniform f (projection P.paths) := Classical.choice (P.coreMarked marked).2
  cases checked with
  | fibre read =>
    exact SignatureNativePrefixCompatibleUniformity.relativeUniform read.index (projection P.paths) f native
  | relative read first last =>
    let bound := projection P.paths
    let ends := SignatureNativePrefixSourceIdentity.ends read first last
    have typed : ∀ side, (ends side).thenMap bound = read.index :=
      fun side => Morphism.ext (funext fun model => SignatureNativePrefixSourceIdentity.typed read first last model side)
    let chart := relativeIso bound f read.index ends typed
    let relative := relativeEndsMap (matchingMap bound f)
    let ask := request bound f read.index ends typed
    exact UniformFillers.retract (larger := relative.pullbackProjection ask)
      { intoDomain := chart.forward
        backDomain := chart.backward
        intoBase := Map.identityMap _
        backBase := Map.identityMap _
        intoSquare _ := rfl
        backSquare point := congrArg (fun value => value.val.1) (chart.forward_backward point)
        domainCancel := chart.backward_forward
        baseCancel _ := rfl }
      ((SignatureNativePointedEndpointFilling.relativeEndsUniform (matchingMap bound f) native).pullback ask)

/-- The original marked carrier map supplies every checked relative
    opening test, including both positive binder forms and all external binds. -/
def opening :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {atLast : Site P.paths lastScope} →
    (steps : Opening host P recipe site last atLast) → Uniform f steps.arityProjection
  | _, _, _, _, _, _, _, _, _, _, .done _ site => ofCartesian f (Morphism.id site.input)
      (SignatureNativeCheckedOpeningCartesian.identity f site.input)
  | _, _, _, _, _, _, _, _, _, _, .positive _ _ checked tail =>
      thenMap f tail.arityProjection checked.prior (opening tail) (positive f marked checked)
  | _, _, _, _, _, _, _, _, _, _, .external (domain := domain) site _ _ tail =>
      thenMap f tail.arityProjection (oldInput site.parameter domain) (opening tail)
        (ofCartesian f (oldInput site.parameter domain) (externalBinder f site.parameter domain))

open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeGuardedMatchingContraction (relative)

def toCell {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
    (rule : Rule entry motion) (ready : Uniform f rule.result) :
    UniformFillers (over := (relative rule f).cell) Cofibrations.original :=
  UniformFillers.retract (larger := matchingMap rule.result f)
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := swap (D.change f) (rule.result.map Y)
      backBase := swap (rule.result.map Y) (D.change f)
      intoSquare _ := rfl
      backSquare _ := rfl
      domainCancel _ := rfl
      baseCancel _ := rfl } ready

end Checked
end
end NatCubical.Glue.Sections.SignatureNativeCheckedOpeningUniformity
