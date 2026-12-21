import CubicalSignatureNativePrefixExactExpressions
import CubicalSignatureKaposiKovacsDeclarativeTelescope
import CubicalSignatureKaposiKovacsDisplayedUniverse

namespace NatCubical.Glue.Sections.SignatureNativePrefixExternalBindings

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureKaposiKovacsDeclarativeTelescope (TypeDerives)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixArityLimits (pullback left right square)
open SignatureNativePrefixExactExpressions (Generated)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (applyPaths constant)

universe u v x y

noncomputable section

section DisplayedPullback

variable {K : Context.{u}} {S : Presheaf.{v}}
  (domain : Fibrant.{u+1,u} K) (parameter : Map S K)

private abbrev original := domain.family.projection
private abbrev literal := (original domain).pullback parameter
private abbrev leftValue := (original domain).pullbackProjection parameter
private abbrev rightValue := (original domain).pullbackForget parameter
private abbrev displayed := (domain.reindex parameter).family
private abbrev displayInclude := (domain.family.reindexFamilyMap parameter).value
private abbrev displayLift := domain.family.reindexLift parameter

private def toDisplayed : Map (literal domain parameter) (displayed domain parameter).total :=
  liftMap (displayLift domain parameter) (leftValue domain parameter) (rightValue domain parameter) (fun point => point.property)

private theorem toDisplayed_left {d : Nat} (point : (literal domain parameter).At d) :
    (displayed domain parameter).projection.apply ((toDisplayed domain parameter).apply point) = point.val.1 :=
  (displayLift domain parameter).lift_parameter point.val.1 point.val.2 point.property

private theorem toDisplayed_right {d : Nat} (point : (literal domain parameter).At d) :
    (displayInclude domain parameter).apply ((toDisplayed domain parameter).apply point) = point.val.2 :=
  (displayLift domain parameter).lift_value point.val.1 point.val.2 point.property

private def toLiteral : Map (displayed domain parameter).total (literal domain parameter) where
  apply point := ⟨(point.1, (displayInclude domain parameter).apply point), rfl⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((displayInclude domain parameter).natural point sub))

/-- The literal pullback and the original reindexed display have the same
    old argument, external slot and cubical restrictions. -/
def reindexIso : Iso (literal domain parameter) (displayed domain parameter).total where
  forward := toDisplayed domain parameter
  backward := toLiteral domain parameter
  backward_forward point := Subtype.ext (Prod.ext
    (toDisplayed_left domain parameter point) (toDisplayed_right domain parameter point))
  forward_backward point := (displayLift domain parameter).ext
    (toDisplayed_left domain parameter ((toLiteral domain parameter).apply point))
    (toDisplayed_right domain parameter ((toLiteral domain parameter).apply point))

theorem reindexIso_old :
    (reindexIso domain parameter).forward.thenMap (displayed domain parameter).projection = leftValue domain parameter :=
  Map.equal_of_apply_eq fun point => toDisplayed_left domain parameter point

theorem reindexIso_external :
    (reindexIso domain parameter).forward.thenMap (displayInclude domain parameter) = rightValue domain parameter :=
  Map.equal_of_apply_eq fun point => toDisplayed_right domain parameter point

theorem reindexIso_read_old :
    (reindexIso domain parameter).backward.thenMap (leftValue domain parameter) = (displayed domain parameter).projection :=
  rfl

theorem reindexIso_read_external :
    (reindexIso domain parameter).backward.thenMap (rightValue domain parameter) = displayInclude domain parameter :=
  rfl

end DisplayedPullback

section Prefix

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {K Q : Context.{u}}

/-- A map between fixed external contexts leaves both clock and
    model coordinates in their original positions. -/
def externalMap (q : Map Q K) : Morphism (external P Q) (external P K) where
  map _ := q
  natural _ := rfl
  preserves _ := Map.equal_of_apply_eq fun point => q.natural point CubeSub.weaken

variable {S : Shape P} (parameter : Morphism S (external P K)) (domain : Fibrant.{u+1,u} K)

abbrev externalProjection : Morphism (external P domain.family.total) (external P K) :=
  externalMap domain.family.projection

/-- A large external binder adds a single actual external slot at its
    fixed profile, over each earlier input. -/
def bind : Shape P := pullback parameter (externalProjection domain)

def oldInput : Morphism (bind parameter domain) S := left parameter (externalProjection domain)

def newParameter : Morphism (bind parameter domain) (external P domain.family.total) :=
  right parameter (externalProjection domain)

theorem binding_square (X : C.Obj) :
    ((oldInput parameter domain).map X).thenMap (parameter.map X) =
      ((newParameter parameter domain).map X).thenMap domain.family.projection :=
  square parameter (externalProjection domain) X

def generated (body : Generated P S) : Generated P (bind parameter domain) :=
  .compatible parameter (externalProjection domain) body (.fixed domain.family.total) (.fixed K)

/-- At every prefix model, read the very display used by the original
    external type reindexing, with both projections retained. -/
def atModel (X : C.Obj) :
    Iso ((bind parameter domain).space X) (domain.reindex (parameter.map X)).family.total :=
  reindexIso domain (parameter.map X)

theorem atModel_old (X : C.Obj) :
    (atModel parameter domain X).forward.thenMap (domain.reindex (parameter.map X)).family.projection =
      (oldInput parameter domain).map X :=
  reindexIso_old domain (parameter.map X)

theorem atModel_external (X : C.Obj) :
    (atModel parameter domain X).forward.thenMap (domain.family.reindexFamilyMap (parameter.map X)).value =
      (newParameter parameter domain).map X :=
  reindexIso_external domain (parameter.map X)

/-- The newly bound external slot is held fixed along every whole motion. -/
theorem newParameter_motion {X Y : C.Obj} (f : C.Hom X Y) :
    ((bind parameter domain).motion f).thenMap (applyPaths ((newParameter parameter domain).map Y)) =
      ((newParameter parameter domain).map (P f).apex).thenMap (constant domain.family.total) :=
  ((newParameter parameter domain).preserves f).symm

end Prefix

section NativeClause

variable (scope : Scope.{u}) (domain : Fibrant.{u+1,u} scope.base)

/-- The generic external binding of the two-zone source uses this same
    presheaf pullback presentation. -/
def underExternalIso :
    Iso (domain.family.projection.pullback scope.parameters) (scope.underExternal domain).total :=
  reindexIso domain scope.parameters

theorem underExternalIso_external :
    (underExternalIso scope domain).forward.thenMap (scope.underExternal domain).parameters =
      domain.family.projection.pullbackForget scope.parameters :=
  reindexIso_external domain scope.parameters

section Chart

variable {T : Presheaf.{v}} (parameter : Map T scope.base) (oldChart : Map T scope.total)
  (agrees : oldChart.thenMap scope.parameters = parameter)

private def liftLiteral : Map (domain.family.projection.pullback parameter) (domain.family.projection.pullback scope.parameters) where
  apply point := ⟨(oldChart.apply point.val.1, point.val.2),
    point.property.trans (congrArg (fun map => map.apply point.val.1) agrees).symm⟩
  natural point sub := Subtype.ext (Prod.ext (oldChart.natural point.val.1 sub) rfl)

/-- An already given local chart lifts to the exact native external scope. -/
def lexicalChart : Map (domain.family.projection.pullback parameter) (scope.underExternal domain).total :=
  (liftLiteral scope domain parameter oldChart agrees).thenMap (underExternalIso scope domain).forward

theorem lexicalChart_old :
    (lexicalChart scope domain parameter oldChart agrees).thenMap (domain.reindex scope.parameters).family.projection =
      (domain.family.projection.pullbackProjection parameter).thenMap oldChart :=
  congrArg (liftLiteral scope domain parameter oldChart agrees).thenMap (reindexIso_old domain scope.parameters)

theorem lexicalChart_external :
    (lexicalChart scope domain parameter oldChart agrees).thenMap (scope.underExternal domain).parameters =
      domain.family.projection.pullbackForget parameter :=
  congrArg (liftLiteral scope domain parameter oldChart agrees).thenMap (underExternalIso_external scope domain)

end Chart

variable {scope} {host : Host.{u}} {token : Nat} {body : RawType} {formed : TypeForm scope.total}

/-- The external constructor of the independent type derivation supplies
    the original host domain and the body in its actual extended scope. -/
structure ExternalClause (host : Host.{u}) (scope : Scope.{u}) (token : Nat)
    (body : RawType) (formed : TypeForm scope.total) where
  domain : Fibrant.{u+1,u} scope.base
  read : host.external.type scope.base token = some domain
  codomain : TypeForm (scope.underExternal domain).total
  tail : TypeDerives host (scope.underExternal domain) body codomain
  exact_type : formed = .externalProduct (domain.reindex scope.parameters) codomain

theorem externalClause_exists (checked : TypeDerives host scope (.externalProduct token body) formed) :
    Nonempty (ExternalClause host scope token body formed) := by
  cases checked with
  | external found tail => exact ⟨⟨_, found, _, tail, rfl⟩⟩

/-- Select the domain of one actual checked external binder. -/
def checkedExternal (checked : TypeDerives host scope (.externalProduct token body) formed) :
    ExternalClause host scope token body formed :=
  Classical.choice (externalClause_exists checked)

theorem selected_domain_exact (checked : TypeDerives host scope (.externalProduct token body) formed)
    (named : host.external.type scope.base token = some domain) :
    (checkedExternal checked).domain = domain :=
  Option.some.inj ((checkedExternal checked).read.symm.trans named)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (parameter : Morphism S (external P scope.base))
  (checked : TypeDerives host scope (.externalProduct token body) formed)

def bindChecked : Shape P := bind parameter (checkedExternal checked).domain

def bindChecked_old : Morphism (bindChecked parameter checked) S :=
  oldInput parameter (checkedExternal checked).domain

def bindChecked_external :
    Morphism (bindChecked parameter checked) (external P (scope.underExternal (checkedExternal checked).domain).base) :=
  newParameter parameter (checkedExternal checked).domain

def bindChecked_generated (body : Generated P S) : Generated P (bindChecked parameter checked) :=
  generated parameter (checkedExternal checked).domain body

end NativeClause

end
end NatCubical.Glue.Sections.SignatureNativePrefixExternalBindings
