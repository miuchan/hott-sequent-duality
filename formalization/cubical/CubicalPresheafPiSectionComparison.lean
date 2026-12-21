import CubicalPresheafPiBaseChange
import CubicalSmallDisplayedProducts
import CubicalSignatureKaposiKovacsDisplayedUniverse
import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.DependentProduct

open BoundSides (CubeSub)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u v w x y z m u₁ v₁ w₁

variable {context : Presheaf.{u}} {domain : Presheaf.{v}} {codomain : Presheaf.{w}}
  {localContext : Presheaf.{x}} {localDomain : Presheaf.{y}} {localCodomain : Presheaf.{z}}
  {a : Map domain context} {b : Map codomain domain}
  {a' : Map localDomain localContext} {b' : Map localCodomain localDomain}
  {change : Map localContext context}
  (domainMap : FamilyMap a' a change) (codomainMap : FamilyMap b' b domainMap.value)

/-- An argument request consists of its local parameter and requested target
    argument, in the literal matching pullback. -/
def matchingArgument : Map localDomain (a.pullback change) where
  apply point := ⟨(a'.apply point, domainMap.value.apply point), domainMap.over point⟩
  natural point sub := Subtype.ext (Prod.ext (a'.natural point sub) (domainMap.value.natural point sub))

/-- Select an argument naturally on the actual matching square. A choice
    need not be the only argument giving the requested read. -/
structure ArgumentSection where
  choose : Map (a.pullback change) localDomain
  reads : choose.thenMap (matchingArgument domainMap) = Map.identityMap _

namespace ArgumentSection

variable {domainMap} (selected : ArgumentSection domainMap)

theorem parameter {d : Nat} (request : (a.pullback change).At d) :
    a'.apply (selected.choose.apply request) = request.val.1 :=
  congrArg (fun map => (map.apply request).val.1) selected.reads

theorem argument {d : Nat} (request : (a.pullback change).At d) :
    domainMap.value.apply (selected.choose.apply request) = request.val.2 :=
  congrArg (fun map => (map.apply request).val.2) selected.reads

def ofLift (pull : domainMap.Lift) : ArgumentSection domainMap where
  choose := liftMap pull (a.pullbackProjection change) (a.pullbackForget change) (fun point => point.property)
  reads := Map.equal_of_apply_eq fun point => Subtype.ext
    (Prod.ext (pull.lift_parameter _ _ point.property) (pull.lift_value _ _ point.property))

/-- A uniform matching filler selects a natural section via the actual
    centre of each matching fibre. -/
noncomputable def ofUniform {A B C D : Presheaf.{m}} {source : Map A C} {target : Map B D} {base : Map C D}
    {comparison : FamilyMap source target base}
    (fillers : UniformFillers (over := matchingArgument comparison) Cofibrations.original) :
    ArgumentSection comparison :=
  ⟨fillers.contractedFibres.centre, Map.equal_of_apply_eq fillers.contractedFibres.sectionAt⟩

section Composition

variable {farContext : Presheaf.{u₁}} {farDomain : Presheaf.{v₁}}
  {farProjection : Map farDomain farContext} {further : Map context farContext}
  {second : FamilyMap a farProjection further} (next : ArgumentSection second)

private def middle : Map (farProjection.pullback (change.thenMap further)) (farProjection.pullback further) where
  apply point := ⟨(change.apply point.val.1, point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext (change.natural point.val.1 sub) rfl)

private def intoFirst : Map (farProjection.pullback (change.thenMap further)) (a.pullback change) where
  apply point := ⟨(point.val.1, next.choose.apply (middle.apply point)), next.parameter (middle.apply point)⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((next.choose.natural (middle.apply point) sub).trans
    (congrArg next.choose.apply (middle.natural point sub))))

/-- Compose actual argument sections in reverse order of the family
    maps. Each step names its own intermediate argument. -/
def thenSection : ArgumentSection (domainMap.thenFamily second) where
  choose := (intoFirst next).thenMap selected.choose
  reads := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (selected.parameter ((intoFirst next).apply point))
    ((congrArg second.value.apply (selected.argument ((intoFirst next).apply point))).trans
      (next.argument (middle.apply point))))

theorem thenSection_choose {d : Nat} (parameter : localContext.At d) (arg : farDomain.At d)
    (fits : farProjection.apply arg = (change.thenMap further).apply parameter) :
    let named : (farProjection.pullback further).At d := ⟨(change.apply parameter, arg), fits⟩
    let mid := next.choose.apply named
    (selected.thenSection next).choose.apply ⟨(parameter, arg), fits⟩ =
      selected.choose.apply ⟨(parameter, mid), next.parameter named⟩ := rfl

end Composition

/-- Compare choices at the same request. Both base equations are kept
    explicit so the comparison works with differently presented base maps. -/
def Agrees {alternate : Map localContext context} {other : FamilyMap a' a alternate}
    (next : ArgumentSection other) : Prop :=
  ∀ {d : Nat} (parameter : localContext.At d) (arg : domain.At d)
    (firstFits : a.apply arg = change.apply parameter) (nextFits : a.apply arg = alternate.apply parameter),
    selected.choose.apply ⟨(parameter, arg), firstFits⟩ = next.choose.apply ⟨(parameter, arg), nextFits⟩

theorem agrees_ofLift {alternate : Map localContext context} {other : FamilyMap a' a alternate}
    (lift : other.Lift) (lower : domainMap.value = other.value) : selected.Agrees (ofLift lift) := by
  intro d parameter arg firstFits nextFits
  apply lift.ext
  · exact (selected.parameter ⟨(parameter, arg), firstFits⟩).trans
      ((ofLift lift).parameter ⟨(parameter, arg), nextFits⟩).symm
  · exact (congrArg (fun map => map.apply (selected.choose.apply ⟨(parameter, arg), firstFits⟩)) lower).symm.trans
      ((selected.argument ⟨(parameter, arg), firstFits⟩).trans
        ((ofLift lift).argument ⟨(parameter, arg), nextFits⟩).symm)

end ArgumentSection

variable (selected : ArgumentSection domainMap)

private def request (parameter : localContext.At d) (sub : CubeSub d e) (arg : domain.At e)
    (named : a.apply arg = context.restrict (change.apply parameter) sub) : (a.pullback change).At e :=
  ⟨(localContext.restrict parameter sub, arg), named.trans (change.natural parameter sub)⟩

private def mappedWithSection {parameter : localContext.At d} (body : Section a' b' parameter) :
    Section a b (change.apply parameter) where
  apply sub arg named :=
    codomainMap.value.apply (body.apply sub (selected.choose.apply (request parameter sub arg named)) (selected.parameter _))
  atArgument sub arg named := by
    let target := request parameter sub arg named
    let lifted := selected.choose.apply target
    let value := body.apply sub lifted (selected.parameter target)
    exact (codomainMap.over value).trans
      ((congrArg domainMap.value.apply (body.atArgument sub lifted _)).trans (selected.argument target))
  natural sub arg named next namedNext := by
    let first := request parameter sub arg named
    let extended := request parameter (sub.thenDo next) (domain.restrict arg next) namedNext
    let lifted := selected.choose.apply first
    have afterAt : a'.apply (localDomain.restrict lifted next) = localContext.restrict parameter (sub.thenDo next) :=
      (a'.natural lifted next).symm.trans
        ((congrArg (fun p => localContext.restrict p next) (selected.parameter first)).trans (localContext.compose parameter sub next))
    have same : (a.pullback change).restrict first next = extended :=
      Subtype.ext (Prod.ext (localContext.compose parameter sub next) rfl)
    have natural := (selected.choose.natural first next).trans (congrArg selected.choose.apply same)
    exact (codomainMap.value.natural (body.apply sub lifted _) next).trans
      (congrArg codomainMap.value.apply ((body.natural sub lifted _ next afterAt).trans
        (body.apply_arg_eq (sub.thenDo next) natural afterAt _)))
  congruent {e} {sub next} same arg named namedNext := by
    let first := request parameter sub arg named
    let second := request parameter next arg namedNext
    have sameRequest : first = second := Subtype.ext (Prod.ext (localContext.congruent parameter same) rfl)
    let lifted := selected.choose.apply first
    have atNext : a'.apply lifted = localContext.restrict parameter next :=
      (selected.parameter first).trans (localContext.congruent parameter same)
    exact congrArg codomainMap.value.apply ((body.congruent same lifted _ atNext).trans
      (body.apply_arg_eq next (congrArg selected.choose.apply sameRequest) atNext _))

private theorem mappedWithSection_restrict {parameter : localContext.At d} (body : Section a' b' parameter)
    (sub : CubeSub d e) :
    HEq ((mappedWithSection domainMap codomainMap selected body).restrict sub)
      (mappedWithSection domainMap codomainMap selected (body.restrict sub)) := by
  apply Section.dependent_ext (change.natural parameter sub)
  intro f next arg before after
  apply congrArg codomainMap.value.apply
  apply body.apply_arg_eq (sub.thenDo next)
  apply congrArg selected.choose.apply
  exact Subtype.ext (Prod.ext (localContext.compose parameter sub next).symm rfl)

/-- The full dependent-product comparison uses a natural chosen argument
    section. Uniqueness of the chosen preimage is unnecessary. -/
def productMapWithSection :
    FamilyMap (displayed a' b').projection (displayed a b).projection change where
  value := ⟨fun point => ⟨change.apply point.1, mappedWithSection domainMap codomainMap selected point.2⟩,
    fun point sub => Sigma.ext (change.natural point.1 sub) (mappedWithSection_restrict domainMap codomainMap selected point.2 sub)⟩
  over _ := rfl

theorem productMapWithSection_ofLift (pull : domainMap.Lift) :
    productMapWithSection domainMap codomainMap (ArgumentSection.ofLift pull) =
      productMap domainMap codomainMap pull := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Section.ext
  intro e sub arg named
  rfl

section Composition

variable {farContext : Presheaf.{u₁}} {farDomain : Presheaf.{v₁}} {farCodomain : Presheaf.{w₁}}
  {farProjection : Map farDomain farContext} {farValue : Map farCodomain farDomain}
  {further : Map context farContext} (nextLower : FamilyMap a farProjection further)
  (nextUpper : FamilyMap b farValue nextLower.value) (next : ArgumentSection nextLower)

theorem productMapWithSection_then :
    (productMapWithSection domainMap codomainMap selected).thenFamily (productMapWithSection nextLower nextUpper next) =
      productMapWithSection (domainMap.thenFamily nextLower) (codomainMap.thenFamily nextUpper) (selected.thenSection next) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  refine Sigma.ext (show further.apply (change.apply point.1) = (change.thenMap further).apply point.1 by rfl) ?_
  apply heq_of_eq
  apply Section.ext
  intro e sub arg named
  let independent := request (change.apply point.1) sub arg named
  let combined : (farProjection.pullback further).At e :=
    ⟨(change.apply (localContext.restrict point.1 sub), arg), named.trans ((change.thenMap further).natural point.1 sub)⟩
  have sameRequest : independent = combined := Subtype.ext (Prod.ext (change.natural point.1 sub) rfl)
  have sameArgument := congrArg next.choose.apply sameRequest
  apply congrArg nextUpper.value.apply
  apply congrArg codomainMap.value.apply
  apply point.2.apply_arg_eq sub
  apply congrArg selected.choose.apply
  exact Subtype.ext (Prod.ext rfl sameArgument)

end Composition

theorem productMapWithSection_agrees {alternate : Map localContext context}
    (same : change = alternate) (other : FamilyMap a' a alternate)
    (otherBody : FamilyMap b' b other.value) (otherChoice : ArgumentSection other)
    (values : codomainMap.value = otherBody.value) (choices : selected.Agrees otherChoice) :
    (productMapWithSection domainMap codomainMap selected).value =
      (productMapWithSection other otherBody otherChoice).value := by
  cases same
  apply Map.equal_of_apply_eq
  intro d point
  refine Sigma.ext (show change.apply point.1 = change.apply point.1 by rfl) ?_
  apply heq_of_eq
  apply Section.ext
  intro e sub arg named
  let first := selected.choose.apply (request point.1 sub arg named)
  let next := otherChoice.choose.apply (request point.1 sub arg named)
  have chooseSame : first = next := choices (localContext.restrict point.1 sub) arg _ _
  change codomainMap.value.apply (point.2.apply sub first _) =
    otherBody.value.apply (point.2.apply sub next _)
  rw [values]
  exact congrArg otherBody.value.apply (point.2.apply_arg_eq sub chooseSame _ _)

section Compact

open SignatureIdentityCompiler (Context)
open SmallDisplayedProducts (fibrant presentation encodeMap)

variable {A D : Context.{m}} {U : Fibrant.{m+1,m} A} {V : Fibrant.{m+1,m} D}
  {X : Fibrant.{m+1,m} U.family.total} {Y : Fibrant.{m+1,m} V.family.total} {base : Map A D}

/-- Lower the chosen section comparison to the literal small dependent
    product presentation, using its original encoding and decoding. -/
def compactMapWithSection (lower : FamilyMap U.family.projection V.family.projection base)
    (upper : FamilyMap X.family.projection Y.family.projection lower.value) (choice : ArgumentSection lower) :
    FamilyMap (fibrant U X).family.projection (fibrant V Y).family.projection base :=
  (((presentation U.family X.family).encode).thenFamily
    (productMapWithSection lower upper choice)).thenFamily (presentation V.family Y.family).decode

/-- Evaluate a moved compact member at a requested cube argument using
    exactly the argument selected by the natural section. -/
theorem compactMapWithSection_probe (lower : FamilyMap U.family.projection V.family.projection base)
    (upper : FamilyMap X.family.projection Y.family.projection lower.value) (choice : ArgumentSection lower)
    {d e : Nat} (function : (fibrant U X).family.total.At d) (sub : CubeSub d e) (arg : V.family.total.At e)
    (fits : V.family.projection.apply arg = D.restrict (base.apply function.1) sub) :
    let named := request function.1 sub arg fits
    ((encodeMap V.family Y.family).apply ((compactMapWithSection lower upper choice).value.apply function)).2.apply sub arg fits =
      upper.value.apply (((encodeMap U.family X.family).apply function).2.apply
        sub (choice.choose.apply named) (choice.parameter named)) := by
  let moved := (productMapWithSection lower upper choice).value.apply ((encodeMap U.family X.family).apply function)
  change (SmallDisplayedProducts.Member.encode (SmallDisplayedProducts.Member.decode moved.2)).apply sub arg fits = _
  exact congrArg (fun candidate => candidate.apply sub arg fits) (SmallDisplayedProducts.Member.encode_decode moved.2)

theorem compactMapWithSection_ofLift (lower : FamilyMap U.family.projection V.family.projection base)
    (upper : FamilyMap X.family.projection Y.family.projection lower.value) (lift : lower.Lift) :
    compactMapWithSection lower upper (ArgumentSection.ofLift lift) =
      (((presentation U.family X.family).encode).thenFamily
        (productMap lower upper lift)).thenFamily (presentation V.family Y.family).decode := by
  unfold compactMapWithSection
  rw [productMapWithSection_ofLift]

theorem compactMapWithSection_agrees {otherBase : Map A D} (same : base = otherBase)
    (lower : FamilyMap U.family.projection V.family.projection base)
    (upper : FamilyMap X.family.projection Y.family.projection lower.value) (choice : ArgumentSection lower)
    (otherLower : FamilyMap U.family.projection V.family.projection otherBase)
    (otherUpper : FamilyMap X.family.projection Y.family.projection otherLower.value) (otherChoice : ArgumentSection otherLower)
    (values : upper.value = otherUpper.value) (choices : choice.Agrees otherChoice) :
    (compactMapWithSection lower upper choice).value = (compactMapWithSection otherLower otherUpper otherChoice).value :=
  congrArg (fun value => ((presentation U.family X.family).encode.value.thenMap value).thenMap
    (presentation V.family Y.family).decode.value)
    (productMapWithSection_agrees lower upper choice same otherLower otherUpper otherChoice values choices)

theorem compactMapWithSection_then {E : Context.{m}} {W : Fibrant.{m+1,m} E}
    {Z : Fibrant.{m+1,m} W.family.total} {further : Map D E}
    (lower : FamilyMap U.family.projection V.family.projection base)
    (upper : FamilyMap X.family.projection Y.family.projection lower.value) (choice : ArgumentSection lower)
    (nextLower : FamilyMap V.family.projection W.family.projection further)
    (nextUpper : FamilyMap Y.family.projection Z.family.projection nextLower.value) (next : ArgumentSection nextLower) :
    (compactMapWithSection lower upper choice).thenFamily (compactMapWithSection nextLower nextUpper next) =
      compactMapWithSection (lower.thenFamily nextLower) (upper.thenFamily nextUpper) (choice.thenSection next) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let first := productMapWithSection lower upper choice
  let last := productMapWithSection nextLower nextUpper next
  let arg := ((presentation U.family X.family).encode.value).apply point
  let read := (presentation W.family Z.family).decode.value
  exact (congrArg (fun value => read.apply (last.value.apply value))
    (SmallDisplayedProducts.encodeMap_decodeMap V.family Y.family (first.value.apply arg))).trans
    (congrArg (fun composed => read.apply (composed.value.apply arg))
      (productMapWithSection_then lower upper choice nextLower nextUpper next))

end Compact

end NatCubical.Glue.Sections.DependentProduct
