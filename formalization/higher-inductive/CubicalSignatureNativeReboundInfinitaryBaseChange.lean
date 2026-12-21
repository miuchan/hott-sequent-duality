import CubicalSignatureNativeReboundInfinitaryMember

namespace NatCubical.Glue.Sections.SignatureNativeReboundInfinitaryBaseChange

open SignatureExternalProducts (Argument)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawTerm Scope)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument pulledArgument_over)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeCommonArgumentSpine (LocalPayload)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixArityLimits (hom_ext lift lift_left lift_right)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixExternalBindings (binding_square externalMap externalProjection)
open SignatureNativeRawSmallApplicationRead (Selected)
open SignatureNativeReboundInfinitaryMember (Generic)
open SignatureNativeSupportedBasedCodeMotive (Site)
open SignatureNativeSupportedExternalMotive (opened prior)
open SignatureNativeSupportedInfinitaryMember (enter enter_parameter enter_prior)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope nextScope : Scope.{u}} {site : Site P scope}
  (next : Site P nextScope) (change : Map nextScope.base scope.base) (along : Morphism next.input site.input)
  (agrees : ∀ X, (next.parameter.map X).thenMap change = (along.map X).thenMap (site.parameter.map X))
  (domain : Fibrant.{u+1,u} scope.base)

private abbrev moved := opened next (domain.reindex change)
private abbrev slotMap := (domain.family.reindexFamilyMap change).value

include agrees in
private theorem openingSquare (X : P.models.Obj) :
    ((((prior next (domain.reindex change)).thenMap along).map X).thenMap (site.parameter.map X)) =
      ((((moved next change domain).parameter.thenMap (externalMap (slotMap change domain))).map X).thenMap
        ((externalProjection domain).map X)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let previous := ((prior next (domain.reindex change)).map X).apply point
  let external := ((moved next change domain).parameter.map X).apply point
  exact (congrArg (fun map => map.apply previous) (agrees X)).symm.trans
    ((congrArg (fun map => change.apply (map.apply point)) (binding_square next.parameter (domain.reindex change) X)).trans
      ((domain.family.reindexFamilyMap change).over external).symm)

/-- Map the new opened external slot back to its original dependent
    family, while preserving the original caller coordinate. -/
def openedAlongBase : Morphism (moved next change domain).input (opened site domain).input :=
  lift site.parameter (externalProjection domain) ((prior next (domain.reindex change)).thenMap along)
    ((moved next change domain).parameter.thenMap (externalMap (slotMap change domain)))
    (openingSquare next change along agrees domain)

theorem openedAlongBase_prior :
    (openedAlongBase next change along agrees domain).thenMap (prior site domain) =
      (prior next (domain.reindex change)).thenMap along :=
  Morphism.ext (funext (lift_left site.parameter (externalProjection domain) _ _ _))

theorem openedAlongBase_parameter :
    (openedAlongBase next change along agrees domain).thenMap (opened site domain).parameter =
      (moved next change domain).parameter.thenMap (externalMap (slotMap change domain)) :=
  Morphism.ext (funext (lift_right site.parameter (externalProjection domain) _ _ _))

theorem openedAlongBase_enter (argument : Argument domain) :
    (enter next (pullArgument change argument)).thenMap (openedAlongBase next change along agrees domain) =
      along.thenMap (enter site argument) := by
  apply hom_ext site.parameter (externalProjection domain)
  · intro X
    apply Map.equal_of_apply_eq
    intro d point
    let newest := ((enter next (pullArgument change argument)).map X).apply point
    let previous := (along.map X).apply point
    exact (congrArg (fun f => (f.map X).apply newest) (openedAlongBase_prior next change along agrees domain)).trans
      ((congrArg (fun f => (along.map X).apply ((f.map X).apply point)) (enter_prior next (pullArgument change argument))).trans
        (congrArg (fun f => (f.map X).apply previous) (enter_prior site argument)).symm)
  · intro X
    apply Map.equal_of_apply_eq
    intro d point
    let newest := ((enter next (pullArgument change argument)).map X).apply point
    let previous := (along.map X).apply point
    exact (congrArg (fun f => (f.map X).apply newest) (openedAlongBase_parameter next change along agrees domain)).trans
      ((congrArg (fun f => (slotMap change domain).apply (f.apply point))
        (enter_parameter next (pullArgument change argument) X)).trans
        ((congrArg (fun f => f.apply ((next.parameter.map X).apply point)) (pulledArgument_over change argument)).trans
          ((congrArg (fun f => argument.term.name.apply (f.apply point)) (agrees X)).trans
            (congrArg (fun f => f.apply previous) (enter_parameter site argument X)).symm)))

variable {next change along agrees domain}

/-- Lift the generic external binder across an actual outer external
    opening by the outer binder's dependent parameter projection. -/
def externalOpening (outer domain : Fibrant.{u+1,u} scope.base) :
    Morphism (opened (opened site outer) (domain.reindex outer.family.projection)).input (opened site domain).input :=
  openedAlongBase (opened site outer) outer.family.projection (prior site outer)
    (fun X => (binding_square site.parameter outer X).symm) domain

namespace Generic

variable (next change along agrees)
variable (packet : Generic site)

/-- Retain the whole generic section and the same codomain matching at
    the reindexed external domain. -/
def baseChange : Generic next where
  domain := packet.domain.reindex change
  value := packet.value.pull (openedAlongBase next change along agrees packet.domain)
  matching := reindexSupport (openedAlongBase next change along agrees packet.domain) packet.value.family
    (moved next change packet.domain).supported (opened site packet.domain).supported packet.matching

theorem baseChange_observes (argument : Argument (packet.domain.reindex change)) (X : P.models.Obj) :
    let result := (baseChange next change along agrees packet).atArgument argument
    (result.value.map X).thenMap (Russell.classifyTotal (result.family.family X)).value =
      (((enter next argument).thenMap (openedAlongBase next change along agrees packet.domain)).map X).thenMap
        ((packet.value.value.map X).thenMap (Russell.classifyTotal (packet.value.family.family X)).value) := by
  dsimp only [baseChange, Generic.atArgument]
  let on := openedAlongBase next change along agrees packet.domain
  exact ((packet.value.pull on).pull_observes (enter next argument) X).trans
    (congrArg ((enter next argument).map X).thenMap (packet.value.pull_observes on X))

theorem baseChange_pull_observes (argument : Argument packet.domain) (X : P.models.Obj) :
    let result := (baseChange next change along agrees packet).atArgument (pullArgument change argument)
    let original := packet.atArgument argument
    (result.value.map X).thenMap (Russell.classifyTotal (result.family.family X)).value =
      (along.map X).thenMap ((original.value.map X).thenMap (Russell.classifyTotal (original.family.family X)).value) := by
  exact (baseChange_observes next change along agrees packet (pullArgument change argument) X).trans
    ((congrArg (fun f => (f.map X).thenMap ((packet.value.value.map X).thenMap
      (Russell.classifyTotal (packet.value.family.family X)).value))
      (openedAlongBase_enter next change along agrees packet.domain argument)).trans
      (congrArg (along.map X).thenMap (packet.value.pull_observes (enter site argument) X)).symm)

variable {next change along agrees}

/-- Opening an outer external binder preserves the earlier generic
    function over that binder's actual dependent projection. -/
def underExternal (outer : Fibrant.{u+1,u} scope.base) : Generic (opened site outer) :=
  baseChange (opened site outer) outer.family.projection (prior site outer)
    (fun X => (binding_square site.parameter outer X).symm) packet

/-- An accepted rebound call uses the original kernel cut in the new
    scope and reads the old generic section at that exact new argument. -/
theorem underExternal_read_exact (outer : Fibrant.{u+1,u} scope.base) {host : Host.{u}} {address token : Nat}
    {result : LocalPayload (opened site outer).input} (accepted : (underExternal packet outer).read host address token = some result) :
    ∃ (selected : Selected host (scope.underExternal outer) (.variable address) token)
      (same : selected.external = packet.domain.reindex outer.family.projection),
      RawTerm.elaborate host (scope.underExternal outer) (.infinitaryApply (.variable address) token) = some selected.value ∧
      ∀ X, let observed := (result.value.map X).thenMap (Russell.classifyTotal (result.family.family X)).value
        observed = ((opened site outer).chart X).thenMap (observeMember selected.member) ∧
        observed =
          (((enter (opened site outer) (same ▸ selected.argument)).thenMap
            (externalOpening (site := site) outer packet.domain)).map X).thenMap
              ((packet.value.value.map X).thenMap (Russell.classifyTotal (packet.value.family.family X)).value) := by
  obtain ⟨selected, same, _, exactValue, lexical⟩ := (underExternal packet outer).read_exact accepted
  change selected.external = packet.domain.reindex outer.family.projection at same
  cases exactValue
  refine ⟨selected, same, selected.checked, fun X => ⟨lexical X, ?_⟩⟩
  exact baseChange_observes (opened site outer) outer.family.projection (prior site outer)
    (fun X => (binding_square site.parameter outer X).symm) packet (same ▸ selected.argument) X

end Generic

end
end NatCubical.Glue.Sections.SignatureNativeReboundInfinitaryBaseChange
