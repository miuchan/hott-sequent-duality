import CubicalSignatureNativePositiveFieldTraces
import CubicalSignatureNativeExternalFieldStep

namespace NatCubical.Glue.Sections.SignatureNativeExternalFieldTraces

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm RawSignature)
open SignatureKaposiKovacsDecodedFields (Decoded)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeFieldAnchors (Environment)
open SignatureNativeFieldTraceExtension (FieldRule Cubical Step StepComposition Composable Reader Trace compile)
open SignatureNativePositiveFieldTraces (Positive)
open SignatureNativeExternalFieldStep (externalAt)
open SignatureMixedDependentChoices (OverMap)

universe u

noncomputable section

variable {X Y : Context.{u}} {first next : Scope.{u}}
  {p : Map X first.total} {q : Map Y next.total} {change : Map X Y} {rank : Nat}

/-- Both extra product forms compare the two graphs selected by the same written declaration. -/
inductive Products (sourceHost targetHost : Host.{u}) (environment : Environment p q change rank) :
    (written : RawType) → {l : TypeForm first.total} → {r : TypeForm next.total} → Graph l p → Graph r q → Type (u+2) where
  | positive {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total} {source : Graph l p} {target : Graph r q}
      (data : Positive sourceHost targetHost environment written source target) :
      Products sourceHost targetHost environment written source target
  | external {token : Nat} {bodyRaw : RawType}
      {firstDomain : Fibrant.{u+1,u} first.base} {nextDomain : Fibrant.{u+1,u} next.base}
      {firstBody : TypeForm (first.underExternal firstDomain).total}
      {nextBody : TypeForm (next.underExternal nextDomain).total}
      {source : Graph (.externalProduct (externalAt first firstDomain) firstBody) p}
      {target : Graph (.externalProduct (externalAt next nextDomain) nextBody) q}
      (data : SignatureNativeExternalFieldStep.Step (sourceHost := sourceHost) (targetHost := targetHost)
        environment token bodyRaw source target) :
      Products sourceHost targetHost environment (.externalProduct token bodyRaw) source target

abbrev productRule : FieldRule.{u} :=
  fun {_X _Y} {_first _next} {_p _q _change _rank} sourceHost targetHost environment written {_l _r} source target =>
    Products sourceHost targetHost environment written source target

namespace Products

variable {sourceHost targetHost : Host.{u}} {environment : Environment p q change rank} {written : RawType}
  {l : TypeForm first.total} {r : TypeForm next.total} {source : Graph l p} {target : Graph r q}
  (comparison : Products sourceHost targetHost environment written source target)

include comparison in
theorem derives : RawType.Derives sourceHost first written l ∧ RawType.Derives targetHost next written r := by
  cases comparison with
  | positive rule => cases rule with | product step => exact ⟨step.sourceDerives, step.targetDerives⟩
  | external step => exact ⟨step.sourceDerives, step.targetDerives⟩

include comparison in
theorem checks : RawType.elaborate sourceHost first written = some l ∧ RawType.elaborate targetHost next written = some r :=
  ⟨(RawType.elaborate_iff sourceHost).mpr comparison.derives.1, (RawType.elaborate_iff targetHost).mpr comparison.derives.2⟩

def restrict {d : Nat} (sub : CubeSub rank d) : Products sourceHost targetHost (environment.restrict sub) written source target := by
  cases comparison with
  | positive rule => exact .positive (rule.restrict sub)
  | external step => exact .external (step.restrict sub)

private theorem positive_congr {updated : Environment p q change rank}
    {left : Positive sourceHost targetHost environment written source target}
    {right : Positive sourceHost targetHost updated written source target}
    (same : environment = updated) (data : HEq left right) : HEq (Products.positive left) (Products.positive right) := by
  cases same
  cases data
  rfl

private theorem positiveStep_congr {index : Nat} {body : RawTerm}
    {leftDomain : Term first.total russellUniverse.{u}} {rightDomain : Term next.total russellUniverse.{u}}
    {leftBody : Term (Decoded leftDomain).total russellUniverse.{u}}
    {rightBody : Term (Decoded rightDomain).total russellUniverse.{u}}
    {source : Graph (.inductiveProduct leftDomain (.decoded leftBody)) p}
    {target : Graph (.inductiveProduct rightDomain (.decoded rightBody)) q}
    {updated : Environment p q change rank}
    {left : SignatureNativePositiveFieldStep.Step (sourceHost := sourceHost) (targetHost := targetHost)
      environment index body source target}
    {right : SignatureNativePositiveFieldStep.Step (sourceHost := sourceHost) (targetHost := targetHost)
      updated index body source target}
    (same : environment = updated) (data : HEq left right) :
    HEq (Products.positive (.product left)) (Products.positive (.product right)) := by
  cases same
  cases data
  rfl

theorem external_congr {token : Nat} {bodyRaw : RawType}
    {leftDomain : Fibrant.{u+1,u} first.base} {rightDomain : Fibrant.{u+1,u} next.base}
    {leftBody : TypeForm (first.underExternal leftDomain).total}
    {rightBody : TypeForm (next.underExternal rightDomain).total}
    {source : Graph (.externalProduct (externalAt first leftDomain) leftBody) p}
    {target : Graph (.externalProduct (externalAt next rightDomain) rightBody) q}
    {updated : Environment p q change rank}
    {left : SignatureNativeExternalFieldStep.Step (sourceHost := sourceHost) (targetHost := targetHost)
      environment token bodyRaw source target}
    {right : SignatureNativeExternalFieldStep.Step (sourceHost := sourceHost) (targetHost := targetHost)
      updated token bodyRaw source target}
    (same : environment = updated) (data : HEq left right) : HEq (Products.external left) (Products.external right) := by
  cases same
  cases data
  rfl

theorem restrict_id : HEq (comparison.restrict CubeSub.identity) comparison := by
  cases comparison with
  | positive rule => exact positive_congr environment.restrict_id rule.restrict_id
  | external step => exact external_congr environment.restrict_id step.restrict_id

theorem restrict_compose {d e : Nat} (one : CubeSub rank d) (two : CubeSub d e) :
    HEq ((comparison.restrict one).restrict two) (comparison.restrict (one.thenDo two)) := by
  cases comparison with
  | positive rule => exact positive_congr (environment.restrict_compose one two) (rule.restrict_compose one two)
  | external step => exact external_congr (environment.restrict_compose one two) (step.restrict_compose one two)

theorem restrict_congruent {d : Nat} {one two : CubeSub rank d} (same : CubeEquivalent one two) :
    HEq (comparison.restrict one) (comparison.restrict two) := by
  cases comparison with
  | positive rule => exact positive_congr (environment.restrict_congruent same) (rule.restrict_congruent same)
  | external step => exact external_congr (environment.restrict_congruent same) (step.restrict_congruent same)

end Products

def productCubical : Cubical productRule where
  restrict comparison sub := comparison.restrict sub
  identity comparison := comparison.restrict_id
  compose comparison one two := comparison.restrict_compose one two
  congruent comparison _ _ same := comparison.restrict_congruent same

section ExternalRead

variable {sourceHost targetHost : Host.{u}} {environment : Environment p q change rank} {token : Nat} {bodyRaw : RawType}

/-- Remember the original external domain at the source of a field comparison. Literal equality
    of its sampled reindexing does not identify that declared domain. -/
private inductive ExternalFrom (domain : Fibrant.{u+1,u} first.base) :
    {l : TypeForm first.total} → {r : TypeForm next.total} → Graph l p → Graph r q → Type (u+2) where
  | selected {to : Fibrant.{u+1,u} next.base} {body : TypeForm (first.underExternal domain).total}
      {nextBody : TypeForm (next.underExternal to).total}
      {source : Graph (.externalProduct (externalAt first domain) body) p}
      {target : Graph (.externalProduct (externalAt next to) nextBody) q}
      (data : SignatureNativeExternalFieldStep.Step (sourceHost := sourceHost) (targetHost := targetHost)
        environment token bodyRaw source target) : ExternalFrom domain source target

private def ExternalFrom.products {domain : Fibrant.{u+1,u} first.base}
    {l : TypeForm first.total} {r : TypeForm next.total} {source : Graph l p} {target : Graph r q}
    (view : ExternalFrom (sourceHost := sourceHost) (targetHost := targetHost) (environment := environment)
      (token := token) (bodyRaw := bodyRaw) domain source target) :
    Products sourceHost targetHost environment (.externalProduct token bodyRaw) source target := by
  cases view with
  | selected step => exact .external step

private def externalFrom {domain : Fibrant.{u+1,u} first.base}
    {l : TypeForm first.total} {r : TypeForm next.total} {source : Graph l p} {target : Graph r q}
    (data : Products sourceHost targetHost environment (.externalProduct token bodyRaw) source target)
    (checked : sourceHost.external.type first.base token = some domain) :
    {view : ExternalFrom (sourceHost := sourceHost) (targetHost := targetHost) (environment := environment)
      (token := token) (bodyRaw := bodyRaw) domain source target // view.products = data} := by
  cases data with
  | positive impossible => cases impossible
  | external step =>
    have domains := Option.some.inj (checked.symm.trans step.sourceDomainRead)
    cases domains
    exact ⟨.selected step, rfl⟩

end ExternalRead

def thenStep : StepComposition (productRule.{u}) := by
  intro X Y Z first middle last sourceHost middleHost targetHost p q r move after rank incoming outgoing written l m n source shared target one two
  cases one with
  | native before =>
    cases two with
    | native next => exact .native (before.thenMap next)
    | additional rule => cases rule with
      | positive rule => cases rule; cases before
      | external => cases before
  | additional rule =>
    cases rule with
    | positive before =>
      cases before with
      | product before =>
        cases two with
        | native next => cases next
        | additional rule =>
          cases rule with
          | positive next =>
            cases next with
            | product next => exact .additional (.positive (.product (before.thenMap next)))
    | external before =>
      cases two with
      | native next => cases next
      | additional rule =>
        cases (externalFrom rule before.targetDomainRead).val with
        | selected next => exact .additional (.external (before.thenMap next))

section Composition

variable {Z : Context.{u}} {last : Scope.{u}} {r : Map Z last.total} {after : Map Y Z}
  {sourceHost middleHost targetHost : Host.{u}} {incoming : Environment p q change rank}
  {outgoing : Environment q r after rank} {written : RawType}
  {l : TypeForm first.total} {m : TypeForm next.total} {n : TypeForm last.total}
  {source : Graph l p} {shared : Graph m q} {target : Graph n r}
  (one : Step productRule (sourceHost := sourceHost) (targetHost := middleHost) incoming written source shared)
  (two : Step productRule (sourceHost := middleHost) (targetHost := targetHost) outgoing written shared target)

theorem thenStep_nextEnvironment :
    (thenStep one two).nextEnvironment = one.nextEnvironment.thenMap two.nextEnvironment middleHost := by
  cases one with
  | native before =>
    cases two with
    | native next => exact before.nextEnvironment_thenMap next
    | additional rule => cases rule with
      | positive rule => cases rule; cases before
      | external => cases before
  | additional rule =>
    cases rule with
    | positive before =>
      cases before with
      | product before =>
        cases two with
        | native next => cases next
        | additional rule =>
          cases rule with
          | positive next =>
            cases next with
            | product next => exact before.nextEnvironment_thenMap next
    | external before =>
      cases two with
      | native next => cases next
      | additional rule =>
        have reads := (externalFrom rule before.targetDomainRead).property
        generalize (externalFrom rule before.targetDomainRead).val = view at reads
        cases view with
        | selected next =>
          change Products.external next = rule at reads
          subst rule
          exact before.nextEnvironment_thenMap next

theorem thenStep_restrict {d : Nat} (sub : CubeSub rank d) :
    HEq ((thenStep one two).restrict productCubical sub)
      (thenStep (one.restrict productCubical sub) (two.restrict productCubical sub)) := by
  have same := incoming.thenMap_restrict outgoing middleHost sub
  cases one with
  | native before =>
    cases two with
    | native next => exact Step.native_congr same (before.thenMap_restrict next sub)
    | additional rule => cases rule with
      | positive rule => cases rule; cases before
      | external => cases before
  | additional rule =>
    cases rule with
    | positive before =>
      cases before with
      | product before =>
        cases two with
        | native next => cases next
        | additional rule =>
          cases rule with
          | positive next =>
            cases next with
            | product next =>
              exact Step.additional_congr same (Products.positiveStep_congr same (before.thenMap_restrict next sub))
    | external before =>
      cases two with
      | native next => cases next
      | additional rule =>
        have reads := (externalFrom rule before.targetDomainRead).property
        generalize (externalFrom rule before.targetDomainRead).val = view at reads
        cases view with
        | selected next =>
          change Products.external next = rule at reads
          subst rule
          exact Step.additional_congr same (Products.external_congr same (before.thenMap_restrict next sub))

end Composition

def productComposition : Composable productRule productCubical where
  thenStep := thenStep
  nextEnvironment := thenStep_nextEnvironment
  restrict one two sub := thenStep_restrict one two sub

/-- Local product evidence is selected on the actual checked native formations and graphs. -/
abbrev ReadProducts (sourceHost targetHost : Host.{u}) (change : Map X Y) (rank : Nat) :=
  ∀ {first next : Scope.{u}} {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total},
    RawType.Derives sourceHost first written l → RawType.Derives targetHost next written r →
    ∀ {p : Map X first.total} {q : Map Y next.total}
      (environment : Environment p q change rank) (source : Graph l p) (target : Graph r q),
      Option (Products sourceHost targetHost environment written source target)

variable {sourceHost targetHost : Host.{u}}
  (native : SignatureNativeFieldCubes.Reader sourceHost targetHost change rank)
  (products : ReadProducts sourceHost targetHost change rank)

def fieldReader : Reader productRule sourceHost targetHost change rank := by
  intro _ _ _ _ _ left right _ _ environment source target
  exact ((products left right environment source target).map Step.additional).orElse fun _ =>
    (native left right environment source target).map Step.native

theorem fieldReader_product {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total}
    {left : RawType.Derives sourceHost first written l} {right : RawType.Derives targetHost next written r}
    {environment : Environment p q change rank} {source : Graph l p} {target : Graph r q}
    {step : Products sourceHost targetHost environment written source target}
    (found : products left right environment source target = some step) :
    fieldReader native products left right environment source target = some (.additional step) := by
  simp only [fieldReader, found, Option.map_some, Option.orElse_some]

variable {written : RawSignature} {left : Fields sourceHost first written} {right : Fields targetHost next written}
  {source : OverMap (basePrefix left) p} {target : OverMap (basePrefix right) q} {environment : Environment p q change rank}

def compileProducts (left : Fields sourceHost first written) (right : Fields targetHost next written)
    (source : OverMap (basePrefix left) p) (target : OverMap (basePrefix right) q) (environment : Environment p q change rank) :=
  compile (fieldReader native products) left right source target environment

include native products in
theorem compileProducts_checks {trace : Trace productRule left right source target environment}
    (_found : compileProducts native products left right source target environment = some trace) :
    SignatureKaposiKovacsSyntax.checkSignature sourceHost first written = some left.finish ∧
      SignatureKaposiKovacsSyntax.checkSignature targetHost next written = some right.finish :=
  trace.checks

theorem compileProducts_replay (trace : Trace productRule left right source target environment)
    (found : trace.follows (fieldReader native products)) :
    compileProducts native products left right source target environment = some trace :=
  trace.replays (fieldReader native products) found

end
end NatCubical.Glue.Sections.SignatureNativeExternalFieldTraces
