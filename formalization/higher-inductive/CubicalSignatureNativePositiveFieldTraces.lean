import CubicalSignatureNativeFieldTraceExtensionComposition
import CubicalSignatureNativePositiveFieldStep

namespace NatCubical.Glue.Sections.SignatureNativePositiveFieldTraces

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureMixedDependentChoices (OverMap)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDecodedFields (Decoded)
open SignatureNativeFieldAnchors (Environment)
open SignatureNativeFieldTraceExtension (FieldRule Cubical Step StepComposition Composable)

universe u

noncomputable section

variable {X Y : Context.{u}} {first next : Scope.{u}}
  {p : Map X first.total} {q : Map Y next.total} {change : Map X Y} {rank : Nat}

/-- The added rule is indexed by the original positive-product spelling and by both
    actual checked product graphs. The body is evaluated at the transported domain. -/
inductive Positive (sourceHost targetHost : Host.{u}) (environment : Environment p q change rank) :
    (written : RawType) → {l : TypeForm first.total} → {r : TypeForm next.total} → Graph l p → Graph r q → Type (u+2) where
  | product {index : Nat} {bodyRaw : RawTerm}
      {leftDomain : Term first.total russellUniverse.{u}} {rightDomain : Term next.total russellUniverse.{u}}
      {leftBody : Term (Decoded leftDomain).total russellUniverse.{u}}
      {rightBody : Term (Decoded rightDomain).total russellUniverse.{u}}
      {source : Graph (.inductiveProduct leftDomain (.decoded leftBody)) p}
      {target : Graph (.inductiveProduct rightDomain (.decoded rightBody)) q}
      (data : SignatureNativePositiveFieldStep.Step (sourceHost := sourceHost) (targetHost := targetHost)
        environment index bodyRaw source target) :
      Positive sourceHost targetHost environment (.positiveProduct (.variable index) (.decode bodyRaw)) source target

abbrev positiveRule : FieldRule.{u} :=
  fun {_X _Y} {_first _next} {_p _q _change _rank} sourceHost targetHost environment written {_l _r} source target =>
    Positive sourceHost targetHost environment written source target

namespace Positive

variable {sourceHost targetHost : Host.{u}} {environment : Environment p q change rank} {written : RawType}
  {l : TypeForm first.total} {r : TypeForm next.total} {source : Graph l p} {target : Graph r q}
  (comparison : Positive sourceHost targetHost environment written source target)

def restrict {degree : Nat} (sub : CubeSub rank degree) :
    Positive sourceHost targetHost (environment.restrict sub) written source target := by
  cases comparison with
  | product step => exact .product (step.restrict sub)

private theorem product_congr {index : Nat} {bodyRaw : RawTerm}
    {leftDomain : Term first.total russellUniverse.{u}} {rightDomain : Term next.total russellUniverse.{u}}
    {leftBody : Term (Decoded leftDomain).total russellUniverse.{u}}
    {rightBody : Term (Decoded rightDomain).total russellUniverse.{u}}
    {source : Graph (.inductiveProduct leftDomain (.decoded leftBody)) p}
    {target : Graph (.inductiveProduct rightDomain (.decoded rightBody)) q}
    {env env' : Environment p q change rank}
    {a : SignatureNativePositiveFieldStep.Step (sourceHost := sourceHost) (targetHost := targetHost) env index bodyRaw source target}
    {b : SignatureNativePositiveFieldStep.Step (sourceHost := sourceHost) (targetHost := targetHost) env' index bodyRaw source target}
    (same : env = env') (data : HEq a b) : HEq (Positive.product a) (Positive.product b) := by
  cases same
  cases data
  rfl

theorem restrict_id : HEq (comparison.restrict CubeSub.identity) comparison := by
  cases comparison with
  | product step => exact product_congr environment.restrict_id step.restrict_id

theorem restrict_compose {a b : Nat} (one : CubeSub rank a) (two : CubeSub a b) :
    HEq ((comparison.restrict one).restrict two) (comparison.restrict (one.thenDo two)) := by
  cases comparison with
  | product step => exact product_congr (environment.restrict_compose one two) (step.restrict_compose one two)

theorem restrict_congruent {d : Nat} {one two : CubeSub rank d} (same : CubeEquivalent one two) :
    HEq (comparison.restrict one) (comparison.restrict two) := by
  cases comparison with
  | product step => exact product_congr (environment.restrict_congruent same) (step.restrict_congruent same)

end Positive

def positiveCubical : Cubical positiveRule where
  restrict step sub := step.restrict sub
  identity step := step.restrict_id
  compose step one two := step.restrict_compose one two
  congruent step _ _ same := step.restrict_congruent same

/-- A positive product is recognized by its original raw spelling. The original rules and the
    product rule therefore compose at that spelling without changing the intermediate graph. -/
def thenStep : StepComposition (positiveRule.{u}) := by
  intro X Y Z first middle last sourceHost middleHost targetHost p q r move after rank incoming outgoing written l m n source shared target one two
  cases one with
  | native before =>
    cases two with
    | native next => exact .native (before.thenMap next)
    | additional product =>
      cases product with
      | product => cases before
  | additional product =>
    cases product with
    | product before =>
      cases two with
      | native next => cases next
      | additional product =>
        cases product with
        | product next => exact .additional (.product (before.thenMap next))

section Composition

variable {Z : Context.{u}} {last : Scope.{u}} {r : Map Z last.total} {after : Map Y Z}
  {sourceHost middleHost targetHost : Host.{u}} {incoming : Environment p q change rank}
  {outgoing : Environment q r after rank}
  {written : RawType} {l : TypeForm first.total} {m : TypeForm next.total} {n : TypeForm last.total}
  {source : Graph l p} {shared : Graph m q} {target : Graph n r}
  (one : Step positiveRule (sourceHost := sourceHost) (targetHost := middleHost) incoming written source shared)
  (two : Step positiveRule (sourceHost := middleHost) (targetHost := targetHost) outgoing written shared target)

theorem thenStep_nextEnvironment :
    (thenStep one two).nextEnvironment = one.nextEnvironment.thenMap two.nextEnvironment middleHost := by
  cases one with
  | native before =>
    cases two with
    | native next => exact before.nextEnvironment_thenMap next
    | additional product =>
      cases product with
      | product => cases before
  | additional product =>
    cases product with
    | product before =>
      cases two with
      | native next => cases next
      | additional product =>
        cases product with
        | product next => exact before.nextEnvironment_thenMap next

theorem thenStep_restrict {degree : Nat} (sub : CubeSub rank degree) :
    HEq ((thenStep one two).restrict positiveCubical sub)
      (thenStep (one.restrict positiveCubical sub) (two.restrict positiveCubical sub)) := by
  have same := incoming.thenMap_restrict outgoing middleHost sub
  cases one with
  | native before =>
    cases two with
    | native next => exact Step.native_congr (rule := positiveRule) same (before.thenMap_restrict next sub)
    | additional product =>
      cases product with
      | product => cases before
  | additional product =>
    cases product with
    | product before =>
      cases two with
      | native next => cases next
      | additional product =>
        cases product with
        | product next =>
          exact Step.additional_congr (rule := positiveRule) same
            (Positive.product_congr same (before.thenMap_restrict next sub))

end Composition

def positiveComposition : Composable positiveRule positiveCubical where
  thenStep := thenStep
  nextEnvironment := thenStep_nextEnvironment
  restrict one two sub := thenStep_restrict one two sub

section NativeInclusion

open SignatureKaposiKovacsSyntax (RawSignature)

variable {Z : Context.{u}} {last : Scope.{u}} {r : Map Z last.total} {after : Map Y Z}
  {sourceHost middleHost targetHost : Host.{u}} {incoming : Environment p q change rank}
  {outgoing : Environment q r after rank} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {middleFields : Fields middleHost next written}
  {rightFields : Fields targetHost last written}
  {left : OverMap (basePrefix leftFields) p} {shared : OverMap (basePrefix middleFields) q}
  {right : OverMap (basePrefix rightFields) r}

theorem ofNative_thenMap (one : SignatureNativeFieldCubes.Trace leftFields middleFields left shared incoming)
    (two : SignatureNativeFieldCubes.Trace middleFields rightFields shared right outgoing) :
    SignatureNativeFieldTraceExtension.Trace.ofNative positiveRule (one.thenMap two) =
      (SignatureNativeFieldTraceExtension.Trace.ofNative positiveRule one).thenMap positiveComposition
        (SignatureNativeFieldTraceExtension.Trace.ofNative positiveRule two) := by
  induction one generalizing last with
  | empty left shared initial =>
    cases two with
    | empty => rfl
  | extend firstStep firstTail induction =>
    cases two with
    | extend nextStep nextTail =>
      let head := Step.native (rule := positiveRule) (firstStep.thenMap nextStep)
      let align := (firstStep.nextEnvironment_thenMap nextStep).symm
      have tail := (SignatureNativeFieldTraceExtension.Trace.ofNative_transport (rule := positiveRule)
        align (firstTail.thenMap nextTail)).trans
          (congrArg (fun comparison => (align ▸ comparison)) (induction nextTail))
      exact congrArg (SignatureNativeFieldTraceExtension.Trace.extend head) tail

end NativeInclusion

end
end NatCubical.Glue.Sections.SignatureNativePositiveFieldTraces
