import CubicalSignatureNativePositiveFieldTraces
import CubicalSignatureNativeFieldStepAssociativity

namespace NatCubical.Glue.Sections.SignatureNativePositiveFieldTraces

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDecodedFields (Decoded)
open SignatureNativeFieldAnchors (Environment)
open SignatureNativeFieldTraceExtension (Step)

universe u

noncomputable section

variable {X Y Z W : Context.{u}} {first middle last final : Scope.{u}} {rank : Nat}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total} {s : Map W final.total}
  {move : Map X Y} {after : Map Y Z} {finish : Map Z W}
  {sourceHost middleHost lastHost targetHost : Host.{u}}
  {incoming : Environment p q move rank} {outgoing : Environment q r after rank}
  {following : Environment r s finish rank}

set_option hygiene false in
local notation "LeftEnv" => (incoming.thenMap outgoing middleHost).thenMap following lastHost
set_option hygiene false in
local notation "RightEnv" => incoming.thenMap (outgoing.thenMap following lastHost) middleHost
set_option hygiene false in
local notation "wide" => (CubeSub.weaken : CubeSub rank (rank+1))

theorem associativityEnvironment_close (environment : Environment p s ((move.thenMap after).thenMap finish) rank)
    (side : Bool) : (environment.restrict wide).restrict (CubeSub.close side) = environment :=
  (environment.restrict_compose wide (CubeSub.close side)).trans environment.restrict_id

theorem associativityEnvironment_restrict {degree : Nat} (sub : CubeSub rank degree) :
    ((LeftEnv).restrict wide).restrict sub.lift =
      (((incoming.restrict sub).thenMap (outgoing.restrict sub) middleHost).thenMap
        (following.restrict sub) lastHost).restrict CubeSub.weaken := by
  have same : (LeftEnv).restrict sub =
      ((incoming.restrict sub).thenMap (outgoing.restrict sub) middleHost).thenMap (following.restrict sub) lastHost :=
    ((incoming.thenMap outgoing middleHost).thenMap_restrict following lastHost sub).trans
      (congrArg (fun first => first.thenMap (following.restrict sub) lastHost)
        (incoming.thenMap_restrict outgoing middleHost sub))
  exact ((LeftEnv).restrict_compose wide sub.lift).trans
    ((congrArg (LeftEnv).restrict (weaken_lift sub)).trans
      (((LeftEnv).restrict_compose sub CubeSub.weaken).symm.trans
        (congrArg (fun environment => environment.restrict (CubeSub.weaken : CubeSub degree (degree+1))) same)))

section Product

variable {A : Term first.total russellUniverse.{u}} {B : Term final.total russellUniverse.{u}}
  {C : Term (Decoded A).total russellUniverse.{u}} {D : Term (Decoded B).total russellUniverse.{u}}
  {source : Graph (.inductiveProduct A (.decoded C)) p} {target : Graph (.inductiveProduct B (.decoded D)) s}
  {index : Nat} {bodyRaw : RawTerm} {d : Nat} {env env' : Environment p s ((move.thenMap after).thenMap finish) d}
  {old : SignatureNativePositiveFieldStep.Step (sourceHost := sourceHost) (targetHost := targetHost) env index bodyRaw source target}
  {new : SignatureNativePositiveFieldStep.Step (sourceHost := sourceHost) (targetHost := targetHost) env' index bodyRaw source target}

private theorem productStep_congr (same : env = env') (steps : HEq old new) :
    HEq (Step.additional (rule := positiveRule) (Positive.product old))
      (Step.additional (rule := positiveRule) (Positive.product new)) := by
  cases same
  cases steps
  rfl

variable (product : SignatureNativePositiveFieldStep.Step (sourceHost := sourceHost) (targetHost := targetHost)
    (LeftEnv) index bodyRaw source target)

private theorem product_weaken_close (side : Bool) :
    HEq ((product.restrict wide).restrict (CubeSub.close side)) product :=
  (product.restrict_compose wide (CubeSub.close side)).trans product.restrict_id

end Product

section Steps

variable {written : RawType} {a : TypeForm first.total} {b : TypeForm middle.total}
  {c : TypeForm last.total} {d : TypeForm final.total}
  {source : Graph a p} {shared : Graph b q} {later : Graph c r} {target : Graph d s}
  (one : Step positiveRule (sourceHost := sourceHost) (targetHost := middleHost) incoming written source shared)
  (two : Step positiveRule (sourceHost := middleHost) (targetHost := lastHost) outgoing written shared later)
  (three : Step positiveRule (sourceHost := lastHost) (targetHost := targetHost) following written later target)

set_option hygiene false in
local notation "LeftStep" => thenStep (thenStep one two) three
set_option hygiene false in
local notation "RightStep" => thenStep one (thenStep two three)

/-- The code-identity rule keeps its genuine relative associator. For a positive product the
    map of dependent values is strictly associative at each transported argument. -/
def associativityStep : Step positiveRule (sourceHost := sourceHost) (targetHost := targetHost)
    ((LeftEnv).restrict wide) written source target := by
  cases one with
  | native before =>
    cases two with
    | native next =>
      cases three with
      | native final => exact .native (before.associativity next final)
      | additional rule => cases rule; cases before
    | additional rule => cases rule; cases before
  | additional rule =>
    cases rule with
    | product before =>
      cases two with
      | native next => cases next
      | additional rule =>
        cases rule with
        | product next =>
          cases three with
          | native final => cases final
          | additional rule =>
            cases rule with
            | product final => exact .additional (.product (((before.thenMap next).thenMap final).restrict wide))

theorem associativityStep_nextEnvironment :
    (associativityStep one two three).nextEnvironment = (LeftStep).nextEnvironment.restrict wide := by
  cases one with
  | native before =>
    cases two with
    | native next =>
      cases three with
      | native final => exact before.associativity_nextEnvironment next final
      | additional rule => cases rule; cases before
    | additional rule => cases rule; cases before
  | additional rule =>
    cases rule with
    | product before =>
      cases two with
      | native next => cases next
      | additional rule =>
        cases rule with
        | product next =>
          cases three with
          | native final => cases final
          | additional rule =>
            cases rule with
            | product final => exact ((before.thenMap next).thenMap final).nextEnvironment_restrict wide

theorem associativityStep_left :
    HEq ((associativityStep one two three).restrict positiveCubical (CubeSub.close false : CubeSub (rank+1) rank)) (LeftStep) := by
  have same := associativityEnvironment_close (LeftEnv) false
  cases one with
  | native before =>
    cases two with
    | native next =>
      cases three with
      | native final => exact Step.native_congr same (before.associativity_left next final)
      | additional rule => cases rule; cases before
    | additional rule => cases rule; cases before
  | additional rule =>
    cases rule with
    | product before =>
      cases two with
      | native next => cases next
      | additional rule =>
        cases rule with
        | product next =>
          cases three with
          | native final => cases final
          | additional rule =>
            cases rule with
            | product final => exact productStep_congr same (product_weaken_close ((before.thenMap next).thenMap final) false)

theorem associativityStep_right :
    HEq ((associativityStep one two three).restrict positiveCubical (CubeSub.close true : CubeSub (rank+1) rank)) (RightStep) := by
  have same := (associativityEnvironment_close (LeftEnv) true).trans
    (incoming.thenMap_assoc outgoing middleHost following lastHost)
  cases one with
  | native before =>
    cases two with
    | native next =>
      cases three with
      | native final => exact Step.native_congr same (before.associativity_right next final)
      | additional rule => cases rule; cases before
    | additional rule => cases rule; cases before
  | additional rule =>
    cases rule with
    | product before =>
      cases two with
      | native next => cases next
      | additional rule =>
        cases rule with
        | product next =>
          cases three with
          | native final => cases final
          | additional rule =>
            cases rule with
            | product final =>
              exact productStep_congr same ((product_weaken_close ((before.thenMap next).thenMap final) true).trans
                (before.thenMap_assoc next final))

theorem associativityStep_restrict {degree : Nat} (sub : CubeSub rank degree) :
    HEq ((associativityStep one two three).restrict positiveCubical sub.lift)
      (associativityStep (one.restrict positiveCubical sub) (two.restrict positiveCubical sub)
        (three.restrict positiveCubical sub)) := by
  have same := associativityEnvironment_restrict
    (incoming := incoming) (outgoing := outgoing) (following := following) (middleHost := middleHost) (lastHost := lastHost) sub
  cases one with
  | native before =>
    cases two with
    | native next =>
      cases three with
      | native final => exact Step.native_congr same (before.associativity_restrict next final sub)
      | additional rule => cases rule; cases before
    | additional rule => cases rule; cases before
  | additional rule =>
    cases rule with
    | product before =>
      cases two with
      | native next => cases next
      | additional rule =>
        cases rule with
        | product next =>
          cases three with
          | native final => cases final
          | additional rule =>
            cases rule with
            | product final =>
              let left := (before.thenMap next).thenMap final
              let right := ((before.restrict sub).thenMap (next.restrict sub)).thenMap (final.restrict sub)
              apply productStep_congr same
              apply ((left.restrict wide).restrict sub.lift).congr (right.restrict CubeSub.weaken) same
              apply Map.equal_of_apply_eq
              intro rankAt point
              have clocks := (cubeMap_compose wide sub.lift).symm.trans
                ((congrArg cubeMap (weaken_lift sub)).trans (cubeMap_compose sub CubeSub.weaken))
              exact congrArg (fun clock => left.bodyMap.value.apply (point.1, clock))
                (congrArg (fun map => map.apply point.2) clocks)

end Steps

end
end NatCubical.Glue.Sections.SignatureNativePositiveFieldTraces
