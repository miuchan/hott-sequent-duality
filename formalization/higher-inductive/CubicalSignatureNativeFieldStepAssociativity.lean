import CubicalSignatureNativeFieldStepComposition
import CubicalSignatureNativeFieldCubeLaws
import CubicalSignatureCodeIdentityMapAssociativity

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDecodedFields (Field)
open SignatureNativeFieldAnchors (Environment)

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

section CodeIdentity

variable {firstLow firstHigh : Term first.total russellUniverse.{u}}
  {middleLow middleHigh : Term middle.total russellUniverse.{u}}
  {lastLow lastHigh : Term last.total russellUniverse.{u}}
  {finalLow finalHigh : Term final.total russellUniverse.{u}}
  {source : Graph (.codeIdentity firstLow firstHigh) p}
  {shared : Graph (.codeIdentity middleLow middleHigh) q}
  {later : Graph (.codeIdentity lastLow lastHigh) r}
  {target : Graph (.codeIdentity finalLow finalHigh) s}
  {lower upper : Nat}
  (firstMap : CodeComparison (sourceHost := sourceHost) (targetHost := middleHost) incoming source shared lower upper)
  (nextMap : CodeComparison (sourceHost := middleHost) (targetHost := lastHost) outgoing shared later lower upper)
  (finalMap : CodeComparison (sourceHost := lastHost) (targetHost := targetHost) following later target lower upper)

/-- Both endpoint maps are the weakened original composite anchors.
Only the whole code-identity comparison uses the Kan associator. -/
def CodeComparison.associativity :
    CodeComparison (sourceHost := sourceHost) (targetHost := targetHost)
      ((LeftEnv).restrict wide) source target lower upper :=
  let frame := ((firstMap.thenMap nextMap).thenMap finalMap).restrict wide
  { frame with
    square := SignatureCodeIdentityMapCubes.associativity firstMap.square nextMap.square finalMap.square
    atLow := frame.atLow
    atHigh := frame.atHigh }

theorem CodeComparison.associativity_left :
    ((firstMap.associativity nextMap finalMap).restrict (CubeSub.close false : CubeSub (rank+1) rank)).square =
      ((firstMap.thenMap nextMap).thenMap finalMap).square :=
  SignatureCodeIdentityMapCubes.associativity_left firstMap.square nextMap.square finalMap.square

theorem CodeComparison.associativity_right :
    ((firstMap.associativity nextMap finalMap).restrict (CubeSub.close true : CubeSub (rank+1) rank)).square =
      (firstMap.thenMap (nextMap.thenMap finalMap)).square :=
  SignatureCodeIdentityMapCubes.associativity_right firstMap.square nextMap.square finalMap.square

end CodeIdentity

section Congruences

variable {e e' : Environment p s ((move.thenMap after).thenMap finish) rank}
  {i : Nat} {code : Term first.total russellUniverse.{u}} {newCode : Term final.total russellUniverse.{u}}
  {source : Field code p} {target : Field newCode s}

private theorem pointSteps
    (a : Step (sourceHost := sourceHost) (targetHost := targetHost) e (.decode (.variable i)) source target)
    (b : Step (sourceHost := sourceHost) (targetHost := targetHost) e' (.decode (.variable i)) source target)
    (same : e = e') : HEq a b := by
  cases a with
  | point anchor found left right law =>
    cases b with
    | point other otherFound _ _ otherLaw =>
      exact Step.point_congr (source := source) (target := target) left right found otherFound law otherLaw same

private theorem identitySteps {low high : RawTerm}
    (a : Step (sourceHost := sourceHost) (targetHost := targetHost) e
      (.decode (.memberIdentity (.variable i) low high)) source target)
    (b : Step (sourceHost := sourceHost) (targetHost := targetHost) e'
      (.decode (.memberIdentity (.variable i) low high)) source target)
    (same : e = e') : HEq a b := by
  cases a with
  | identity anchor found left right law =>
    cases b with
    | identity other otherFound _ _ otherLaw =>
      exact Step.identity_congr (source := source) (target := target) left right found otherFound law otherLaw same

end Congruences

section Steps

variable {written : RawType}
  {l : TypeForm first.total} {m : TypeForm middle.total} {n : TypeForm last.total} {f : TypeForm final.total}
  {source : Graph l p} {shared : Graph m q} {later : Graph n r} {target : Graph f s}
  (firstMap : Step (sourceHost := sourceHost) (targetHost := middleHost) incoming written source shared)
  (nextMap : Step (sourceHost := middleHost) (targetHost := lastHost) outgoing written shared later)
  (finalMap : Step (sourceHost := lastHost) (targetHost := targetHost) following written later target)

set_option hygiene false in
local notation "LeftStep" => (firstMap.thenMap nextMap).thenMap finalMap
set_option hygiene false in
local notation "RightStep" => firstMap.thenMap (nextMap.thenMap finalMap)

/-- Rebracket three checked field maps through the same intermediate graphs.
Ordinary and member-identity fields keep their literal weakened names. -/
def Step.associativity :
    Step (sourceHost := sourceHost) (targetHost := targetHost) ((LeftEnv).restrict wide)
      written source target := by
  let weakened := (LeftStep).restrict wide
  cases firstMap with
  | «universe» _ => exact weakened
  | point _ _ _ _ _ => exact weakened
  | identity _ _ _ _ _ => exact weakened
  | codeIdentity a =>
    cases nextMap with
    | codeIdentity b =>
      cases finalMap with
      | codeIdentity c => exact .codeIdentity (a.associativity b c)

/-- The associator introduces precisely the weakened anchors of the
left-associated field comparison. -/
theorem Step.associativity_nextEnvironment :
    (firstMap.associativity nextMap finalMap).nextEnvironment = (LeftStep).nextEnvironment.restrict wide := by
  have introduced : (firstMap.associativity nextMap finalMap).introduced =
      (LeftStep).introduced.map (fun anchor => anchor.restrict wide) := by
    cases firstMap <;> cases nextMap <;> cases finalMap <;> rfl
  exact (congrArg ((LeftEnv).restrict wide |>.extend source target) introduced).trans
    ((LeftEnv).restrict_extend source target (LeftStep).introduced wide).symm

private theorem env_weaken_face (environment : Environment p s ((move.thenMap after).thenMap finish) rank)
    (side : Bool) : (environment.restrict wide).restrict (CubeSub.close side) = environment :=
  (environment.restrict_compose wide (CubeSub.close side)).trans
    ((congrArg environment.restrict (weaken_close rank side)).trans environment.restrict_id)

private theorem step_weaken_face {environment : Environment p s ((move.thenMap after).thenMap finish) rank}
    (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target)
    (side : Bool) : HEq ((step.restrict wide).restrict (CubeSub.close side)) step := by
  have same := step.restrict_compose wide (CubeSub.close side)
  rw [weaken_close] at same
  exact same.trans step.restrict_id

theorem Step.associativity_left :
    HEq ((firstMap.associativity nextMap finalMap).restrict (CubeSub.close false : CubeSub (rank+1) rank))
      (LeftStep) := by
  have environment := env_weaken_face (LeftEnv) false
  cases firstMap <;> cases nextMap <;> cases finalMap
  all_goals simp only [Step.associativity]
  all_goals first | exact step_weaken_face _ false | exact Step.code_congr environment (CodeComparison.associativity_left _ _ _)

theorem Step.associativity_right :
    HEq ((firstMap.associativity nextMap finalMap).restrict (CubeSub.close true : CubeSub (rank+1) rank))
      (RightStep) := by
  have same : (LeftEnv) = (RightEnv) := incoming.thenMap_assoc outgoing middleHost following lastHost
  have environment := (env_weaken_face (LeftEnv) true).trans same
  cases firstMap <;> cases nextMap <;> cases finalMap
  all_goals simp only [Step.associativity]
  · exact (step_weaken_face _ true).trans (Step.universe_congr same (FamilyMap.equal_of_value_eq fun _ => rfl))
  · exact (step_weaken_face _ true).trans (pointSteps _ _ same)
  · exact (step_weaken_face _ true).trans (identitySteps _ _ same)
  · exact Step.code_congr environment (CodeComparison.associativity_right _ _ _)


section Exterior

variable {degree : Nat} (sub : CubeSub rank degree)

include sub in
private theorem associativity_env_restrict :
    ((LeftEnv).restrict wide).restrict sub.lift =
      (((incoming.restrict sub).thenMap (outgoing.restrict sub) middleHost).thenMap
        (following.restrict sub) lastHost).restrict CubeSub.weaken := by
  have source : (LeftEnv).restrict sub =
      ((incoming.restrict sub).thenMap (outgoing.restrict sub) middleHost).thenMap (following.restrict sub) lastHost :=
    ((incoming.thenMap outgoing middleHost).thenMap_restrict following lastHost sub).trans
      (congrArg (fun initial => initial.thenMap (following.restrict sub) lastHost)
        (incoming.thenMap_restrict outgoing middleHost sub))
  exact ((LeftEnv).restrict_compose wide sub.lift).trans
    ((congrArg (LeftEnv).restrict (weaken_lift sub)).trans
      (((LeftEnv).restrict_compose sub CubeSub.weaken).symm.trans
        (congrArg (fun environment => environment.restrict (CubeSub.weaken : CubeSub degree (degree+1))) source)))

open SignatureNativeAlgebraMaps (UniverseField)
open SignatureAlgebraMapCubes (At)

private theorem cube_weaken_sub {L R : UniverseField.{u}} {map : Map L.base R.base}
    (cube : At (source := L) (target := R) map rank) :
    SignatureAlgebraMapCubes.restrict (SignatureAlgebraMapCubes.restrict cube wide) sub.lift =
      SignatureAlgebraMapCubes.restrict (SignatureAlgebraMapCubes.restrict cube sub) CubeSub.weaken :=
  (SignatureAlgebraMapCubes.restrict_compose cube wide sub.lift).trans
    ((congrArg (SignatureAlgebraMapCubes.restrict cube) (weaken_lift sub)).trans
      (SignatureAlgebraMapCubes.restrict_compose cube sub CubeSub.weaken).symm)

/-- Exterior substitution does not change the original rebracketing
cube. The comparison dimension remains the newest exterior axis. -/
theorem Step.associativity_restrict :
    HEq ((firstMap.associativity nextMap finalMap).restrict sub.lift)
      ((firstMap.restrict sub).associativity (nextMap.restrict sub) (finalMap.restrict sub)) := by
  have environment := associativity_env_restrict
    (incoming := incoming) (outgoing := outgoing) (following := following) (middleHost := middleHost) (lastHost := lastHost) sub
  cases firstMap <;> cases nextMap <;> cases finalMap
  all_goals simp only [Step.associativity, Step.restrict]
  · exact Step.universe_congr environment (cube_weaken_sub sub _)
  · exact pointSteps _ _ environment
  · exact identitySteps _ _ environment
  · exact Step.code_congr environment (SignatureCodeIdentityMapCubes.associativity_restrict _ _ _ sub)

end Exterior
end Steps

end

end NatCubical.Glue.Sections.SignatureNativeFieldCubes
