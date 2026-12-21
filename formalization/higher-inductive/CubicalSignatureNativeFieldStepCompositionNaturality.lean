import CubicalSignatureNativeFieldStepComposition
import CubicalSignatureNativeFieldCubeLaws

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

variable {X Y Z : Context.{u}} {first middle last : Scope.{u}} {rank : Nat}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
  {move : Map X Y} {after : Map Y Z} {sourceHost middleHost targetHost : Host.{u}}
  {incoming : Environment p q move rank} {outgoing : Environment q r after rank}
  {written : RawType} {l : TypeForm first.total} {m : TypeForm middle.total} {n : TypeForm last.total}
  {source : Graph l p} {shared : Graph m q} {target : Graph n r}

namespace Step

section Decoded

variable {index : Nat} {original : Term first.total russellUniverse.{u}} {final : Term last.total russellUniverse.{u}}
  {source : Field original p} {target : Field final r}
  {degree : Nat} {a b : Environment p r (move.thenMap after) degree}

/-- At a fixed decoded point, the environment determines the selected anchor. -/
private theorem point_steps_congr
    (one : Step (sourceHost := sourceHost) (targetHost := targetHost) a (.decode (.variable index)) source target)
    (two : Step (sourceHost := sourceHost) (targetHost := targetHost) b (.decode (.variable index)) source target)
    (environments : a = b) : HEq one two := by
  cases one with
  | point anchor found left right law =>
    cases two with
    | point other otherFound _ _ otherLaw =>
      exact point_congr (source := source) (target := target) left right found otherFound law otherLaw environments

/-- The analogous fact for a fixed decoded member identity uses its whole
    path law, which is a proposition once the selected anchor is aligned. -/
private theorem identity_steps_congr {low high : RawTerm}
    (one : Step (sourceHost := sourceHost) (targetHost := targetHost) a
      (.decode (.memberIdentity (.variable index) low high)) source target)
    (two : Step (sourceHost := sourceHost) (targetHost := targetHost) b
      (.decode (.memberIdentity (.variable index) low high)) source target)
    (environments : a = b) : HEq one two := by
  cases one with
  | identity anchor found left right law =>
    cases two with
    | identity other otherFound _ _ otherLaw =>
      exact identity_congr (source := source) (target := target) left right found otherFound law otherLaw environments

end Decoded

/-- Exterior substitution commutes with the actual native step composition.
    The two types are indexed by the canonically equal composed environments. -/
theorem thenMap_restrict
    (firstMap : Step (sourceHost := sourceHost) (targetHost := middleHost) incoming written source shared)
    (nextMap : Step (sourceHost := middleHost) (targetHost := targetHost) outgoing written shared target)
    {degree : Nat} (sub : CubeSub rank degree) :
    HEq ((firstMap.thenMap nextMap).restrict sub) ((firstMap.restrict sub).thenMap (nextMap.restrict sub)) := by
  have environments := incoming.thenMap_restrict outgoing middleHost sub
  cases firstMap with
  | «universe» before =>
    cases nextMap with
    | «universe» next => exact universe_congr environments (SignatureAlgebraMapCubes.thenMap_restrict before next sub)
  | @point index firstCode middleCode source shared anchor firstFound sourceRead middleRead firstLaw =>
    cases nextMap with
    | @point _ _ lastCode _ target nextAnchor nextFound _ targetRead nextLaw =>
      exact point_steps_congr _ _ environments
  | @identity index low high firstCode middleCode source shared anchor firstFound sourceRead middleRead firstLaw =>
    cases nextMap with
    | @identity _ _ _ _ lastCode _ target nextAnchor nextFound _ targetRead nextLaw =>
      exact identity_steps_congr _ _ environments
  | codeIdentity before =>
    cases nextMap with
    | codeIdentity next =>
      exact code_congr environments (SignatureCodeIdentityMapCubes.compose_restrict before.square next.square sub)

end Step

end NatCubical.Glue.Sections.SignatureNativeFieldCubes
