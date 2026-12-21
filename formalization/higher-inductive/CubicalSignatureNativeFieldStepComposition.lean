import CubicalSignatureNativeFieldAnchorComposition
import CubicalSignatureDecodedFieldCubeComposition
import CubicalSignatureCodeIdentityMapComposition

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDecodedFields (Field)
open SignatureNativeAlgebraFieldMaps (CodeEntry samplePoint sampleLine identityAt)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureDecodedFieldCubes (PointPreserves LinePreserves)

universe u

noncomputable section

variable {X Y Z : Context.{u}} {first middle last : Scope.{u}} {rank : Nat}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
  {move : Map X Y} {after : Map Y Z} {sourceHost middleHost targetHost : Host.{u}}

section CodeIdentity

variable {firstLow firstHigh : Term first.total russellUniverse.{u}}
  {middleLow middleHigh : Term middle.total russellUniverse.{u}}
  {lastLow lastHigh : Term last.total russellUniverse.{u}}
  {source : Graph (.codeIdentity firstLow firstHigh) p}
  {shared : Graph (.codeIdentity middleLow middleHigh) q}
  {target : Graph (.codeIdentity lastLow lastHigh) r}
  {incoming : Environment p q move rank} {outgoing : Environment q r after rank} {lower upper : Nat}
  (firstMap : CodeComparison (sourceHost := sourceHost) (targetHost := middleHost) incoming source shared lower upper)
  (nextMap : CodeComparison (sourceHost := middleHost) (targetHost := targetHost) outgoing shared target lower upper)

/-- Use the same actual intermediate code identity and compose whole relative squares.
The two signed maps are the composites at the original lexical variables. -/
def CodeComparison.thenMap :
    CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) (incoming.thenMap outgoing middleHost) source target lower upper where
  low := firstMap.low.thenMap nextMap.low middleHost
  high := firstMap.high.thenMap nextMap.high middleHost
  lowFound := incoming.thenMap_at outgoing middleHost firstMap.lowFound nextMap.lowFound
  highFound := incoming.thenMap_at outgoing middleHost firstMap.highFound nextMap.highFound
  sourceLow := firstMap.sourceLow
  targetLow := nextMap.targetLow
  sourceHigh := firstMap.sourceHigh
  targetHigh := nextMap.targetHigh
  square := SignatureCodeIdentityMapCubes.compose firstMap.square nextMap.square
  atLow := by
    exact (congrArg (fun cube => SignatureAlgebraMapCubes.thenMap cube nextMap.square.lower) firstMap.atLow).trans
      ((congrArg (SignatureAlgebraMapCubes.thenMap (readMap firstMap.low firstMap.sourceLow firstMap.targetLow)) nextMap.atLow).trans
        (readMap_thenMap firstMap.low nextMap.low middleHost firstMap.sourceLow firstMap.targetLow nextMap.targetLow).symm)
  atHigh := by
    exact (congrArg (fun cube => SignatureAlgebraMapCubes.thenMap cube nextMap.square.upper) firstMap.atHigh).trans
      ((congrArg (SignatureAlgebraMapCubes.thenMap (readMap firstMap.high firstMap.sourceHigh firstMap.targetHigh)) nextMap.atHigh).trans
        (readMap_thenMap firstMap.high nextMap.high middleHost firstMap.sourceHigh firstMap.targetHigh nextMap.targetHigh).symm)

end CodeIdentity

section MemberIdentity

variable {index : Nat} {low high : RawTerm}
  {firstCode : Term first.total russellUniverse.{u}} {middleCode : Term middle.total russellUniverse.{u}}
  {lastCode : Term last.total russellUniverse.{u}}
  {source : Field firstCode p} {shared : Field middleCode q} {target : Field lastCode r}

private theorem memberThen
    (before : Anchor p q move rank index) (next : Anchor q r after rank index)
    (sourceRead : RawTerm.code sourceHost first (.memberIdentity (.variable index) low high) = some firstCode)
    (middleRead : RawTerm.code middleHost middle (.memberIdentity (.variable index) low high) = some middleCode)
    (targetRead : RawTerm.code targetHost last (.memberIdentity (.variable index) low high) = some lastCode)
    (firstLaw : LinePreserves (before.atCodes rfl rfl) move
      (sampleLine sourceRead before.names.first source) (sampleLine middleRead before.names.next shared))
    (nextLaw : LinePreserves (next.atCodes rfl rfl) after
      (sampleLine middleRead next.names.first shared) (sampleLine targetRead next.names.next target)) :
    LinePreserves ((before.thenMap next middleHost).atCodes rfl rfl) (move.thenMap after)
      (sampleLine sourceRead before.names.first source) (sampleLine targetRead next.names.next target) := by
  have entry := before.middleEntry next middleHost
  rcases before with ⟨⟨firstEntry, middleEntry, firstName, middleName, firstNamed, middleNamed⟩, firstCube⟩
  rcases next with ⟨⟨nextEntry, lastEntry, nextName, lastName, nextNamed, lastNamed⟩, nextCube⟩
  change middleEntry = nextEntry at entry
  cases entry
  let a : Anchor p q move rank index := ⟨⟨firstEntry, middleEntry, firstName, middleName, firstNamed, middleNamed⟩, firstCube⟩
  let b : Anchor q r after rank index := ⟨⟨middleEntry, lastEntry, nextName, lastName, nextNamed, lastNamed⟩, nextCube⟩
  let firstLine := sampleLine sourceRead firstEntry source
  let middleLine := sampleLine middleRead middleEntry shared
  let lastLine := sampleLine targetRead lastEntry target
  intro d point
  have agreement := a.atCodes_thenMap b middleHost rfl rfl rfl rfl
  have output := LinePreserves.thenMap (before := a.atCodes rfl rfl) (after := b.atCodes rfl rfl)
    (source := firstLine) (selected := middleLine) (target := lastLine)
    (fun probe => firstLaw probe) (fun probe => nextLaw probe) point
  exact (congrArg (fun cube => (SignatureDecodedFieldCubes.lineImage cube firstLine).line.value point) agreement).trans output

end MemberIdentity

section Steps

variable {incoming : Environment p q move rank} {outgoing : Environment q r after rank}
  {written : RawType} {l : TypeForm first.total} {m : TypeForm middle.total} {n : TypeForm last.total}
  {source : Graph l p} {shared : Graph m q} {target : Graph n r}
  (firstMap : Step (sourceHost := sourceHost) (targetHost := middleHost) incoming written source shared)
  (nextMap : Step (sourceHost := middleHost) (targetHost := targetHost) outgoing written shared target)

/-- Compose actual checked field comparisons. Both input comparisons use the identical
    middle model graph; the lexical state is composed at its actual shared ordinal. -/
def Step.thenMap :
    Step (sourceHost := sourceHost) (targetHost := targetHost) (incoming.thenMap outgoing middleHost) written source target := by
  cases firstMap with
  | «universe» map =>
    cases nextMap with
    | «universe» next => exact .universe (SignatureAlgebraMapCubes.thenMap map next)
  | @point index firstCode middleCode source shared anchor firstFound sourceRead middleRead firstLaw =>
    cases nextMap with
    | @point _ _ lastCode _ target nextAnchor nextFound _ targetRead nextLaw =>
      refine .point (anchor.thenMap nextAnchor middleHost)
        (incoming.thenMap_at outgoing middleHost firstFound nextFound) sourceRead targetRead ?_
      intro d point
      have exactCube := readMap_thenMap anchor nextAnchor middleHost sourceRead middleRead targetRead
      have actual := PointPreserves.thenMap (before := readMap anchor sourceRead middleRead)
        (after := readMap nextAnchor middleRead targetRead) (source := samplePoint source)
        (selected := samplePoint shared) (target := samplePoint target) (fun probe => firstLaw probe) (fun probe => nextLaw probe) point
      exact (congrArg (fun cube => (SignatureDecodedFieldCubes.pointImage cube (samplePoint source)).value.apply point)
        exactCube).trans actual
  | @identity index low high firstCode middleCode source shared anchor firstFound sourceRead middleRead firstLaw =>
    cases nextMap with
    | @identity _ _ _ _ lastCode _ target nextAnchor nextFound _ targetRead nextLaw =>
      exact .identity (anchor.thenMap nextAnchor middleHost)
        (incoming.thenMap_at outgoing middleHost firstFound nextFound) sourceRead targetRead
        (fun point => memberThen anchor nextAnchor sourceRead middleRead targetRead
          (source := source) (shared := shared) (target := target) (fun probe => firstLaw probe) (fun probe => nextLaw probe) point)
  | codeIdentity comparison =>
    cases nextMap with
    | codeIdentity next => exact .codeIdentity (comparison.thenMap next)

theorem Step.nextEnvironment_thenMap :
    (firstMap.thenMap nextMap).nextEnvironment = firstMap.nextEnvironment.thenMap nextMap.nextEnvironment middleHost := by
  refine Eq.trans ?_ (incoming.thenMap_extend outgoing middleHost source shared target firstMap.introduced nextMap.introduced).symm
  cases firstMap <;> cases nextMap <;> rfl

end Steps

end
end NatCubical.Glue.Sections.SignatureNativeFieldCubes
