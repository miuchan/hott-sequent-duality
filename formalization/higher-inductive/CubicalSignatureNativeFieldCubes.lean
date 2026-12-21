import CubicalSignatureNativeFieldAnchors
import CubicalSignatureDecodedFieldCubes
import CubicalSignatureCodeIdentityMapCubes

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeName)
open SignatureKaposiKovacsDecodedFields (Field)
open SignatureNativeAlgebraFieldMaps (samplePoint sampleLine identityAt)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureAlgebraMapCubes (At)
open SignatureDecodedFieldCubes (PointPreserves LinePreserves pointPreserves_restrict linePreserves_restrict)
open SignatureMixedDependentChoices (OverMap split)

universe u

noncomputable section

variable {X Y : Context.{u}} {first next : Scope.{u}} {rank : Nat}
  {parameter : Map X first.total} {targetParameter : Map Y next.total} {change : Map X Y}
  {sourceHost targetHost : Host.{u}}

def readMap {index : Nat} (anchor : Anchor parameter targetParameter change rank index)
    {code : Term first.total russellUniverse.{u}} {targetCode : Term next.total russellUniverse.{u}}
    (left : RawTerm.code sourceHost first (.variable index) = some code)
    (right : RawTerm.code targetHost next (.variable index) = some targetCode) :
    At (source := ⟨X, parameter.thenMap code.name⟩) (target := ⟨Y, targetParameter.thenMap targetCode.name⟩) change rank :=
  anchor.atCodes (Option.some.inj (left.symm.trans (anchor.names.first.read sourceHost)))
    (Option.some.inj (right.symm.trans (anchor.names.next.read targetHost)))

theorem readMap_restrict {index degree : Nat} (anchor : Anchor parameter targetParameter change rank index)
    {code : Term first.total russellUniverse.{u}} {targetCode : Term next.total russellUniverse.{u}}
    (left : RawTerm.code sourceHost first (.variable index) = some code)
    (right : RawTerm.code targetHost next (.variable index) = some targetCode)
    (sub : CubeSub rank degree) :
    SignatureAlgebraMapCubes.restrict (readMap anchor left right) sub = readMap (anchor.restrict sub) left right :=
  anchor.atCodes_restrict _ _ sub

theorem point_restrict {index degree : Nat} (anchor : Anchor parameter targetParameter change rank index)
    {code : Term first.total russellUniverse.{u}} {targetCode : Term next.total russellUniverse.{u}}
    {source : Field code parameter} {target : Field targetCode targetParameter}
    (left : RawTerm.code sourceHost first (.variable index) = some code)
    (right : RawTerm.code targetHost next (.variable index) = some targetCode)
    (preserves : PointPreserves (readMap anchor left right) change (samplePoint source) (samplePoint target))
    (sub : CubeSub rank degree) :
    PointPreserves (readMap (anchor.restrict sub) left right) change (samplePoint source) (samplePoint target) := by
  rw [← readMap_restrict anchor left right sub]
  intro d point
  exact pointPreserves_restrict (readMap anchor left right) change sub
    (source := samplePoint source) (target := samplePoint target) (fun probe => preserves probe) point

theorem identity_restrict {index degree : Nat} {low high : RawTerm}
    (anchor : Anchor parameter targetParameter change rank index)
    {code : Term first.total russellUniverse.{u}} {targetCode : Term next.total russellUniverse.{u}}
    {source : Field code parameter} {target : Field targetCode targetParameter}
    (left : RawTerm.code sourceHost first (.memberIdentity (.variable index) low high) = some code)
    (right : RawTerm.code targetHost next (.memberIdentity (.variable index) low high) = some targetCode)
    (preserves : LinePreserves (anchor.atCodes rfl rfl) change
      (sampleLine left anchor.names.first source) (sampleLine right anchor.names.next target))
    (sub : CubeSub rank degree) :
    LinePreserves ((anchor.restrict sub).atCodes rfl rfl) change
      (sampleLine left (anchor.restrict sub).names.first source) (sampleLine right (anchor.restrict sub).names.next target) := by
  let sourceLine := sampleLine left anchor.names.first source
  let targetLine := sampleLine right anchor.names.next target
  intro d point
  have retained := linePreserves_restrict (anchor.atCodes rfl rfl) change sub
    (source := sourceLine) (target := targetLine) (fun probe => preserves probe) point
  exact (congrArg (fun cube => (SignatureDecodedFieldCubes.lineImage cube sourceLine).line.value point)
    (anchor.atCodes_restrict rfl rfl sub)).symm.trans retained

section CodeIdentity

variable (environment : Environment parameter targetParameter change rank)
  {firstLow firstHigh : Term first.total russellUniverse.{u}}
  {nextLow nextHigh : Term next.total russellUniverse.{u}}
  (source : Graph (.codeIdentity firstLow firstHigh) parameter)
  (target : Graph (.codeIdentity nextLow nextHigh) targetParameter) (lower upper : Nat)

/-- A written code identity uses the two actual earlier cube anchors.
The comparison square may have a nonconstant relative coherence. -/
structure CodeComparison where
  low : Anchor parameter targetParameter change rank lower
  high : Anchor parameter targetParameter change rank upper
  lowFound : environment lower = some low
  highFound : environment upper = some high
  sourceLow : RawTerm.code sourceHost first (.variable lower) = some firstLow
  targetLow : RawTerm.code targetHost next (.variable lower) = some nextLow
  sourceHigh : RawTerm.code sourceHost first (.variable upper) = some firstHigh
  targetHigh : RawTerm.code targetHost next (.variable upper) = some nextHigh
  square : SignatureCodeIdentityMapCubes.Square (source := identityAt source) (target := identityAt target) change rank
  atLow : square.lower = readMap low sourceLow targetLow
  atHigh : square.upper = readMap high sourceHigh targetHigh

namespace CodeComparison

variable {environment source target lower upper}
  (comparison : CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) environment source target lower upper)

def restrict {degree : Nat} (sub : CubeSub rank degree) :
    CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) (environment.restrict sub) source target lower upper where
  low := comparison.low.restrict sub
  high := comparison.high.restrict sub
  lowFound := environment.restrict_at comparison.lowFound sub
  highFound := environment.restrict_at comparison.highFound sub
  sourceLow := comparison.sourceLow
  targetLow := comparison.targetLow
  sourceHigh := comparison.sourceHigh
  targetHigh := comparison.targetHigh
  square := SignatureCodeIdentityMapCubes.restrict comparison.square sub
  atLow :=
    (congrArg (fun cube => SignatureAlgebraMapCubes.restrict cube sub) comparison.atLow).trans
      (readMap_restrict comparison.low comparison.sourceLow comparison.targetLow sub)
  atHigh :=
    (congrArg (fun cube => SignatureAlgebraMapCubes.restrict cube sub) comparison.atHigh).trans
      (readMap_restrict comparison.high comparison.sourceHigh comparison.targetHigh sub)

end CodeComparison
end CodeIdentity

section Steps

variable (environment : Environment parameter targetParameter change rank)

/-- Cubical forms of the native declarations read by the decoded-field compiler. -/
inductive Step :
    (written : RawType) → {l : TypeForm first.total} → {r : TypeForm next.total} →
    Graph l parameter → Graph r targetParameter → Type (u+2) where
  | universe {source : Graph .universeType parameter} {target : Graph .universeType targetParameter}
      (fibres : At (source := ⟨X, universeName source⟩) (target := ⟨Y, universeName target⟩) change rank) :
      Step .typeUniverse source target
  | point {index : Nat} {code : Term first.total russellUniverse.{u}} {targetCode : Term next.total russellUniverse.{u}}
      {source : Field code parameter} {target : Field targetCode targetParameter}
      (anchor : Anchor parameter targetParameter change rank index) (found : environment index = some anchor)
      (sourceRead : RawTerm.code sourceHost first (.variable index) = some code)
      (targetRead : RawTerm.code targetHost next (.variable index) = some targetCode)
      (preserves : PointPreserves (readMap anchor sourceRead targetRead) change (samplePoint source) (samplePoint target)) :
      Step (.decode (.variable index)) source target
  | identity {index : Nat} {low high : RawTerm} {code : Term first.total russellUniverse.{u}}
      {targetCode : Term next.total russellUniverse.{u}} {source : Field code parameter} {target : Field targetCode targetParameter}
      (anchor : Anchor parameter targetParameter change rank index) (found : environment index = some anchor)
      (sourceRead : RawTerm.code sourceHost first (.memberIdentity (.variable index) low high) = some code)
      (targetRead : RawTerm.code targetHost next (.memberIdentity (.variable index) low high) = some targetCode)
      (preserves : LinePreserves (anchor.atCodes rfl rfl) change
        (sampleLine sourceRead anchor.names.first source) (sampleLine targetRead anchor.names.next target)) :
      Step (.decode (.memberIdentity (.variable index) low high)) source target
  | codeIdentity {lower upper : Nat} {firstLow firstHigh : Term first.total russellUniverse.{u}}
      {nextLow nextHigh : Term next.total russellUniverse.{u}}
      {source : Graph (.codeIdentity firstLow firstHigh) parameter} {target : Graph (.codeIdentity nextLow nextHigh) targetParameter}
      (comparison : CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) environment source target lower upper) :
      Step (.codeIdentity (.variable lower) (.variable upper)) source target

namespace Step

variable {environment} {written} {l : TypeForm first.total} {r : TypeForm next.total}
  {source : Graph l parameter} {target : Graph r targetParameter}
  (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target)

def introduced :
    Option (Anchor (first := first.bind l) (next := next.bind r) source.lift target.lift change rank 0) := by
  cases step with
  | @«universe» left right fibres => exact some (Anchor.fresh left right fibres)
  | point | identity | codeIdentity => exact none

def nextEnvironment : Environment (first := first.bind l) (next := next.bind r) source.lift target.lift change rank :=
  environment.extend source target step.introduced

def restrict {degree : Nat} (sub : CubeSub rank degree) :
    Step (sourceHost := sourceHost) (targetHost := targetHost) (environment.restrict sub) written source target := by
  cases step with
  | «universe» fibres => exact .universe (SignatureAlgebraMapCubes.restrict fibres sub)
  | @point index code targetCode field targetField anchor found left right preserves =>
    exact .point (anchor.restrict sub) (environment.restrict_at found sub) left right
      (fun point => point_restrict anchor left right (source := field) (target := targetField)
        (fun probe => preserves probe) sub point)
  | @identity index low high code targetCode field targetField anchor found left right preserves =>
    exact .identity (anchor.restrict sub) (environment.restrict_at found sub) left right
      (fun point => identity_restrict anchor left right (source := field) (target := targetField)
        (fun probe => preserves probe) sub point)
  | codeIdentity comparison => exact .codeIdentity (comparison.restrict sub)

theorem introduced_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (step.restrict sub).introduced = step.introduced.map (fun anchor => anchor.restrict sub) := by
  cases step <;> rfl

theorem nextEnvironment_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (step.restrict sub).nextEnvironment = step.nextEnvironment.restrict sub := by
  unfold nextEnvironment
  rw [step.introduced_restrict sub, Environment.restrict_extend]

end Step
end Steps

end
end NatCubical.Glue.Sections.SignatureNativeFieldCubes
