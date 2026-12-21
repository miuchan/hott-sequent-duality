import CubicalSignatureNativeFieldAnchorComposition
import CubicalSignatureNativeFieldCubeTrace

namespace NatCubical.Glue.Sections.SignatureNativeFieldAnchors

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureNativeAlgebraMaps (UniverseField)
open SignatureAlgebraMapCubes (constant constant_restrict)

universe u

noncomputable section

variable {X Y : Context.{u}} {first next : Scope.{u}} {rank index : Nat}
  {p : Map X first.total} {q : Map Y next.total} {change : Map X Y}

namespace Anchor

def sourceIdentity (anchor : Anchor p q change rank index) : Anchor p p (Map.identityMap X) rank index :=
  identity anchor.names.first anchor.names.firstNamed rank

theorem identity_atCodes {namedCode : Map X russellUniverse.{u}} (entry : CodeEntry first index)
    (named : p.thenMap entry.code.name = namedCode) {code : Term first.total russellUniverse.{u}}
    (selected : code = entry.code) :
    (identity entry named rank).atCodes selected selected =
      constant (FamilyMap.identityFamily (⟨X, p.thenMap code.name⟩ : UniverseField.{u}).over) := by
  subst code
  subst namedCode
  rfl

theorem sourceIdentity_restrict (anchor : Anchor p q change rank index) {degree : Nat} (sub : CubeSub rank degree) :
    (anchor.sourceIdentity.restrict sub) = (anchor.restrict sub).sourceIdentity := by
  apply Anchor.ext
  · rfl
  · let field : UniverseField.{u} := ⟨X, anchor.names.sourceCode⟩
    let identity : UniverseField.MapOver field field (Map.identityMap X) := FamilyMap.identityFamily field.over
    exact heq_of_eq (constant_restrict identity sub)

end Anchor

namespace Environment

variable (environment : Environment p q change rank)

/-- The identity environment uses the original lexical entries and the
same evaluated code names from the source model. -/
def sourceIdentity : Environment p p (Map.identityMap X) rank :=
  fun index => (environment index).map Anchor.sourceIdentity

theorem sourceIdentity_at {anchor : Anchor p q change rank index} (found : environment index = some anchor) :
    environment.sourceIdentity index = some anchor.sourceIdentity :=
  congrArg (Option.map Anchor.sourceIdentity) found

theorem sourceIdentity_extend {before : TypeForm first.total} {after : TypeForm next.total}
    (source : Graph before p) (target : Graph after q)
    (new : Option (Anchor (first := first.bind before) (next := next.bind after) source.lift target.lift change rank 0)) :
    (environment.extend source target new).sourceIdentity =
      environment.sourceIdentity.extend source source (new.map Anchor.sourceIdentity) := by
  funext index
  cases index with
  | zero => rfl
  | succ index =>
    change ((environment index).map (fun anchor => anchor.weaken source target)).map _ =
      ((environment index).map Anchor.sourceIdentity).map _
    cases environment index <;> rfl

theorem sourceIdentity_restrict {degree : Nat} (sub : CubeSub rank degree) :
    environment.sourceIdentity.restrict sub = (environment.restrict sub).sourceIdentity := by
  funext index
  change ((environment index).map Anchor.sourceIdentity).map (fun anchor => anchor.restrict sub) =
    ((environment index).map (fun anchor => anchor.restrict sub)).map Anchor.sourceIdentity
  cases environment index with
  | none => rfl
  | some anchor => exact congrArg some (anchor.sourceIdentity_restrict sub)

theorem sourceIdentity_thenMap (host : Host.{u}) : environment.sourceIdentity.thenMap environment host = environment := by
  funext index
  change ((environment index).map Anchor.sourceIdentity).bind (fun id =>
    (environment index).map (fun anchor => id.thenMap anchor host)) = environment index
  cases environment index with
  | none => rfl
  | some anchor => exact congrArg some (anchor.identity_thenMap host)

end Environment

end
end NatCubical.Glue.Sections.SignatureNativeFieldAnchors

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDecodedFields (Field)
open SignatureNativeAlgebraFieldMaps (samplePoint sampleLine identityAt)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureNativeAlgebraMaps (UniverseField IdentityField)
open SignatureAlgebraMapCubes (constant)
open SignatureDecodedFieldCubes (PointPreserves LinePreserves)

universe u

noncomputable section

variable {X Y : Context.{u}} {first next : Scope.{u}} {rank : Nat}
  {p : Map X first.total} {q : Map Y next.total} {change : Map X Y}
  {sourceHost targetHost : Host.{u}} {environment : Environment p q change rank}

theorem readMap_sourceIdentity {index : Nat} (anchor : Anchor p q change rank index)
    {code : Term first.total russellUniverse.{u}} (left : RawTerm.code sourceHost first (.variable index) = some code) :
    readMap anchor.sourceIdentity left left =
      constant (FamilyMap.identityFamily (⟨X, p.thenMap code.name⟩ : UniverseField.{u}).over) :=
  Anchor.identity_atCodes anchor.names.first anchor.names.firstNamed
    (Option.some.inj (left.symm.trans (anchor.names.first.read sourceHost)))

section Codes

variable {lower upper : Nat}
  {firstLow firstHigh : Term first.total russellUniverse.{u}}
  {nextLow nextHigh : Term next.total russellUniverse.{u}}
  {source : Graph (.codeIdentity firstLow firstHigh) p}
  {target : Graph (.codeIdentity nextLow nextHigh) q}

def CodeComparison.sourceIdentity
    (comparison : CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) environment source target lower upper) :
    CodeComparison (sourceHost := sourceHost) (targetHost := sourceHost) environment.sourceIdentity source source lower upper where
  low := comparison.low.sourceIdentity
  high := comparison.high.sourceIdentity
  lowFound := environment.sourceIdentity_at comparison.lowFound
  highFound := environment.sourceIdentity_at comparison.highFound
  sourceLow := comparison.sourceLow
  targetLow := comparison.sourceLow
  sourceHigh := comparison.sourceHigh
  targetHigh := comparison.sourceHigh
  square := SignatureCodeIdentityMapCubes.constantSquare (IdentityField.Square.identity (identityAt source))
  atLow := (readMap_sourceIdentity comparison.low comparison.sourceLow).symm
  atHigh := (readMap_sourceIdentity comparison.high comparison.sourceHigh).symm

end Codes

section Steps

variable {written : SignatureKaposiKovacsSyntax.RawType} {l : TypeForm first.total} {r : TypeForm next.total}
  {source : Graph l p} {target : Graph r q}
  (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target)

/-- Recover an identity comparison of the whole original field using
its exact source syntax, value and lexical references. -/
def Step.sourceIdentity :
    Step (sourceHost := sourceHost) (targetHost := sourceHost) environment.sourceIdentity written source source := by
  cases step with
  | «universe» fibres => exact .universe (constant (FamilyMap.identityFamily _))
  | @point index code targetCode field targetField anchor found left right preserves =>
    refine .point anchor.sourceIdentity (environment.sourceIdentity_at found) left left ?_
    rw [readMap_sourceIdentity anchor left]
    intro degree point
    rfl
  | @identity index low high code targetCode field targetField anchor found left right preserves =>
    refine .identity anchor.sourceIdentity (environment.sourceIdentity_at found) left left ?_
    rw (config := {transparency := .default})
      [Anchor.identity_atCodes (rank := rank) anchor.names.first anchor.names.firstNamed rfl]
    intro degree point
    rfl
  | codeIdentity comparison => exact .codeIdentity comparison.sourceIdentity

theorem Step.sourceIdentity_nextEnvironment :
    step.sourceIdentity.nextEnvironment = step.nextEnvironment.sourceIdentity := by
  unfold Step.nextEnvironment
  rw [Environment.sourceIdentity_extend]
  cases step <;> rfl

end Steps

end
end NatCubical.Glue.Sections.SignatureNativeFieldCubes

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureNativeFieldAnchors (Environment)
open SignatureMixedDependentChoices (OverMap)

universe u

noncomputable section

variable {X Y : Context.{u}} {first next : Scope.{u}} {written : RawSignature}
  {sourceHost targetHost : Host.{u}} {rank : Nat} {change : Map X Y}
  {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
  {p : Map X first.total} {q : Map Y next.total}
  {source : OverMap (basePrefix sourceFields) p} {target : OverMap (basePrefix targetFields) q}
  {environment : Environment p q change rank}
  (checked : Trace sourceFields targetFields source target environment)

/-- The identity uses the source support of the actual checked trace
and binds each one of its original source fields. -/
def Trace.sourceIdentity :
    Trace (sourceHost := sourceHost) (targetHost := sourceHost)
      sourceFields sourceFields source source environment.sourceIdentity := by
  induction checked with
  | empty source _ current => exact .empty source source current.sourceIdentity
  | extend morphism _ induction =>
    exact .extend morphism.sourceIdentity (morphism.sourceIdentity_nextEnvironment.symm ▸ induction)

private theorem transport_final {updated : Environment p q change rank} (same : environment = updated) :
    (same ▸ checked : Trace sourceFields targetFields source target updated).finalEnvironment = checked.finalEnvironment := by
  cases same
  rfl

theorem Trace.sourceIdentity_finalEnvironment :
    checked.sourceIdentity.finalEnvironment = checked.finalEnvironment.sourceIdentity := by
  induction checked with
  | empty source target current =>
    rcases source with ⟨firstMap, firstAt⟩
    rcases target with ⟨nextMap, nextAt⟩
    change firstMap = _ at firstAt
    change nextMap = _ at nextAt
    cases firstAt
    cases nextAt
    rfl
  | extend morphism tail induction =>
    exact (transport_final tail.sourceIdentity morphism.sourceIdentity_nextEnvironment.symm).trans induction

end
end NatCubical.Glue.Sections.SignatureNativeFieldCubes
