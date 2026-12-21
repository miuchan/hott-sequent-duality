import CubicalSignatureNativeFieldTraceIdentities

namespace NatCubical.Glue.Sections.SignatureNativeFieldAnchors

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeAlgebraMaps (UniverseField)
open SignatureAlgebraMapCubes (constant_restrict)

universe u

noncomputable section

variable {X Y : Context.{u}} {first next : Scope.{u}} {rank index : Nat}
  {p : Map X first.total} {q : Map Y next.total} {change : Map X Y}

namespace Anchor

def targetIdentity (anchor : Anchor p q change rank index) : Anchor q q (Map.identityMap Y) rank index :=
  identity anchor.names.next anchor.names.nextNamed rank

theorem targetIdentity_restrict (anchor : Anchor p q change rank index) {degree : Nat} (sub : CubeSub rank degree) :
    anchor.targetIdentity.restrict sub = (anchor.restrict sub).targetIdentity := by
  apply Anchor.ext
  · rfl
  · let field : UniverseField.{u} := ⟨Y, anchor.names.targetCode⟩
    let identity : UniverseField.MapOver field field (Map.identityMap Y) := FamilyMap.identityFamily field.over
    exact heq_of_eq (constant_restrict identity sub)

end Anchor

namespace Environment

variable (environment : Environment p q change rank)

/-- Identity data at all registered lexical codes of the actual target model. -/
def targetIdentity : Environment q q (Map.identityMap Y) rank :=
  fun index => (environment index).map Anchor.targetIdentity

theorem targetIdentity_at {anchor : Anchor p q change rank index} (found : environment index = some anchor) :
    environment.targetIdentity index = some anchor.targetIdentity :=
  congrArg (Option.map Anchor.targetIdentity) found

theorem targetIdentity_extend {before : TypeForm first.total} {after : TypeForm next.total}
    (source : Graph before p) (target : Graph after q)
    (new : Option (Anchor (first := first.bind before) (next := next.bind after) source.lift target.lift change rank 0)) :
    (environment.extend source target new).targetIdentity =
      environment.targetIdentity.extend target target (new.map Anchor.targetIdentity) := by
  funext index
  cases index with
  | zero => rfl
  | succ index =>
    change ((environment index).map (fun anchor => anchor.weaken source target)).map _ =
      ((environment index).map Anchor.targetIdentity).map _
    cases environment index <;> rfl

theorem targetIdentity_restrict {degree : Nat} (sub : CubeSub rank degree) :
    environment.targetIdentity.restrict sub = (environment.restrict sub).targetIdentity := by
  funext index
  change ((environment index).map Anchor.targetIdentity).map (fun anchor => anchor.restrict sub) =
    ((environment index).map (fun anchor => anchor.restrict sub)).map Anchor.targetIdentity
  cases environment index with
  | none => rfl
  | some anchor => exact congrArg some (anchor.targetIdentity_restrict sub)

theorem thenMap_targetIdentity (host : Host.{u}) : environment.thenMap environment.targetIdentity host = environment := by
  funext index
  change (environment index).bind (fun anchor =>
    ((environment index).map Anchor.targetIdentity).map (fun id => anchor.thenMap id host)) = environment index
  cases environment index with
  | none => rfl
  | some anchor => exact congrArg some (anchor.thenMap_identity host)

end Environment

end
end NatCubical.Glue.Sections.SignatureNativeFieldAnchors

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureNativeAlgebraFieldMaps (identityAt)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureNativeAlgebraMaps (UniverseField IdentityField)
open SignatureAlgebraMapCubes (constant)
open SignatureMixedDependentChoices (OverMap)

universe u

noncomputable section

variable {X Y : Context.{u}} {first next : Scope.{u}} {rank : Nat}
  {p : Map X first.total} {q : Map Y next.total} {change : Map X Y}
  {sourceHost targetHost : Host.{u}} {environment : Environment p q change rank}

theorem readMap_targetIdentity {index : Nat} (anchor : Anchor p q change rank index)
    {code : Term next.total russellUniverse.{u}} (right : RawTerm.code targetHost next (.variable index) = some code) :
    readMap anchor.targetIdentity right right =
      constant (FamilyMap.identityFamily (⟨Y, q.thenMap code.name⟩ : UniverseField.{u}).over) :=
  Anchor.identity_atCodes anchor.names.next anchor.names.nextNamed
    (Option.some.inj (right.symm.trans (anchor.names.next.read targetHost)))

section Codes

variable {lower upper : Nat}
  {firstLow firstHigh : Term first.total russellUniverse.{u}}
  {nextLow nextHigh : Term next.total russellUniverse.{u}}
  {source : Graph (.codeIdentity firstLow firstHigh) p}
  {target : Graph (.codeIdentity nextLow nextHigh) q}

def CodeComparison.targetIdentity
    (comparison : CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) environment source target lower upper) :
    CodeComparison (sourceHost := targetHost) (targetHost := targetHost) environment.targetIdentity target target lower upper where
  low := comparison.low.targetIdentity
  high := comparison.high.targetIdentity
  lowFound := environment.targetIdentity_at comparison.lowFound
  highFound := environment.targetIdentity_at comparison.highFound
  sourceLow := comparison.targetLow
  targetLow := comparison.targetLow
  sourceHigh := comparison.targetHigh
  targetHigh := comparison.targetHigh
  square := SignatureCodeIdentityMapCubes.constantSquare (IdentityField.Square.identity (identityAt target))
  atLow := (readMap_targetIdentity comparison.low comparison.targetLow).symm
  atHigh := (readMap_targetIdentity comparison.high comparison.targetHigh).symm

end Codes

section Steps

variable {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total}
  {source : Graph l p} {target : Graph r q}
  (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target)

/-- Recover the identity of the checked target field, with its actual reads and endpoints. -/
def Step.targetIdentity :
    Step (sourceHost := targetHost) (targetHost := targetHost) environment.targetIdentity written target target := by
  cases step with
  | «universe» fibres => exact .universe (constant (FamilyMap.identityFamily _))
  | point anchor found left right preserves =>
    refine .point anchor.targetIdentity (environment.targetIdentity_at found) right right ?_
    rw [readMap_targetIdentity anchor right]
    intro degree point
    rfl
  | identity anchor found left right preserves =>
    refine .identity anchor.targetIdentity (environment.targetIdentity_at found) right right ?_
    rw (config := {transparency := .default})
      [Anchor.identity_atCodes (rank := rank) anchor.names.next anchor.names.nextNamed rfl]
    intro degree point
    rfl
  | codeIdentity comparison => exact .codeIdentity comparison.targetIdentity

theorem Step.targetIdentity_nextEnvironment :
    step.targetIdentity.nextEnvironment = step.nextEnvironment.targetIdentity := by
  unfold Step.nextEnvironment
  rw [Environment.targetIdentity_extend]
  cases step <;> rfl

end Steps

namespace Trace

variable {written : RawSignature}
  {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
  {source : OverMap (basePrefix sourceFields) p} {target : OverMap (basePrefix targetFields) q}
  (checked : Trace sourceFields targetFields source target environment)

def targetIdentity : Trace (sourceHost := targetHost) (targetHost := targetHost)
    targetFields targetFields target target environment.targetIdentity := by
  induction checked with
  | empty _ target current => exact .empty target target current.targetIdentity
  | extend morphism _ induct => exact .extend morphism.targetIdentity (morphism.targetIdentity_nextEnvironment.symm ▸ induct)

private theorem targetIdentity_transport_final {updated : Environment p q change rank} (same : environment = updated) :
    (same ▸ checked : Trace sourceFields targetFields source target updated).finalEnvironment = checked.finalEnvironment := by
  cases same
  rfl

theorem targetIdentity_finalEnvironment : checked.targetIdentity.finalEnvironment = checked.finalEnvironment.targetIdentity := by
  induction checked with
  | empty source target current =>
    rcases source with ⟨original, sourceEq⟩
    rcases target with ⟨destination, targetEq⟩
    change original = _ at sourceEq
    change destination = _ at targetEq
    cases sourceEq
    cases targetEq
    rfl
  | extend morphism tail induct =>
    exact (targetIdentity_transport_final tail.targetIdentity morphism.targetIdentity_nextEnvironment.symm).trans induct

end Trace

end
end NatCubical.Glue.Sections.SignatureNativeFieldCubes
