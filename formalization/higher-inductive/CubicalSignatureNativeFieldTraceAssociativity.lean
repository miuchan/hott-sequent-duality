import CubicalSignatureNativeFieldTraceComposition
import CubicalSignatureNativeFieldStepAssociativity
import CubicalSignatureBrownMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeFieldAnchors (Environment)
open SignatureMixedDependentChoices (OverMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths endpoint)

universe u

noncomputable section

namespace Trace

variable {X Y Z W : Context.{u}} {sourceHost middleHost lastHost targetHost : Host.{u}}
  {f : Map X Y} {g : Map Y Z} {h : Map Z W} {rank : Nat}

private theorem next_associativity
    {first middle last final : Scope.{u}} {p : Map X first.total} {q : Map Y middle.total}
    {r : Map Z last.total} {s : Map W final.total}
    {e : Environment p q f rank} {j : Environment q r g rank} {k : Environment r s h rank}
    {written : RawType} {A : TypeForm first.total} {B : TypeForm middle.total} {C : TypeForm last.total}
    {D : TypeForm final.total}
    {firstGraph : Graph A p} {middleGraph : Graph B q} {lastGraph : Graph C r} {finalGraph : Graph D s}
    (one : Step (sourceHost := sourceHost) (targetHost := middleHost) e written firstGraph middleGraph)
    (two : Step (sourceHost := middleHost) (targetHost := lastHost) j written middleGraph lastGraph)
    (three : Step (sourceHost := lastHost) (targetHost := targetHost) k written lastGraph finalGraph) :
    (one.associativity two three).nextEnvironment =
      ((one.nextEnvironment.thenMap two.nextEnvironment middleHost).thenMap three.nextEnvironment lastHost).restrict
        (CubeSub.weaken : CubeSub rank (rank+1)) :=
  (one.associativity_nextEnvironment two three).trans
    (congrArg (fun environment => Environment.restrict environment (CubeSub.weaken : CubeSub rank (rank+1)))
      (((one.thenMap two).nextEnvironment_thenMap three).trans
        (congrArg (fun environment => Environment.thenMap environment three.nextEnvironment lastHost)
          (one.nextEnvironment_thenMap two))))

variable {first middle : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {middleFields : Fields middleHost middle written}
  {p : Map X first.total} {q : Map Y middle.total}
  {left : OverMap (basePrefix leftFields) p} {shared : OverMap (basePrefix middleFields) q}
  {incoming : Environment p q f rank}

/-- Rebracket three native comparison traces through an actual cube of the same trace
presheaf. The input environment is constant along the added comparison coordinate. -/
def associativity (firstMap : Trace leftFields middleFields left shared incoming) :
    ∀ {last final : Scope.{u}} {r : Map Z last.total} {s : Map W final.total}
      {lastFields : Fields lastHost last written} {finalFields : Fields targetHost final written}
      {lastModel : OverMap (basePrefix lastFields) r} {finalModel : OverMap (basePrefix finalFields) s}
      {outgoing : Environment q r g rank} {following : Environment r s h rank},
    Trace middleFields lastFields shared lastModel outgoing → Trace lastFields finalFields lastModel finalModel following →
      Trace leftFields finalFields left finalModel
        (((incoming.thenMap outgoing middleHost).thenMap following lastHost).restrict (CubeSub.weaken : CubeSub rank (rank+1))) := by
  induction firstMap with
  | empty left shared incoming =>
    intro _ _ _ _ _ _ _ finalModel outgoing following nextMap finalMap
    cases nextMap with
    | empty =>
      cases finalMap with
      | empty =>
        exact .empty left finalModel (((incoming.thenMap outgoing middleHost).thenMap following lastHost).restrict CubeSub.weaken)
  | extend firstStep firstTail recurse =>
    intro _ _ _ _ _ _ _ _ _ _ nextMap finalMap
    cases nextMap with
    | extend nextStep nextTail =>
      cases finalMap with
      | extend finalStep finalTail =>
        exact .extend (firstStep.associativity nextStep finalStep)
          ((next_associativity firstStep nextStep finalStep).symm ▸ recurse nextTail finalTail)

private theorem env_close {last : Scope.{u}} {r : Map W last.total}
    (environment : Environment p r ((f.thenMap g).thenMap h) rank) (side : Bool) :
    (environment.restrict (CubeSub.weaken : CubeSub rank (rank+1))).restrict (CubeSub.close side) = environment :=
  (environment.restrict_compose CubeSub.weaken (CubeSub.close side)).trans environment.restrict_id

variable {last final : Scope.{u}} {r : Map Z last.total} {s : Map W final.total}
  {lastFields : Fields lastHost last written} {finalFields : Fields targetHost final written}
  {lastModel : OverMap (basePrefix lastFields) r} {finalModel : OverMap (basePrefix finalFields) s}
  {outgoing : Environment q r g rank} {following : Environment r s h rank}
  (firstMap : Trace leftFields middleFields left shared incoming)
  (nextMap : Trace middleFields lastFields shared lastModel outgoing)
  (finalMap : Trace lastFields finalFields lastModel finalModel following)

theorem associativity_left :
    HEq ((firstMap.associativity nextMap finalMap).restrict (CubeSub.close false : CubeSub (rank+1) rank))
      ((firstMap.thenMap nextMap).thenMap finalMap) := by
  induction firstMap generalizing last final with
  | empty left shared incoming =>
    cases nextMap with
    | empty =>
      cases finalMap with
      | empty =>
        exact empty_congr left finalModel (env_close ((incoming.thenMap outgoing middleHost).thenMap following lastHost) false)
  | extend firstStep firstTail recurse =>
    cases nextMap with
    | extend nextStep nextTail =>
      cases finalMap with
      | extend finalStep finalTail =>
        let face := (CubeSub.close false : CubeSub (rank+1) rank)
        let fullHead := firstStep.associativity nextStep finalStep
        let fullTail := firstTail.associativity nextTail finalTail
        let aligned := (next_associativity firstStep nextStep finalStep).symm
        let movedTail := aligned ▸ fullTail
        let leftStep := firstStep.thenMap nextStep
        let leftTail := firstTail.thenMap nextTail
        let leftEq := (firstStep.nextEnvironment_thenMap nextStep).symm
        let joinedTail := (leftEq ▸ leftTail).thenMap finalTail
        let joinEq := (leftStep.nextEnvironment_thenMap finalStep).symm
        refine extend_congr (env_close _ false) (firstStep.associativity_left nextStep finalStep) ?_
        refine (transport_heq (movedTail.restrict face) (fullHead.nextEnvironment_restrict face).symm).trans ?_
        refine (restrict_transport_heq fullTail aligned face).trans ?_
        refine (recurse nextTail finalTail).trans ?_
        refine (thenMap_cast leftTail finalTail leftEq rfl).symm.trans ?_
        exact (transport_heq joinedTail joinEq).symm

theorem associativity_right :
    HEq ((firstMap.associativity nextMap finalMap).restrict (CubeSub.close true : CubeSub (rank+1) rank))
      (firstMap.thenMap (nextMap.thenMap finalMap)) := by
  induction firstMap generalizing last final with
  | empty left shared incoming =>
    cases nextMap with
    | empty =>
      cases finalMap with
      | empty =>
        exact empty_congr left finalModel ((env_close ((incoming.thenMap outgoing middleHost).thenMap following lastHost) true).trans
          (incoming.thenMap_assoc outgoing middleHost following lastHost))
  | extend firstStep firstTail recurse =>
    cases nextMap with
    | extend nextStep nextTail =>
      cases finalMap with
      | extend finalStep finalTail =>
        let face := (CubeSub.close true : CubeSub (rank+1) rank)
        let fullHead := firstStep.associativity nextStep finalStep
        let fullTail := firstTail.associativity nextTail finalTail
        let aligned := (next_associativity firstStep nextStep finalStep).symm
        let movedTail := aligned ▸ fullTail
        let rightStep := nextStep.thenMap finalStep
        let rightTail := nextTail.thenMap finalTail
        let rightEq := (nextStep.nextEnvironment_thenMap finalStep).symm
        let joinedTail := firstTail.thenMap (rightEq ▸ rightTail)
        let joinEq := (firstStep.nextEnvironment_thenMap rightStep).symm
        refine extend_congr ((env_close _ true).trans (Environment.thenMap_assoc _ _ middleHost _ lastHost))
          (firstStep.associativity_right nextStep finalStep) ?_
        refine (transport_heq (movedTail.restrict face) (fullHead.nextEnvironment_restrict face).symm).trans ?_
        refine (restrict_transport_heq fullTail aligned face).trans ?_
        refine (recurse nextTail finalTail).trans ?_
        refine (thenMap_cast firstTail rightTail rfl rightEq).symm.trans ?_
        exact (transport_heq joinedTail joinEq).symm

theorem associativityEnvironment_restrict {L M R F : Scope.{u}} {p : Map X L.total} {q : Map Y M.total}
    {r : Map Z R.total} {s : Map W F.total}
    (e : Environment p q f rank) (j : Environment q r g rank) (k : Environment r s h rank)
    (middleHost lastHost : Host.{u}) {degree : Nat} (sub : CubeSub rank degree) :
    ((((e.thenMap j middleHost).thenMap k lastHost).restrict (CubeSub.weaken : CubeSub rank (rank+1))).restrict sub.lift) =
      (((e.restrict sub).thenMap (j.restrict sub) middleHost).thenMap (k.restrict sub) lastHost).restrict CubeSub.weaken := by
  let all := (e.thenMap j middleHost).thenMap k lastHost
  have reads : all.restrict sub = ((e.restrict sub).thenMap (j.restrict sub) middleHost).thenMap (k.restrict sub) lastHost :=
    (Environment.thenMap_restrict _ _ lastHost sub).trans
      (congrArg (fun before => before.thenMap (k.restrict sub) lastHost) (e.thenMap_restrict j middleHost sub))
  exact (all.restrict_compose CubeSub.weaken sub.lift).trans
    ((congrArg all.restrict (weaken_lift sub)).trans
      ((all.restrict_compose sub CubeSub.weaken).symm.trans
        (congrArg (fun env => Environment.restrict env (CubeSub.weaken : CubeSub degree (degree+1))) reads)))

private theorem associativity_cast
    {incoming' : Environment p q f rank} {outgoing' : Environment q r g rank} {following' : Environment r s h rank}
    (firstEq : incoming = incoming') (nextEq : outgoing = outgoing') (finalEq : following = following') :
    HEq ((firstEq ▸ firstMap : Trace leftFields middleFields left shared incoming').associativity
      (nextEq ▸ nextMap : Trace middleFields lastFields shared lastModel outgoing')
      (finalEq ▸ finalMap : Trace lastFields finalFields lastModel finalModel following'))
      (firstMap.associativity nextMap finalMap) := by
  cases firstEq
  cases nextEq
  cases finalEq
  rfl

/-- The recursively chosen rebracketing itself commutes with exterior substitution. -/
theorem associativity_restrict {degree : Nat} (sub : CubeSub rank degree) :
    HEq ((firstMap.associativity nextMap finalMap).restrict sub.lift)
      ((firstMap.restrict sub).associativity (nextMap.restrict sub) (finalMap.restrict sub)) := by
  induction firstMap generalizing last final with
  | empty left shared incoming =>
    cases nextMap with
    | empty =>
      cases finalMap with
      | empty =>
        exact empty_congr left finalModel (associativityEnvironment_restrict incoming outgoing following middleHost lastHost sub)
  | extend firstStep firstTail recurse =>
    cases nextMap with
    | extend nextStep nextTail =>
      cases finalMap with
      | extend finalStep finalTail =>
        let fullHead := firstStep.associativity nextStep finalStep
        let fullTail := firstTail.associativity nextTail finalTail
        let aligned := (next_associativity firstStep nextStep finalStep).symm
        let movedTail := aligned ▸ fullTail
        let nextFirst := (firstStep.nextEnvironment_restrict sub).symm ▸ firstTail.restrict sub
        let nextNext := (nextStep.nextEnvironment_restrict sub).symm ▸ nextTail.restrict sub
        let nextFinal := (finalStep.nextEnvironment_restrict sub).symm ▸ finalTail.restrict sub
        let after := nextFirst.associativity nextNext nextFinal
        let afterEq := (next_associativity (firstStep.restrict sub) (nextStep.restrict sub) (finalStep.restrict sub)).symm
        refine extend_congr (associativityEnvironment_restrict _ _ _ middleHost lastHost sub)
          (firstStep.associativity_restrict nextStep finalStep sub) ?_
        refine (transport_heq (movedTail.restrict sub.lift) (fullHead.nextEnvironment_restrict sub.lift).symm).trans ?_
        refine (restrict_transport_heq fullTail aligned sub.lift).trans ?_
        refine (recurse nextTail finalTail).trans ?_
        refine (associativity_cast (firstTail.restrict sub) (nextTail.restrict sub) (finalTail.restrict sub)
          (firstStep.nextEnvironment_restrict sub).symm (nextStep.nextEnvironment_restrict sub).symm
          (finalStep.nextEnvironment_restrict sub).symm).symm.trans ?_
        exact (transport_heq after afterEq).symm

end Trace

section Spaces

variable {X Y Z W : Context.{u}} {sourceHost middleHost lastHost targetHost : Host.{u}}
  {first middle last final : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {middleFields : Fields middleHost middle written}
  {lastFields : Fields lastHost last written} {finalFields : Fields targetHost final written}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total} {s : Map W final.total}
  (left : OverMap (basePrefix leftFields) p) (shared : OverMap (basePrefix middleFields) q)
  (lastModel : OverMap (basePrefix lastFields) r) (finalModel : OverMap (basePrefix finalFields) s)
  (f : Map X Y) (g : Map Y Z) (h : Map Z W)

def composableTriples : Presheaf.{u+2} :=
  pairPresheaves (composableTraces left shared lastModel f g) (traces lastModel finalModel h)

/-- The two bracketings of recursive composition are joined by a natural cubical homotopy. -/
def traceAssociator : Map (composableTriples left shared lastModel finalModel f g h)
    (paths (traces left finalModel ((f.thenMap g).thenMap h))) where
  apply triple := ⟨(((triple.1.1.1.thenMap triple.1.2.1 middleHost).thenMap triple.2.1 lastHost).restrict CubeSub.weaken),
    triple.1.1.2.associativity triple.1.2.2 triple.2.2⟩
  natural triple sub := Sigma.ext
    (Trace.associativityEnvironment_restrict triple.1.1.1 triple.1.2.1 triple.2.1 middleHost lastHost sub)
    (triple.1.1.2.associativity_restrict triple.1.2.2 triple.2.2 sub)

theorem traceAssociator_left {rank : Nat}
    (triple : (composableTriples left shared lastModel finalModel f g h).At rank) :
    (endpoint _ false).apply ((traceAssociator left shared lastModel finalModel f g h).apply triple) =
      (composeTraces left lastModel finalModel (f.thenMap g) h).apply
        ((composeTraces left shared lastModel f g).apply triple.1, triple.2) :=
  Sigma.ext (Trace.env_close _ false) (triple.1.1.2.associativity_left triple.1.2.2 triple.2.2)

theorem traceAssociator_right {rank : Nat}
    (triple : (composableTriples left shared lastModel finalModel f g h).At rank) :
    (endpoint _ true).apply ((traceAssociator left shared lastModel finalModel f g h).apply triple) =
      (composeTraces left shared finalModel f (g.thenMap h)).apply
        (triple.1.1, (composeTraces shared lastModel finalModel g h).apply (triple.1.2, triple.2)) :=
  Sigma.ext ((Trace.env_close _ true).trans (Environment.thenMap_assoc _ _ middleHost _ lastHost))
    (triple.1.1.2.associativity_right triple.1.2.2 triple.2.2)

end Spaces

end
end NatCubical.Glue.Sections.SignatureNativeFieldCubes
