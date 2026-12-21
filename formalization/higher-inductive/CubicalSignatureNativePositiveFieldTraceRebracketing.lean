import CubicalSignatureNativePositiveTraceAssociativity
import CubicalSignatureBrownMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeFieldTraceExtension

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeFieldAnchors (Environment)
open SignatureMixedDependentChoices (OverMap)
open SignatureNativePositiveFieldTraces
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
    (one : Step positiveRule (sourceHost := sourceHost) (targetHost := middleHost) e written firstGraph middleGraph)
    (two : Step positiveRule (sourceHost := middleHost) (targetHost := lastHost) j written middleGraph lastGraph)
    (three : Step positiveRule (sourceHost := lastHost) (targetHost := targetHost) k written lastGraph finalGraph) :
    (associativityStep one two three).nextEnvironment =
      ((one.nextEnvironment.thenMap two.nextEnvironment middleHost).thenMap three.nextEnvironment lastHost).restrict
        (CubeSub.weaken : CubeSub rank (rank+1)) :=
  (associativityStep_nextEnvironment one two three).trans
    (congrArg (fun environment => Environment.restrict environment (CubeSub.weaken : CubeSub rank (rank+1)))
      ((thenStep_nextEnvironment (thenStep one two) three).trans
        (congrArg (fun environment => Environment.thenMap environment three.nextEnvironment lastHost)
          (thenStep_nextEnvironment one two))))

variable {first middle : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {middleFields : Fields middleHost middle written}
  {p : Map X first.total} {q : Map Y middle.total}
  {left : OverMap (basePrefix leftFields) p} {shared : OverMap (basePrefix middleFields) q}
  {incoming : Environment p q f rank}

/-- Rebracket three native comparison traces through an actual cube of the same trace
presheaf. The input environment is constant along the added comparison coordinate. -/
def positiveAssociativity (firstMap : Trace positiveRule leftFields middleFields left shared incoming) :
    ∀ {last final : Scope.{u}} {r : Map Z last.total} {s : Map W final.total}
      {lastFields : Fields lastHost last written} {finalFields : Fields targetHost final written}
      {lastModel : OverMap (basePrefix lastFields) r} {finalModel : OverMap (basePrefix finalFields) s}
      {outgoing : Environment q r g rank} {following : Environment r s h rank},
    Trace positiveRule middleFields lastFields shared lastModel outgoing → Trace positiveRule lastFields finalFields lastModel finalModel following →
      Trace positiveRule leftFields finalFields left finalModel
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
        exact .extend (associativityStep firstStep nextStep finalStep)
          ((next_associativity firstStep nextStep finalStep).symm ▸ recurse nextTail finalTail)


variable {last final : Scope.{u}} {r : Map Z last.total} {s : Map W final.total}
  {lastFields : Fields lastHost last written} {finalFields : Fields targetHost final written}
  {lastModel : OverMap (basePrefix lastFields) r} {finalModel : OverMap (basePrefix finalFields) s}
  {outgoing : Environment q r g rank} {following : Environment r s h rank}
  (firstMap : Trace positiveRule leftFields middleFields left shared incoming)
  (nextMap : Trace positiveRule middleFields lastFields shared lastModel outgoing)
  (finalMap : Trace positiveRule lastFields finalFields lastModel finalModel following)

theorem positiveAssociativity_left :
    HEq ((firstMap.positiveAssociativity nextMap finalMap).restrict positiveCubical (CubeSub.close false : CubeSub (rank+1) rank))
      ((firstMap.thenMap positiveComposition nextMap).thenMap positiveComposition finalMap) := by
  induction firstMap generalizing last final with
  | empty left shared incoming =>
    cases nextMap with
    | empty =>
      cases finalMap with
      | empty =>
        exact empty_congr left finalModel (associativityEnvironment_close ((incoming.thenMap outgoing middleHost).thenMap following lastHost) false)
  | extend firstStep firstTail recurse =>
    cases nextMap with
    | extend nextStep nextTail =>
      cases finalMap with
      | extend finalStep finalTail =>
        let face := (CubeSub.close false : CubeSub (rank+1) rank)
        let fullHead := associativityStep firstStep nextStep finalStep
        let fullTail := firstTail.positiveAssociativity nextTail finalTail
        let aligned := (next_associativity firstStep nextStep finalStep).symm
        let movedTail := aligned ▸ fullTail
        let leftStep := thenStep firstStep nextStep
        let leftTail := firstTail.thenMap positiveComposition nextTail
        let leftEq := (thenStep_nextEnvironment firstStep nextStep).symm
        let joinedTail := (leftEq ▸ leftTail).thenMap positiveComposition finalTail
        let joinEq := (thenStep_nextEnvironment leftStep finalStep).symm
        refine extend_congr (associativityEnvironment_close _ false) (associativityStep_left firstStep nextStep finalStep) ?_
        refine (transport_heq (movedTail.restrict positiveCubical face) (fullHead.nextEnvironment_restrict positiveCubical face).symm).trans ?_
        refine (restrict_transport_heq positiveCubical fullTail aligned face).trans ?_
        refine (recurse nextTail finalTail).trans ?_
        refine (thenMap_transport positiveComposition leftTail finalTail leftEq rfl).symm.trans ?_
        exact (transport_heq joinedTail joinEq).symm

theorem positiveAssociativity_right :
    HEq ((firstMap.positiveAssociativity nextMap finalMap).restrict positiveCubical (CubeSub.close true : CubeSub (rank+1) rank))
      (firstMap.thenMap positiveComposition (nextMap.thenMap positiveComposition finalMap)) := by
  induction firstMap generalizing last final with
  | empty left shared incoming =>
    cases nextMap with
    | empty =>
      cases finalMap with
      | empty =>
        exact empty_congr left finalModel ((associativityEnvironment_close ((incoming.thenMap outgoing middleHost).thenMap following lastHost) true).trans
          (incoming.thenMap_assoc outgoing middleHost following lastHost))
  | extend firstStep firstTail recurse =>
    cases nextMap with
    | extend nextStep nextTail =>
      cases finalMap with
      | extend finalStep finalTail =>
        let face := (CubeSub.close true : CubeSub (rank+1) rank)
        let fullHead := associativityStep firstStep nextStep finalStep
        let fullTail := firstTail.positiveAssociativity nextTail finalTail
        let aligned := (next_associativity firstStep nextStep finalStep).symm
        let movedTail := aligned ▸ fullTail
        let rightStep := thenStep nextStep finalStep
        let rightTail := nextTail.thenMap positiveComposition finalTail
        let rightEq := (thenStep_nextEnvironment nextStep finalStep).symm
        let joinedTail := firstTail.thenMap positiveComposition (rightEq ▸ rightTail)
        let joinEq := (thenStep_nextEnvironment firstStep rightStep).symm
        refine extend_congr ((associativityEnvironment_close _ true).trans (Environment.thenMap_assoc _ _ middleHost _ lastHost))
          (associativityStep_right firstStep nextStep finalStep) ?_
        refine (transport_heq (movedTail.restrict positiveCubical face) (fullHead.nextEnvironment_restrict positiveCubical face).symm).trans ?_
        refine (restrict_transport_heq positiveCubical fullTail aligned face).trans ?_
        refine (recurse nextTail finalTail).trans ?_
        refine (thenMap_transport positiveComposition firstTail rightTail rfl rightEq).symm.trans ?_
        exact (transport_heq joinedTail joinEq).symm


private theorem positiveAssociativity_cast
    {incoming' : Environment p q f rank} {outgoing' : Environment q r g rank} {following' : Environment r s h rank}
    (firstEq : incoming = incoming') (nextEq : outgoing = outgoing') (finalEq : following = following') :
    HEq ((firstEq ▸ firstMap : Trace positiveRule leftFields middleFields left shared incoming').positiveAssociativity
      (nextEq ▸ nextMap : Trace positiveRule middleFields lastFields shared lastModel outgoing')
      (finalEq ▸ finalMap : Trace positiveRule lastFields finalFields lastModel finalModel following'))
      (firstMap.positiveAssociativity nextMap finalMap) := by
  cases firstEq
  cases nextEq
  cases finalEq
  rfl

/-- The recursively chosen rebracketing itself commutes with exterior substitution. -/
theorem positiveAssociativity_restrict {degree : Nat} (sub : CubeSub rank degree) :
    HEq ((firstMap.positiveAssociativity nextMap finalMap).restrict positiveCubical sub.lift)
      ((firstMap.restrict positiveCubical sub).positiveAssociativity (nextMap.restrict positiveCubical sub) (finalMap.restrict positiveCubical sub)) := by
  induction firstMap generalizing last final with
  | empty left shared incoming =>
    cases nextMap with
    | empty =>
      cases finalMap with
      | empty =>
        exact empty_congr left finalModel (associativityEnvironment_restrict (incoming := incoming) (outgoing := outgoing) (following := following)
          (middleHost := middleHost) (lastHost := lastHost) sub)
  | extend firstStep firstTail recurse =>
    cases nextMap with
    | extend nextStep nextTail =>
      cases finalMap with
      | extend finalStep finalTail =>
        let fullHead := associativityStep firstStep nextStep finalStep
        let fullTail := firstTail.positiveAssociativity nextTail finalTail
        let aligned := (next_associativity firstStep nextStep finalStep).symm
        let movedTail := aligned ▸ fullTail
        let nextFirst := (firstStep.nextEnvironment_restrict positiveCubical sub).symm ▸ firstTail.restrict positiveCubical sub
        let nextNext := (nextStep.nextEnvironment_restrict positiveCubical sub).symm ▸ nextTail.restrict positiveCubical sub
        let nextFinal := (finalStep.nextEnvironment_restrict positiveCubical sub).symm ▸ finalTail.restrict positiveCubical sub
        let after := nextFirst.positiveAssociativity nextNext nextFinal
        let afterEq := (next_associativity (firstStep.restrict positiveCubical sub) (nextStep.restrict positiveCubical sub) (finalStep.restrict positiveCubical sub)).symm
        refine extend_congr (associativityEnvironment_restrict (middleHost := middleHost) (lastHost := lastHost) sub)
          (associativityStep_restrict firstStep nextStep finalStep sub) ?_
        refine (transport_heq (movedTail.restrict positiveCubical sub.lift) (fullHead.nextEnvironment_restrict positiveCubical sub.lift).symm).trans ?_
        refine (restrict_transport_heq positiveCubical fullTail aligned sub.lift).trans ?_
        refine (recurse nextTail finalTail).trans ?_
        refine (positiveAssociativity_cast (firstTail.restrict positiveCubical sub) (nextTail.restrict positiveCubical sub) (finalTail.restrict positiveCubical sub)
          (firstStep.nextEnvironment_restrict positiveCubical sub).symm (nextStep.nextEnvironment_restrict positiveCubical sub).symm
          (finalStep.nextEnvironment_restrict positiveCubical sub).symm).symm.trans ?_
        exact (transport_heq after afterEq).symm

end Trace

section Presheaves

open SignatureNativeFieldCubes (pairPresheaves)

variable {X Y Z W : Context.{u}} {sourceHost middleHost lastHost targetHost : Host.{u}}
  {first middle last final : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {middleFields : Fields middleHost middle written}
  {lastFields : Fields lastHost last written} {finalFields : Fields targetHost final written}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total} {s : Map W final.total}
  (left : OverMap (basePrefix leftFields) p) (shared : OverMap (basePrefix middleFields) q)
  (lastModel : OverMap (basePrefix lastFields) r) (finalModel : OverMap (basePrefix finalFields) s)
  (f : Map X Y) (g : Map Y Z) (h : Map Z W)

def positiveComposableTriples : Presheaf.{u+2} :=
  pairPresheaves (pairPresheaves (traces positiveCubical left shared f) (traces positiveCubical shared lastModel g))
    (traces positiveCubical lastModel finalModel h)

/-- The recursive rebracketing is a natural path in the actual comparison presheaf. -/
def positiveTraceAssociator : Map (positiveComposableTriples left shared lastModel finalModel f g h)
    (paths (traces positiveCubical left finalModel ((f.thenMap g).thenMap h))) where
  apply triple := ⟨((triple.1.1.1.thenMap triple.1.2.1 middleHost).thenMap triple.2.1 lastHost).restrict CubeSub.weaken,
    triple.1.1.2.positiveAssociativity triple.1.2.2 triple.2.2⟩
  natural triple sub := Sigma.ext
    (associativityEnvironment_restrict (incoming := triple.1.1.1) (outgoing := triple.1.2.1) (following := triple.2.1)
      (middleHost := middleHost) (lastHost := lastHost) sub)
    (triple.1.1.2.positiveAssociativity_restrict triple.1.2.2 triple.2.2 sub)

theorem positiveTraceAssociator_left {rank : Nat}
    (triple : (positiveComposableTriples left shared lastModel finalModel f g h).At rank) :
    (endpoint _ false).apply ((positiveTraceAssociator left shared lastModel finalModel f g h).apply triple) =
      (composeTraces positiveComposition left lastModel finalModel (f.thenMap g) h).apply
        ((composeTraces positiveComposition left shared lastModel f g).apply triple.1, triple.2) :=
  Sigma.ext (associativityEnvironment_close _ false) (triple.1.1.2.positiveAssociativity_left triple.1.2.2 triple.2.2)

theorem positiveTraceAssociator_right {rank : Nat}
    (triple : (positiveComposableTriples left shared lastModel finalModel f g h).At rank) :
    (endpoint _ true).apply ((positiveTraceAssociator left shared lastModel finalModel f g h).apply triple) =
      (composeTraces positiveComposition left shared finalModel f (g.thenMap h)).apply
        (triple.1.1, (composeTraces positiveComposition shared lastModel finalModel g h).apply (triple.1.2, triple.2)) :=
  Sigma.ext ((associativityEnvironment_close _ true).trans (Environment.thenMap_assoc _ _ middleHost _ lastHost))
    (triple.1.1.2.positiveAssociativity_right triple.1.2.2 triple.2.2)

end Presheaves

end
end NatCubical.Glue.Sections.SignatureNativeFieldTraceExtension
