import CubicalSignatureSimplicialLocalHornPullback
import CubicalSignatureSimplicialCellPullback
import CubicalSignatureSimplicialPullbackSequence
import CubicalSignatureSimplicialSequenceRealization

namespace NatCubical.Glue.Sections.SignatureSimplicialLocalToGlobalFibre

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection (composeInverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialSequence (Chain)
open SignatureSimplicialDependentSections (pullMap)
open SignatureSimplicialHornCompletion (Over chain stages projectionCone)
open SignatureSimplicialPullbackSequence (pullChain pullColimit pullColimitInverse pullColimit_reads)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialLocalHornPullback (LocalChanges realizedHorn)
open SignatureSimplicialFibreFromBaseVertex (enlarge strictToHomotopy realizedStrictToHomotopy)
open SignatureSimplicialCellPullback (realizedPullStep)
open SignatureBisimplicialSkeletalAttachment (representable)

universe u
noncomputable section

variable {X Y : Simplicial.{u}} (f : Simplicial.Map X Y)

/-- The full simplex-local criterion, on every actual simplex of the
    original base, with its exact maps of strict inverse images. -/
abbrev SimplexLocal :=
  ∀ {n : Nat} (base : Simplicial.Map (SignatureBisimplicialSkeletalAttachment.representable n) Y), LocalChanges f base

private def constantChain (A : Simplicial.{u}) : Chain :=
  ⟨fun _ => A, fun _ => Simplicial.Map.identity _⟩

private def constantCone (A : Simplicial.{u}) : (constantChain A).Cocone A where
  stage _ := Simplicial.Map.identity A
  step _ := rfl

private theorem constantAdvance (A : Simplicial.{u}) {a b : Nat} (le : a ≤ b) :
    (constantChain A).advance le = Simplicial.Map.identity A := by
  induction b with
  | zero =>
    have same : a = 0 := Nat.eq_zero_of_le_zero le
    subst a
    exact (constantChain A).advance_refl 0
  | succ b prior =>
    by_cases equal : a = b+1
    · subst a
      exact (constantChain A).advance_refl _
    · have previous : a ≤ b := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le equal)
      exact ((constantChain A).advance_step previous).trans (congrArg (·.thenMap (Simplicial.Map.identity A)) (prior previous))

private def constantInclusionInverse (A : Simplicial.{u}) :
    Inverse (E := Simplicial.category) ((constantChain A).inclusion 0) := by
  let C := constantChain A
  let v := constantCone A
  have equal (k : Nat) : C.inclusion 0 = C.inclusion k :=
    (C.inclusion_advance (Nat.zero_le k)).symm.trans
      (congrArg (·.thenMap (C.inclusion k)) (constantAdvance A (Nat.zero_le k)))
  exact ⟨v.glue, v.glue_reads 0, C.ext fun k =>
    (congrArg (·.thenMap (C.inclusion 0)) (v.glue_reads k)).trans (equal k)⟩

private def fromFirst (C : Chain.{u}) : (constantChain (C.stage 0)).Comparison C where
  atStage k := C.advance (Nat.zero_le k)
  square k := C.advance_step (Nat.zero_le k)

private def initialRealizedInverse (C : Chain.{u}) (monic : ∀ k n, Function.Injective ((C.step k).apply (n := n)))
    (inverted : ∀ k, Inverse (nativeRealization.functor.map (C.step k))) :
    Inverse (nativeRealization.functor.map (C.inclusion 0)) := by
  let r := nativeRealization
  have advance (k : Nat) : Inverse (r.functor.map (C.advance (Nat.zero_le k))) := by
    induction k with
    | zero => exact (C.advance_refl 0).symm ▸ r.strictInverse _ (Simplicial.Map.identity _) rfl rfl
    | succ k prior => exact (C.advance_step (Nat.zero_le k)).symm ▸ r.composed prior (inverted k)
  let compare := (fromFirst C).realizedColimitInverse r (fun _ _ _ _ equal => equal) monic advance
  let first := constantInclusionInverse (C.stage 0)
  have reads : ((constantChain (C.stage 0)).inclusion 0).thenMap (fromFirst C).colimit = C.inclusion 0 :=
    ((fromFirst C).reads 0).trans (congrArg (·.thenMap (C.inclusion 0)) (C.advance_refl 0))
  exact reads ▸ r.composed (r.strictInverse _ first.inv first.forward_inv first.inv_forward) compare

private def bottomMaps (O : Over Y) : Simplicial.Map O.hornCells.cells Y where
  apply x := x.1.2.bottom.apply x.2
  natural a x := x.1.2.bottom.natural a x.2

private theorem bottomMaps_agree (O : Over Y) :
    O.hornCells.attachingMap.thenMap O.projection = O.hornCells.boundaryInclusion.thenMap (bottomMaps O) :=
  Simplicial.Map.ext fun x => congrArg (fun map => map.apply x.2) x.1.2.commutes

/-- At each step of the actual horn completion of the base, the
    pulled inclusion is inverted using the original horn pullbacks
    and the strict pulled cell attachment. -/
def realizedHornStep (localChanges : SimplexLocal f) (O : Over Y) :
    Inverse (nativeRealization.functor.map (pullMap f O.step O.step_reads)) :=
  realizedPullStep f O.hornCells O.projection (bottomMaps O) (bottomMaps_agree O)
    (fun ticket => realizedHorn f ticket.1.down ticket.2.bottom (localChanges ticket.2.bottom))

variable (point : Simplicial.Map Simplicial.Point Y)

/-- Sequential realization now inverts the pullback of the entire
    original horn completion of the named base vertex. -/
def realizedEnlarge (localChanges : SimplexLocal f) :
    Inverse (nativeRealization.functor.map (enlarge f point)) := by
  let C := chain point
  let over := projectionCone point
  let pulled := pullChain f C over
  have monic : ∀ k n, Function.Injective ((pulled.step k).apply (n := n)) := by
    intro k n first next equal
    exact Subtype.ext (Prod.ext (congrArg (fun p => p.val.1) equal)
      ((stages point k).step_injective n (congrArg (fun p => p.val.2) equal)))
  have step (k : Nat) : Inverse (nativeRealization.functor.map (pulled.step k)) :=
    realizedHornStep f localChanges (stages point k)
  have first := initialRealizedInverse pulled monic step
  let exactColimit := pullColimitInverse f C over
  have reads : (pulled.inclusion 0).thenMap (pullColimit f C over) = enlarge f point :=
    pullColimit_reads f C over 0
  exact reads ▸ nativeRealization.composed first
    (nativeRealization.strictInverse _ exactColimit.inv exactColimit.forward_inv exactColimit.inv_forward)

/-- Native simplicial homotopy-fibre recognition from the actual
    simplex-local hypothesis: the original strict fibre maps by
    its canonical two coordinates to the Kan homotopy fibre
    and is inverted there by the actual realization. -/
def realizedFibre (localChanges : SimplexLocal f) :
    Inverse (nativeRealization.functor.map (strictToHomotopy f point)) :=
  realizedStrictToHomotopy f point (realizedEnlarge f point localChanges)

end
end NatCubical.Glue.Sections.SignatureSimplicialLocalToGlobalFibre
