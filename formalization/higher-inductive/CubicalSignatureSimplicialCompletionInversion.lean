import CubicalSignatureSimplicialCompletionCylinder

namespace NatCubical.Glue.Sections.SignatureSimplicialCompletionInversion

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialRealization.Simplicial (Homotopy)
open SignatureSimplicialHornCompletion (left right right_kan left_injective factorizes)
open SignatureSimplicialHornProductReduction (KanTests BasicProducts boundaryProduct)
open SignatureSimplicialReedyComparison (Against)
open SignatureSimplicialFiltrationLifting (Lifts)
open SignatureSimplicialCompletionCylinder (fromBasicProducts extendRelative)
open SignatureSimplicialKanHomotopyCategory
  (KanComplex category complete unit extend extend_reads ExtensionHomotopies extension_unique completeMap completeMap_reads completion)
open SignatureSimplicialHomotopyCategory (homClass homotopic)

universe u

noncomputable section

variable {X Y : Simplicial.{u}} (f : Simplicial.Map X Y)

/-- A map against all Kan tests is a retract of the monomorphic left
    factor in its own actual horn-completion factorization. -/
theorem injectiveFromLifts (lifts : Against KanTests f) (n : Nat) : Function.Injective (f.apply (n := n)) := by
  let factor := lifts (right f) ⟨right_kan f⟩ ⟨left f, Simplicial.Map.identity Y, factorizes f⟩
  intro a b equal
  apply left_injective f n
  have reads (point : X.grade n) : factor.map.apply (f.apply point) = (left f).apply point :=
    congrArg (fun map : Simplicial.Map X _ => map.apply point) factor.readsTop
  exact (reads a).symm.trans ((congrArg factor.map.apply equal).trans (reads b))

private def stationary {W Z : Simplicial.{u}} (map : Simplicial.Map W Z) : Homotopy map map :=
  ⟨fun point _ => map.apply point, fun _ => rfl, fun _ => rfl, fun shape point _ => map.natural shape point⟩

/-- The only test needed for injectivity is the point projection of
    the actual Kan completion of the source. -/
theorem injectiveFromPointLift (lift : Lifts f (Simplicial.point (complete X).val)) (n : Nat) :
    Function.Injective (f.apply (n := n)) := by
  let extended := lift ⟨unit X, Simplicial.point Y, rfl⟩
  intro first next equal
  apply left_injective (Simplicial.point X) n
  have reads (point : X.grade n) : extended.map.apply (f.apply point) = (unit X).apply point :=
    congrArg (fun map : Simplicial.Map X _ => map.apply point) extended.readsTop
  exact (reads first).symm.trans ((congrArg extended.map.apply equal).trans (reads next))

/-- Completion inversion uses extension of the actual source unit
    and extension of homotopies along the original map. -/
def inverseFromPointAndCylinder (cylinder : ExtensionHomotopies.{u})
    (lift : Lifts f (Simplicial.point (complete X).val))
    (relative : ∀ {K : KanComplex.{u}} (first next : Simplicial.Map Y K.val),
      Homotopy (f.thenMap first) (f.thenMap next) → Homotopy first next) :
    Inverse (E := category) ((completion cylinder).map f) := by
  let original := lift ⟨unit X, Simplicial.point Y, rfl⟩
  let back := extend (K := complete X) original.map
  have backReads := extend_reads (K := complete X) original.map
  have forwardRound : (unit X).thenMap ((completeMap f).thenMap back) = unit X := by
    change ((unit X).thenMap (completeMap f)).thenMap back = unit X
    rw [completeMap_reads]
    change f.thenMap ((unit Y).thenMap back) = unit X
    rw [backReads]
    exact original.readsTop
  have originalRound : f.thenMap (original.map.thenMap (completeMap f)) = f.thenMap (unit Y) := by
    change (f.thenMap original.map).thenMap (completeMap f) = f.thenMap (unit Y)
    rw [original.readsTop, completeMap_reads]
  let prescribed : Homotopy (f.thenMap (original.map.thenMap (completeMap f))) (f.thenMap (unit Y)) :=
    originalRound ▸ stationary (f.thenMap (original.map.thenMap (completeMap f)))
  let compared := relative (K := complete Y) (original.map.thenMap (completeMap f)) (unit Y) prescribed
  have backRound : Homotopy ((unit Y).thenMap (back.thenMap (completeMap f))) (unit Y) := by
    change Homotopy (((unit Y).thenMap back).thenMap (completeMap f)) (unit Y)
    rw [backReads]
    exact compared
  exact ⟨homClass back,
    extension_unique cylinder (K := complete X) ((completeMap f).thenMap back) (Simplicial.Map.identity _)
      forwardRound,
    homotopic (cylinder (K := complete Y) (back.thenMap (completeMap f)) (Simplicial.Map.identity _) backRound)⟩

/-- Chosen Kan completion inverts an actual map lifting against all Kan
    tests. The inverse extends the old unit across that map and then
    across the new horn-completion unit. -/
def inverseFromLifts (basic : BasicProducts.{u}) (lifts : Against KanTests f) :
    Inverse (E := category) ((completion (fromBasicProducts basic)).map f) :=
  inverseFromPointAndCylinder f (fromBasicProducts basic)
    (lifts (Simplicial.point (complete X).val) (complete X).property)
    (fun {K} first next h => (extendRelative (K := K) f (injectiveFromLifts f lifts)
      first next h (fun sub fits => boundaryProduct basic 1 sub fits) lifts).homotopy)

end
end NatCubical.Glue.Sections.SignatureSimplicialCompletionInversion
