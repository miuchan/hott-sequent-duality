import CubicalSignatureSimplicialSequentialFibrationExtension
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureSimplicialFibrationRecognition

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection (composeInverse mapInverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Square Lifts)
open SignatureSimplicialDependentSections (pullback left right hornUnitPullbackLifts)
open SignatureSimplicialTrivialExtension (Trivial pullbackTrivial)
open SignatureSimplicialKanRealization (evaluation FibrationReflection BoundaryReflection MonoReflection)
open SignatureSimplicialKanHomotopyCategory (complete unit KanComplex category)
open SignatureSimplicialHornGridAttachment (basicProducts)
open SignatureSimplicialCompletionInversion (inverseFromLifts)
open SignatureSimplicialSequentialFibrationExtension (extendToHornCompletion)

universe u

noncomputable section

variable {A B E : Simplicial.{u}}

private def swapPullback (a : Simplicial.Map A B) (q : Simplicial.Map E B) :
    Simplicial.Map (pullback a q) (pullback q a) :=
  ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩

private def swapInverse (a : Simplicial.Map A B) (q : Simplicial.Map E B) :
    Inverse (E := Simplicial.category) (swapPullback a q) := ⟨swapPullback q a, rfl, rfl⟩

private def replaceSource {X Y V : Simplicial.{u}} {f : Simplicial.Map X Y} (inverse : Inverse (E := Simplicial.category) f)
    {p : Simplicial.Map X V} {q : Simplicial.Map Y V} (reads : f.thenMap q = p) (trivial : Trivial q) : Trivial p :=
  fun {U W} i mono square => by
    let filled := trivial i mono (⟨square.top.thenMap f, square.bottom,
      (congrArg square.top.thenMap reads).trans square.commutes⟩ : Square i q)
    refine ⟨filled.map.thenMap inverse.inv,
      (congrArg (·.thenMap inverse.inv) filled.readsTop).trans (congrArg square.top.thenMap inverse.forward_inv), ?_⟩
    calc
      (filled.map.thenMap inverse.inv).thenMap p = filled.map.thenMap ((inverse.inv.thenMap f).thenMap q) :=
        congrArg (fun map => (filled.map.thenMap inverse.inv).thenMap map) reads.symm
      _ = filled.map.thenMap q := congrArg (fun map : Simplicial.Map Y Y => filled.map.thenMap (map.thenMap q)) inverse.inv_forward
      _ = square.bottom := filled.readsBottom

/-- An inverted Kan fibration over any simplicial base is a genuine
    trivial fibration. The actual horn completion extends the given
    fibration by a strict pullback square, Frobenius inverts its top edge,
    and ordinary lifting then restricts from the completed Kan base. -/
def trivialOfInverted (p : Simplicial.Map A B) (kan : SignatureSimplicialHorn.Kan p)
    (inverted : Inverse (evaluation.map p)) : Trivial p := by
  let K := complete B
  let j := unit B
  let ext := extendToHornCompletion (Simplicial.point B) p kan
  let q := ext.projection
  let into := ext.into.thenMap (swapPullback j q)
  let compare := into.thenMap (left q j)
  let intoInverse := composeInverse ext.onto (swapInverse j q)
  have compareOver : compare.thenMap q = p.thenMap j := by
    have pulls : (left q j).thenMap q = (right q j).thenMap j :=
      Simplicial.Map.ext fun point => point.property
    exact (congrArg into.thenMap pulls).trans (congrArg (·.thenMap j) ext.reads)
  let unitInverse := inverseFromLifts j basicProducts
    (fun test lifts => SignatureSimplicialHornCompletion.left_lifts (Simplicial.point B) test (Classical.choice lifts))
  let topInverse := inverseFromLifts (left q j) basicProducts
    (fun test lifts => hornUnitPullbackLifts (Simplicial.point B) q ext.kan test (Classical.choice lifts))
  have compareInverse : Inverse (evaluation.map compare) :=
    (evaluation.map_comp into (left q j)).symm ▸ composeInverse (mapInverse evaluation intoInverse) topInverse
  have square : category.thenDo (evaluation.map p) (evaluation.map j) =
      category.thenDo (evaluation.map compare) (evaluation.map q) :=
    (evaluation.map_comp p j).symm.trans
      ((congrArg evaluation.map compareOver.symm).trans (evaluation.map_comp compare q))
  let qInverse := GuardedCarrierReflection.InvertibleSquare.bottom square compareInverse unitInverse inverted
  let L : KanComplex := ⟨ext.total, ⟨SignatureSimplicialFibrantTests.composeKan q (Simplicial.point K.val)
    ext.kan (Classical.choice K.property)⟩⟩
  let rawInverse := SignatureSimplicialFibrantReduction.quotientInverse (A := L) (B := K) q qInverse
  let trivialQ : Trivial q := fun i mono =>
    SignatureSimplicialKanFibrationInversion.liftsOfInverse (K := L) (L := K) q ext.kan rawInverse i mono
  exact fun {_ _} test mono =>
    replaceSource (f := into) (p := p) (q := right q j) intoInverse ext.reads (pullbackTrivial q j trivialQ) test mono

/-- Inversion of the actual completion reflects all lifts of ordinary monomorphisms. -/
def fibrationReflection : FibrationReflection.{u} := fun {_ _} p kan inverse {_ _} i injective =>
  trivialOfInverted p kan inverse i injective

/-- In particular, all ordinary boundary tests hold over the original arbitrary base. -/
def boundaryReflection : BoundaryReflection.{u} := fun p kan inverse n =>
  trivialOfInverted p kan inverse (SignatureBisimplicialSkeletalAttachment.boundaryInclusion n)
    (fun _ _ _ equal => Subtype.ext equal)

/-- The unrestricted mono recognition test now uses the actual Kan completion. -/
def monoReflection : MonoReflection.{u} :=
  SignatureSimplicialKanRealization.monoReflectionOfFibrations fibrationReflection

end
end NatCubical.Glue.Sections.SignatureSimplicialFibrationRecognition
