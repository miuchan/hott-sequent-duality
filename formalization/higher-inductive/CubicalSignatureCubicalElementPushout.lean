import CubicalSignatureCubicalSimplexCoordinates
import CubicalSignatureNativePrefixRecursiveCellAcyclic
import CubicalSignatureSimplicialPushoutRealization
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureCubicalElementPushout

open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open RoofLocalization (Inverse)
open SignatureCubicalSimplexCoordinates (cubes read write write_read read_write read_map write_map nerveMap_injective)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Pushout)
open SignatureSimplicialDoubleMappingCylinder (Span SpanMap)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureNativePrefixCellAttachment (Identify pushout seed cell glue descend)
open SignatureNativePrefixRecursiveCellAcyclic (IsPushout)

universe u

noncomputable section

abbrev elements (P : Context.{u}) := Simplicial.nerve (SignatureCubicalElements.category P)
abbrev elementMap {P Q : Context.{u}} (f : Map P Q) := Simplicial.nerveMap (SignatureCubicalElements.map f)

variable {K D S : Context.{u}} (guard : Map K D) (boundary : Map K S)

private abbrev glueCell := elementMap (cell guard boundary)
private abbrev glueSeed := elementMap (seed guard boundary)

variable {Z : Simplicial.{u+1}} (onSeed : Simplicial.Map (elements S) Z) (onCell : Simplicial.Map (elements D) Z)
  (agrees : (elementMap boundary).thenMap onSeed = (elementMap guard).thenMap onCell)

include agrees in
private def attachRead {n : Nat} (chart : Nerve.Simplex cubes n)
    (point : (pushout guard boundary).At (chart.obj 0)) : Z.grade n :=
  Quot.lift (fun side =>
    match side with
    | .inl cube => onSeed.apply (write ⟨chart, cube⟩)
    | .inr cube => onCell.apply (write ⟨chart, cube⟩)) (fun _ _ link => by
      cases link with
      | guard original =>
        change onSeed.apply (write ⟨chart, boundary.apply original⟩) =
          onCell.apply (write ⟨chart, guard.apply original⟩)
        let fromGuard : (elements K).grade n := write ⟨chart, original⟩
        have left : (elementMap boundary).apply fromGuard = write ⟨chart, boundary.apply original⟩ :=
          write_map boundary ⟨chart, original⟩
        have right : (elementMap guard).apply fromGuard = write ⟨chart, guard.apply original⟩ :=
          write_map guard ⟨chart, original⟩
        exact (congrArg onSeed.apply left).symm.trans
          ((congrArg (fun f => f.apply fromGuard) agrees).trans (congrArg onCell.apply right))) point

private def readMap {n : Nat} (point : (elements (pushout guard boundary)).grade n) : Z.grade n :=
  attachRead guard boundary onSeed onCell agrees (read point).1 (read point).2

private theorem readSeed {n : Nat} (x : (elements S).grade n) :
    readMap guard boundary onSeed onCell agrees ((glueSeed guard boundary).apply x) = onSeed.apply x :=
  (congrArg (fun data : SignatureCubicalSimplexCoordinates.Coordinates (pushout guard boundary) n =>
    attachRead guard boundary onSeed onCell agrees data.1 data.2)
    (read_map (seed guard boundary) x)).trans (congrArg onSeed.apply (write_read x))

private theorem readCell {n : Nat} (x : (elements D).grade n) :
    readMap guard boundary onSeed onCell agrees ((glueCell guard boundary).apply x) = onCell.apply x :=
  (congrArg (fun data : SignatureCubicalSimplexCoordinates.Coordinates (pushout guard boundary) n =>
    attachRead guard boundary onSeed onCell agrees data.1 data.2)
    (read_map (cell guard boundary) x)).trans (congrArg onCell.apply (write_read x))

theorem covered {n : Nat} (x : (elements (pushout guard boundary)).grade n) :
    (∃ y, (glueSeed guard boundary).apply y = x) ∨ (∃ y, (glueCell guard boundary).apply y = x) := by
  have names := write_read x
  rcases chart : read x with ⟨path, value⟩
  rw [chart] at names
  induction value using Quot.ind with
  | mk original =>
    cases original with
    | inl s => exact .inl ⟨write ⟨path, s⟩, (write_map (seed guard boundary) ⟨path, s⟩).trans names⟩
    | inr d => exact .inr ⟨write ⟨path, d⟩, (write_map (cell guard boundary) ⟨path, d⟩).trans names⟩

def realizeGlue : Simplicial.Map (elements (pushout guard boundary)) Z where
  apply := readMap guard boundary onSeed onCell agrees
  natural a x := by
    rcases covered guard boundary x with ⟨old, rfl⟩ | ⟨new, rfl⟩
    · rw [← (glueSeed guard boundary).natural a old, readSeed, readSeed]
      exact onSeed.natural a old
    · rw [← (glueCell guard boundary).natural a new, readCell, readCell]
      exact onCell.natural a new

/-- The nerve of cubical elements preserves the actual attaching
    pushout, regardless of how many cells or faces its presheaves contain. -/
def preserves : Pushout (elementMap boundary) (elementMap guard)
    (glueSeed guard boundary) (glueCell guard boundary) where
  square := congrArg elementMap (glue guard boundary)
  glue := realizeGlue guard boundary
  readsLeft onSeed onCell agrees := Simplicial.Map.ext (readSeed guard boundary onSeed onCell agrees)
  readsRight onSeed onCell agrees := Simplicial.Map.ext (readCell guard boundary onSeed onCell agrees)
  unique first next sameSeed sameCell := by
    apply Simplicial.Map.ext
    intro n x
    rcases covered guard boundary x with ⟨old, rfl⟩ | ⟨new, rfl⟩
    · exact congrArg (fun f => f.apply old) sameSeed
    · exact congrArg (fun f => f.apply new) sameCell

abbrev Weak {P Q : Context.{u}} (f : Map P Q) :=
  Nonempty (Inverse (nativeRealization.functor.map (elementMap f)))

private def asSpan : Span.{u+1} :=
  ⟨elements K, elements D, elements S, elementMap guard, elementMap boundary⟩

/- Move the original guard inclusion to the identity side of the span.
   The degenerate span on the old carrier has a monic left leg, so the
   comparison uses actual monic pushouts on both sides. -/
private def repeatLeft : Span.{u+1} :=
  ⟨elements K, elements K, elements S, Simplicial.Map.identity _, elementMap boundary⟩

private def compareSpan : SpanMap (repeatLeft boundary) (asSpan guard boundary) :=
  ⟨Simplicial.Map.identity _, elementMap guard, Simplicial.Map.identity _, rfl, rfl⟩

private def originalCocone : SignatureSimplicialDoubleMappingCylinder.Cocone (repeatLeft boundary) (elements S) :=
  ⟨elementMap boundary, Simplicial.Map.identity _, rfl⟩

private def attachedCocone : SignatureSimplicialDoubleMappingCylinder.Cocone (asSpan guard boundary)
    (elements (pushout guard boundary)) :=
  ⟨glueCell guard boundary, glueSeed guard boundary, congrArg elementMap (glue guard boundary).symm⟩

private def trivialPushout : Pushout (Simplicial.Map.identity (elements K)) (elementMap boundary)
    (elementMap boundary) (Simplicial.Map.identity (elements S)) where
  square := rfl
  glue _ right _ := right
  readsLeft _ _ same := same.symm
  readsRight _ _ _ := rfl
  unique _ _ _ same := same

private def swapPushout {A B C D : Simplicial.{u+1}} {left : Simplicial.Map A B} {right : Simplicial.Map A C}
    {lower : Simplicial.Map B D} {upper : Simplicial.Map C D} (square : Pushout left right lower upper) :
    Pushout right left upper lower where
  square := square.square.symm
  glue f g same := square.glue g f same.symm
  readsLeft f g same := square.readsRight g f same.symm
  readsRight f g same := square.readsLeft g f same.symm
  unique f g a b := square.unique f g b a

/-- The actual monic cubical attachment takes an inverted guard inclusion
    to an inverted seed inclusion in the native Kan realization. -/
def seedInverse (mono : ∀ d, Function.Injective (@guard.apply d))
    (inverted : Inverse (nativeRealization.functor.map (elementMap guard))) :
    Inverse (nativeRealization.functor.map (glueSeed guard boundary)) := by
  let eval := nativeRealization
  have atGuard := eval.strictInverse (Simplicial.Map.identity (elements K)) (Simplicial.Map.identity _) rfl rfl
  have atSeed := eval.strictInverse (Simplicial.Map.identity (elements S)) (Simplicial.Map.identity _) rfl rfl
  exact SignatureSimplicialPushoutRealization.preservesPushout eval (compareSpan guard boundary)
    (originalCocone boundary) (attachedCocone guard boundary) (trivialPushout boundary) (swapPushout (preserves guard boundary))
    (fun _ _ _ same => same) (nerveMap_injective mono) atGuard inverted atSeed (glueSeed guard boundary)
    (congrArg elementMap (glue guard boundary)) rfl

/-- Any actual strict cubical pushout is compared to its literal model
    by exact readback on the two original legs. -/
theorem weakPushout {Q : Context.{u}} {newSeed : Map S Q} {newCell : Map D Q}
    (actual : IsPushout guard boundary newCell newSeed) (mono : ∀ d, Function.Injective (@guard.apply d))
    (inverted : Weak guard) : Weak newSeed := by
  obtain ⟨read, old, fresh⟩ := actual.factors (seed guard boundary) (cell guard boundary) (glue guard boundary)
  let write := descend guard boundary newSeed newCell actual.square
  have retract : write.thenMap read = Map.identityMap _ :=
    SignatureNativePrefixCellAttachment.ext guard boundary old fresh
  have restore : read.thenMap write = Map.identityMap _ :=
    actual.ext (congrArg (·.thenMap write) old) (congrArg (·.thenMap write) fresh)
  have chart := nativeRealization.strictInverse (elementMap write) (elementMap read)
    ((congrArg elementMap retract).trans (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id _)))
    ((congrArg elementMap restore).trans (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id _)))
  have reads : (glueSeed guard boundary).thenMap (elementMap write) = elementMap newSeed := rfl
  exact ⟨reads ▸ nativeRealization.composed (seedInverse guard boundary mono (Classical.choice inverted)) chart⟩

end
end NatCubical.Glue.Sections.SignatureCubicalElementPushout
