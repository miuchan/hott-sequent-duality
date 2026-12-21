import CubicalSignatureNativeFieldTraceExtensionComposition
import CubicalSignatureNativeCoherentConstructorComposition

namespace NatCubical.Glue.Sections.SignatureNativeCoherentConstructorCalls

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeTelescopeTransport (Arguments Transport)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureMixedDependentChoices (OverMap)

universe u

noncomputable section

section SampledCalls

variable {sourceHost targetHost : Host.{u}} {firstScope nextScope firstFrame nextFrame : Scope.{u}}
  {sourceWritten targetWritten : RawType} {firstForm : TypeForm firstFrame.total} {nextForm : TypeForm nextFrame.total}
  {leftRecipe : Recipe sourceHost firstFrame sourceWritten firstForm} {rightRecipe : Recipe targetHost nextFrame targetWritten nextForm}
  {move : Map firstFrame.total nextFrame.total}
  (source : CheckedCall (current := firstScope) leftRecipe) (target : CheckedCall (current := nextScope) rightRecipe)
  (transport : Transport firstForm nextForm move)
  {X : Context.{u}} (p : Map X firstScope.total) (q : Map X nextScope.total)

/-- The maps on actual checker-selected constructor results over a fixed pair of model charts.
    The exterior argument can vary over a full cube. -/
structure SampledComparison (rank : Nat) : Type (u+2) where
  arguments : ArgumentCoherence X transport (source.arguments p) (target.arguments q)
  cube : ResultCube source target transport rank
  whole : ResultPreserves source target transport ((forget X rank).thenMap p) ((forget X rank).thenMap q) cube

namespace SampledComparison

variable {source target transport p q} {rank : Nat}
  (comparison : SampledComparison source target transport p q rank)

theorem ext {a b : SampledComparison source target transport p q rank} (same : a.cube = b.cube) : a = b := by
  cases a
  cases b
  cases same
  rfl

def restrict {degree : Nat} (sub : CubeSub rank degree) : SampledComparison source target transport p q degree where
  arguments := comparison.arguments
  cube := comparison.cube.restrict sub
  whole point := resultPreserves_restrict source target transport ((forget X rank).thenMap p) ((forget X rank).thenMap q)
    comparison.cube (fun probe => comparison.whole probe) sub point

include comparison in
theorem terminal :
    (source.resultAt p).parameter.thenMap (terminalMap source target transport) = (target.resultAt q).parameter :=
  terminalMap_exact source target transport p q comparison.arguments

end SampledComparison

def sampledComparisons (leftCall : CheckedCall (current := firstScope) leftRecipe)
    (rightCall : CheckedCall (current := nextScope) rightRecipe)
    (across : Transport firstForm nextForm move) (initialSample : Map X firstScope.total) (targetSample : Map X nextScope.total) :
    Presheaf.{u+2} where
  At rank := SampledComparison leftCall rightCall across initialSample targetSample rank
  restrict := fun {d e} (comparison : SampledComparison leftCall rightCall across initialSample targetSample d) (sub : CubeSub d e) =>
    SampledComparison.restrict comparison sub
  identity := by
    intro d comparison
    apply SampledComparison.ext
    apply FamilyMap.equal_of_value_eq
    intro n point
    have same : (cubeMap CubeSub.identity : Map (representable d) (representable d)).apply point.2 = point.2 :=
      congrArg (fun map : Map (representable d) (representable d) => map.apply point.2) (cubeMap_identity d)
    exact congrArg (fun name => comparison.cube.value.apply (point.1, name)) same
  compose := by
    intro d e f comparison one two
    apply SampledComparison.ext
    apply FamilyMap.equal_of_value_eq
    intro n point
    have named := (congrArg (fun map : Map (representable f) (representable d) => map.apply point.2)
      (cubeMap_compose one two)).symm
    exact congrArg (fun name => comparison.cube.value.apply (point.1, name)) named
  congruent := by
    intro d e comparison one two same
    apply SampledComparison.ext
    apply FamilyMap.equal_of_value_eq
    intro n point
    have named := congrArg (fun map : Map (representable e) (representable d) => map.apply point.2) (cubeMap_congruent same)
    exact congrArg (fun name => comparison.cube.value.apply (point.1, name)) named

end SampledCalls

section Composition

variable {sourceHost middleHost targetHost : Host.{u}} {firstScope middleScope lastScope firstFrame middleFrame lastFrame : Scope.{u}}
  {firstWritten middleWritten lastWritten : RawType}
  {firstForm : TypeForm firstFrame.total} {middleForm : TypeForm middleFrame.total} {lastForm : TypeForm lastFrame.total}
  {firstRecipe : Recipe sourceHost firstFrame firstWritten firstForm}
  {middleRecipe : Recipe middleHost middleFrame middleWritten middleForm}
  {lastRecipe : Recipe targetHost lastFrame lastWritten lastForm}
  {source : CheckedCall (current := firstScope) firstRecipe} {shared : CheckedCall (current := middleScope) middleRecipe}
  {target : CheckedCall (current := lastScope) lastRecipe}
  {f : Map firstFrame.total middleFrame.total} {g : Map middleFrame.total lastFrame.total}
  {before : Transport firstForm middleForm f} {after : Transport middleForm lastForm g}
  {X : Context.{u}} {p : Map X firstScope.total} {q : Map X middleScope.total} {r : Map X lastScope.total} {rank : Nat}

def SampledComparison.thenMap (one : SampledComparison source shared before p q rank)
    (two : SampledComparison shared target after q r rank) :
    SampledComparison source target (before.thenTransport after) p r rank where
  arguments := one.arguments.thenMap two.arguments
  cube := one.cube.thenMap two.cube
  whole point := ResultPreserves.thenMap (fun probe => one.whole probe) (fun probe => two.whole probe) point

end Composition

section TraceObservations

open SignatureNativeFieldTraceExtension (FieldRule Cubical Composable traces composeTraces)
open SignatureNativeFieldCubes (pairPresheaves)

variable {rule : FieldRule.{u}} (laws : Cubical rule) {X Y Ω : Context.{u}} {sourceHost targetHost : Host.{u}}
  {first next firstFrame nextFrame : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {rightFields : Fields targetHost next written}
  {p : Map X first.total} {q : Map Y next.total}
  (left : OverMap (basePrefix leftFields) p) (right : OverMap (basePrefix rightFields) q) (move : Map X Y)
  (leftProbe : Map Ω X) (rightProbe : Map Ω Y)
  {sourceWritten targetWritten : RawType} {firstForm : TypeForm firstFrame.total} {nextForm : TypeForm nextFrame.total}
  {sourceRecipe : Recipe sourceHost firstFrame sourceWritten firstForm}
  {targetRecipe : Recipe targetHost nextFrame targetWritten nextForm}
  {base : Map firstFrame.total nextFrame.total}
  (source : CheckedCall (current := leftFields.finish) sourceRecipe)
  (target : CheckedCall (current := rightFields.finish) targetRecipe)
  (transport : Transport firstForm nextForm base)

/-- A trace and a saturated call comparison share the exact two final checked models and
    the exterior cube. The selected argument probes are retained in the constructor law. -/
def observedTraces : Presheaf.{u+2} :=
  pairPresheaves (traces laws left right move)
    (sampledComparisons source target transport (leftProbe.thenMap left.val) (rightProbe.thenMap right.val))

end TraceObservations

section TraceComposition

open SignatureNativeFieldTraceExtension (FieldRule Cubical Composable composeTraces)
open SignatureNativeFieldCubes (pairPresheaves)

variable {rule : FieldRule.{u}} {laws : Cubical rule} (composition : Composable rule laws)
  {X Y Z Ω : Context.{u}} {sourceHost middleHost targetHost : Host.{u}}
  {first middle last firstFrame middleFrame lastFrame : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {middleFields : Fields middleHost middle written} {rightFields : Fields targetHost last written}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
  (left : OverMap (basePrefix leftFields) p) (shared : OverMap (basePrefix middleFields) q)
  (right : OverMap (basePrefix rightFields) r) (move : Map X Y) (nextMove : Map Y Z)
  (leftProbe : Map Ω X) (sharedProbe : Map Ω Y) (rightProbe : Map Ω Z)
  {sourceWritten middleWritten targetWritten : RawType}
  {firstForm : TypeForm firstFrame.total} {middleForm : TypeForm middleFrame.total} {lastForm : TypeForm lastFrame.total}
  {sourceRecipe : Recipe sourceHost firstFrame sourceWritten firstForm}
  {middleRecipe : Recipe middleHost middleFrame middleWritten middleForm}
  {targetRecipe : Recipe targetHost lastFrame targetWritten lastForm}
  {base : Map firstFrame.total middleFrame.total} {nextBase : Map middleFrame.total lastFrame.total}
  (source : CheckedCall (current := leftFields.finish) sourceRecipe)
  (middleCall : CheckedCall (current := middleFields.finish) middleRecipe)
  (target : CheckedCall (current := rightFields.finish) targetRecipe)
  (before : Transport firstForm middleForm base) (after : Transport middleForm lastForm nextBase)

/-- Compose the two recursive comparisons and their actual saturated calls, with the same
    intermediate model, checked call, probe, and exterior argument. -/
def composeObservedTraces : Map
    (pairPresheaves
      (observedTraces laws left shared move leftProbe sharedProbe source middleCall before)
      (observedTraces laws shared right nextMove sharedProbe rightProbe middleCall target after))
    (observedTraces laws left right (move.thenMap nextMove) leftProbe rightProbe source target (before.thenTransport after)) where
  apply {rank} pair :=
    let firstCall : SampledComparison source middleCall before (leftProbe.thenMap left.val) (sharedProbe.thenMap shared.val) rank := pair.1.2
    let nextCall : SampledComparison middleCall target after (sharedProbe.thenMap shared.val) (rightProbe.thenMap right.val) rank := pair.2.2
    ((composeTraces composition left shared right move nextMove).apply (pair.1.1, pair.2.1), firstCall.thenMap nextCall)
  natural {rank _} pair sub := by
    let firstCall : SampledComparison source middleCall before (leftProbe.thenMap left.val) (sharedProbe.thenMap shared.val) rank := pair.1.2
    let nextCall : SampledComparison middleCall target after (sharedProbe.thenMap shared.val) (rightProbe.thenMap right.val) rank := pair.2.2
    exact Prod.ext
      ((composeTraces composition left shared right move nextMove).natural (pair.1.1, pair.2.1) sub)
      (SampledComparison.ext (ResultCube.thenMap_restrict firstCall.cube nextCall.cube sub))

end TraceComposition

end
end NatCubical.Glue.Sections.SignatureNativeCoherentConstructorCalls
