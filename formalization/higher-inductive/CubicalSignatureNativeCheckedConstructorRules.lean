import CubicalSignatureNativeConstructorCutLaws
import CubicalSignatureNativeConstructorArgumentReplay
import CubicalSignatureNativeCheckedTraceCalls

namespace NatCubical.Glue.Sections.SignatureNativeCoherentConstructorCalls

open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsLargeGuardedFields (Boundary)
open SignatureNativeTelescopeTransport (Transport)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureMixedDependentChoices (OverMap)

universe u v

noncomputable section

section FromCheckedRules

variable {sourceHost targetHost : Host.{u}} {firstScope nextScope firstFrame nextFrame : Scope.{u}}
  {firstWritten nextWritten : RawType} {firstForm : TypeForm firstFrame.total} {nextForm : TypeForm nextFrame.total}
  {firstRecipe : Recipe sourceHost firstFrame firstWritten firstForm} {nextRecipe : Recipe targetHost nextFrame nextWritten nextForm}
  {move : Map firstFrame.total nextFrame.total}
  {source : CheckedCall (current := firstScope) firstRecipe} {target : CheckedCall (current := nextScope) nextRecipe}
  {transport : Transport firstForm nextForm move} {X : Context.{u}} {p : Map X firstScope.total} {q : Map X nextScope.total}
  {rank : Nat} (cube : ResultCube source target transport rank)

/-- A local comparison of the two original constructor values, tested with all allowed cuts
    of this probe, and indexed by the actual two native terminal families. -/
abbrev CheckedCutLaw :=
  CutLaw (Parameters X rank) transport (resultRelation source target transport cube)
    (source.functionAt ((forget X rank).thenMap p)) (target.functionAt ((forget X rank).thenMap q))

/-- Build the whole checked call comparison from its per-position replay and the declared
    local cut law. Whole-result preservation is derived by recursively executing the actual cuts. -/
def SampledComparison.ofCheckedRules
    (args : ReplaysArguments source target transport p q)
    (law : CheckedCutLaw (p := p) (q := q) cube) : SampledComparison source target transport p q rank where
  arguments := (checked_arguments_iff source target transport p q).mpr args
  cube := cube
  whole point := resultPreserves_of_cutLaw source target transport ((forget X rank).thenMap p) ((forget X rank).thenMap q) cube
    (checked_arguments_precompose source target transport p q ((checked_arguments_iff source target transport p q).mpr args)
      (forget X rank)) law point

variable {FirstIndex NextIndex : Type v}
  (args : ReplaysArguments source target transport p q) (law : CheckedCutLaw (p := p) (q := q) cube)
  (original : source.GuardedProbe ((forget X rank).thenMap p) FirstIndex)
  (boundary : NextIndex → Boundary target.spine.terminal.formed (target.resultAt ((forget X rank).thenMap q)).parameter)
  (address : NextIndex → FirstIndex)
  (guards : ∀ index, GuardCoherence source target transport ((forget X rank).thenMap p) ((forget X rank).thenMap q) cube
    (original.boundaries (address index)) (boundary index))

/-- The checker accepts the target guard from the same native argument replay and local cut law.
    This theorem does not ask for a separate saturated-output preservation proof. -/
theorem replayGuards_ofCheckedRules :
    SignatureKaposiKovacsLargeGuardedFields.choose (target.graphAt ((forget X rank).thenMap q)) boundary =
      some ⟨target.graphAt ((forget X rank).thenMap q), rfl,
        (replayGuards original boundary address guards (fun probe => (SampledComparison.ofCheckedRules cube args law).whole probe)).satisfied⟩ :=
  replayGuards_replays original boundary address guards (fun probe => (SampledComparison.ofCheckedRules cube args law).whole probe)

end FromCheckedRules

section Identity

variable {host : Host.{u}} {current frame : Scope.{u}} {written : RawType}
  {formed : TypeForm frame.total} {recipe : Recipe host frame written formed}
  (call : CheckedCall (current := current) recipe) {X : Context.{u}} (site : Map X current.total) (rank : Nat)

/-- The identity of an actual saturated constructor comparison comes from the original checked
    argument tape and the local identity rule at every binder. -/
def SampledComparison.identity : SampledComparison call call (Transport.id formed) site site rank :=
  SampledComparison.ofCheckedRules (identityResultCube call rank)
    ((checked_arguments_iff call call (Transport.id formed) site site).mp (ArgumentCoherence.identity (call.arguments site)))
    (identityCutLaw call rank ((forget X rank).thenMap site))

theorem SampledComparison.identity_cube : (SampledComparison.identity call site rank).cube = identityResultCube call rank := rfl

end Identity

section Composition

variable {sourceHost middleHost targetHost : Host.{u}} {firstScope middleScope lastScope firstFrame middleFrame lastFrame : Scope.{u}}
  {firstWritten middleWritten lastWritten : RawType}
  {firstForm : TypeForm firstFrame.total} {middleForm : TypeForm middleFrame.total} {lastForm : TypeForm lastFrame.total}
  {sourceRecipe : Recipe sourceHost firstFrame firstWritten firstForm}
  {middleRecipe : Recipe middleHost middleFrame middleWritten middleForm}
  {targetRecipe : Recipe targetHost lastFrame lastWritten lastForm}
  {source : CheckedCall (current := firstScope) sourceRecipe} {shared : CheckedCall (current := middleScope) middleRecipe}
  {target : CheckedCall (current := lastScope) targetRecipe}
  {f : Map firstFrame.total middleFrame.total} {g : Map middleFrame.total lastFrame.total}
  {before : Transport firstForm middleForm f} {after : Transport middleForm lastForm g}
  {X : Context.{u}} {p : Map X firstScope.total} {q : Map X middleScope.total} {r : Map X lastScope.total} {rank : Nat}
  (firstCube : ResultCube source shared before rank) (nextCube : ResultCube shared target after rank)
  (firstArgs : ReplaysArguments source shared before p q) (nextArgs : ReplaysArguments shared target after q r)
  (firstLaw : CheckedCutLaw (p := p) (q := q) firstCube) (nextLaw : CheckedCutLaw (p := q) (q := r) nextCube)

include firstArgs firstLaw nextLaw in
theorem checkedCutLaw_thenMap : CheckedCutLaw (p := p) (q := r) (firstCube.thenMap nextCube) := by
  have args := checked_arguments_precompose source shared before p q
    ((checked_arguments_iff source shared before p q).mpr firstArgs) (forget X rank)
  apply firstLaw.thenMap nextLaw args.parameters
  intro x y z left right degree point
  exact (congrArg (fun value => nextCube.value.apply (value, point.2)) (left point)).trans (right point)

theorem sampledComparison_ofCheckedRules_thenMap :
    (SampledComparison.ofCheckedRules firstCube firstArgs firstLaw).thenMap
      (SampledComparison.ofCheckedRules nextCube nextArgs nextLaw) =
      SampledComparison.ofCheckedRules (firstCube.thenMap nextCube)
        ((checked_arguments_iff source target (before.thenTransport after) p r).mp
          (((checked_arguments_iff source shared before p q).mpr firstArgs).thenMap
            ((checked_arguments_iff shared target after q r).mpr nextArgs)))
        (checkedCutLaw_thenMap firstCube nextCube firstArgs firstLaw nextLaw) :=
  SampledComparison.ext rfl

end Composition

section AtFinalModels

open SignatureNativeFieldTraceExtension (FieldRule Cubical traces)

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
  (transport : Transport firstForm nextForm base) {rank : Nat}

/-- Attach a constructor comparison at the two actual finished models of a recursive trace.
    The derived preservation law is supplied by the checked rules at this same probe. -/
def traceWithCheckedCall (trace : (traces laws left right move).At rank)
    (cube : ResultCube source target transport rank)
    (args : ReplaysArguments source target transport (leftProbe.thenMap left.val) (rightProbe.thenMap right.val))
    (law : CheckedCutLaw (p := leftProbe.thenMap left.val) (q := rightProbe.thenMap right.val) cube) :
    (observedTraces laws left right move leftProbe rightProbe source target transport).At rank :=
  (trace, SampledComparison.ofCheckedRules cube args law)

end AtFinalModels

end
end NatCubical.Glue.Sections.SignatureNativeCoherentConstructorCalls
