import CubicalSignatureNativeWrittenProofGraphReindex
import CubicalSignatureNativeUniverseArityCartesian

namespace NatCubical.Glue.Sections.SignatureNativeWrittenProofGraphComposition

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixUniverseTerminal (terminalAt)
open SignatureNativeRawTapeCompiler (Tape)
open SignatureNativeCheckedTapeBoundaryReplay (Installation Replay)
open SignatureNativeAnchoredJCheckedRequests (Written Checked argument)
open SignatureNativeAnchoredJRequestReplay (Replayed pointed proof_replays requestMap argument_replays)
open SignatureNativeWrittenProofGraphReindex (graphMap compare)
open SignatureNativeWrittenMatchingProofGraph (reader reader_whole)
open SignatureNativeComposedMatchingProofMotion (binderWhole checkedWhole checkedWhole_replays)
open SignatureNativeWrittenGuardAppendReplay (forgetChange)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u

noncomputable section

variable {B : Context.{u}} {P Q R T : Prefix B} {first middle later final : Scope.{u}}
  {start : Site P.paths first} {mid : Site Q.paths middle} {finish : Site R.paths later}
  {stop : Site T.paths final}

/-- The strict selected proof graph uses the ancestor functor, evaluated
    arity, and the actual written scope substitution. These coordinates
    can be compared without transporting equalities of path-apex proofs. -/
structure Frame (start : Site P.paths first) (finish : Site R.paths later) where
  ancestor : Functor R.models P.models
  arity : (X : R.models.Obj) → Map (finish.input.space X) (start.input.space (ancestor.obj X))
  lexical : Map later.total first.total
  base : Map later.base first.base
  address : Nat → Nat

namespace Frame

def read (replay : Replay start finish) : Frame start finish :=
  ⟨replay.restriction.functor, replay.comparison.arity.map, replay.move.rename.change,
    replay.move.base, replay.move.rename.index⟩

def thenMap (first : Frame start mid) (next : Frame mid finish) : Frame start finish where
  ancestor := next.ancestor.comp first.ancestor
  arity X := (next.arity X).thenMap (first.arity (next.ancestor.obj X))
  lexical := next.lexical.thenMap first.lexical
  base := next.base.thenMap first.base
  address slot := next.address (first.address slot)

theorem thenMap_assoc (first : Frame start mid) (middle : Frame mid finish) (last : Frame finish stop) :
    (first.thenMap middle).thenMap last = first.thenMap (middle.thenMap last) :=
  rfl

/-- The exact ancestor and parameter data obtained from a single installed
    declaration. -/
def head {form : SignatureLexicalTypeClosure.TypeForm middle.total}
    {bound : Site R.paths (middle.bind form)} (step : Installation mid form bound) : Frame mid bound :=
  ⟨step.restriction.functor, step.arity.map, (forgetChange middle form).rename.change,
    Map.identityMap middle.base, Nat.succ⟩

theorem extend_read {form : SignatureLexicalTypeClosure.TypeForm middle.total}
    {bound : Site R.paths (middle.bind form)} (prior : Replay start mid) (step : Installation mid form bound) :
    read (prior.extend step) = (read prior).thenMap (head step) :=
  rfl

/-- The strict underlying selected-proof graph map of these coordinates. -/
def graph (frame : Frame start finish) (X : R.models.Obj) :
    FamilyMap (terminalAt finish.input X).projection
      (terminalAt start.input (frame.ancestor.obj X)).projection (frame.arity X) :=
  graphMap (frame.arity X)

theorem graph_then (first : Frame start mid) (next : Frame mid finish) (X : R.models.Obj) :
    (first.thenMap next).graph X =
      (next.graph X).thenFamily (first.graph (next.ancestor.obj X)) :=
  rfl

end Frame

section Tape

variable {host : Host.{u}} {written suffix : RawSignature}
  (firstTape : Tape host start written mid) (nextTape : Tape host mid suffix finish)

/-- Running the original replay over a concatenated written tape is
    exactly continuing its accumulator at the reached checkpoint. -/
theorem replayFrom_append (prior : Replay stop start) :
    (firstTape.append nextTape).replayFrom prior =
      nextTape.replayFrom (firstTape.replayFrom prior) := by
  induction firstTape with
  | nil _ => rfl
  | cons head rest ih => exact ih nextTape (prior.extend head.installation)

/-- The independently computed suffix coordinates compose with the
    earlier accumulator. Dependence on the chosen model ancestors is
    included in the equality. -/
theorem replayFrom_frame (tape : Tape host mid suffix finish) :
    ∀ {E : Prefix B} {scope : Scope.{u}} {origin : Site E.paths scope} (prior : Replay origin mid),
      Frame.read (tape.replayFrom prior) = (Frame.read prior).thenMap (Frame.read tape.replay) := by
  induction tape with
  | nil _ => intro E scope origin prior; rfl
  | cons head rest ih =>
    intro E scope origin prior
    change Frame.read (rest.replayFrom (prior.extend head.installation)) =
      (Frame.read prior).thenMap (Frame.read (rest.replayFrom ((Replay.identity _).extend head.installation)))
    rw [ih (prior.extend head.installation), ih ((Replay.identity _).extend head.installation)]
    rfl

theorem frame_append :
    Frame.read (firstTape.append nextTape).replay =
      (Frame.read firstTape.replay).thenMap (Frame.read nextTape.replay) :=
  (congrArg Frame.read (replayFrom_append firstTape nextTape (Replay.identity start))).trans
    (replayFrom_frame nextTape firstTape.replay)

/-- The actual combined graph map and the independently constructed
    two graph maps have the same value after identifying their exact
    earlier model ancestors. -/
theorem compare_append (X : R.models.Obj) :
    HEq (compare (firstTape.append nextTape).replay X).value
      ((compare nextTape.replay X).value.thenMap
        (compare firstTape.replay (nextTape.replay.restriction.functor.obj X)).value) := by
  change HEq ((Frame.read (firstTape.append nextTape).replay).graph X).value _
  rw [frame_append firstTape nextTape, Frame.graph_then]
  rfl

/-- The whole Cartesian family map is also the exact composite after
    identifying these same selected ancestors and arities. -/
theorem compare_family_append (X : R.models.Obj) :
    HEq (compare (firstTape.append nextTape).replay X)
      ((compare nextTape.replay X).thenFamily
        (compare firstTape.replay (nextTape.replay.restriction.functor.obj X))) := by
  change HEq ((Frame.read (firstTape.append nextTape).replay).graph X) _
  rw [frame_append firstTape nextTape, Frame.graph_then]
  rfl

variable {writtenRequest : Written} (before : Checked host first writtenRequest)
  (midCheck : Replayed (target := host) firstTape.replay.move before)
  (endCheck : Replayed (target := host) nextTape.replay.move midCheck.checked)
  (direct : Replayed (target := host) (firstTape.append nextTape).replay.move before)

theorem lexical_append :
    (firstTape.append nextTape).replay.move.rename.change =
      nextTape.replay.move.rename.change.thenMap firstTape.replay.move.rename.change :=
  congrArg Frame.lexical (frame_append firstTape nextTape)

/-- Independently rechecking the combined and the split suffixes
    returns the same whole proof line at every final generalized input. -/
theorem checked_whole_append :
    checkedWhole direct.checked.call = checkedWhole endCheck.checked.call :=
  (checkedWhole_replays (firstTape.append nextTape).replay.move before direct).trans
    ((congrArg (fun change => change.thenMap (checkedWhole before.call)) (lexical_append firstTape nextTape)).trans
      ((congrArg nextTape.replay.move.rename.change.thenMap
        (checkedWhole_replays firstTape.replay.move before midCheck).symm).trans
        (checkedWhole_replays nextTape.replay.move midCheck.checked endCheck).symm))

/-- This equality compares the actual whole classifier read from the two
    final selected proof graphs. -/
theorem graph_whole_append (X : R.models.Obj) :
    (reader direct.checked.call (finish.chart X)).value.thenMap (binderWhole direct.checked.call.first.name) =
      (reader endCheck.checked.call (finish.chart X)).value.thenMap (binderWhole endCheck.checked.call.first.name) :=
  (reader_whole direct.checked.call (finish.chart X)).trans
    ((congrArg ((terminalAt finish.input X).projection.thenMap (finish.chart X)).thenMap
      (checked_whole_append firstTape nextTape before midCheck endCheck direct)).trans
      (reader_whole endCheck.checked.call (finish.chart X)).symm)

/-- The original based proof is fixed by either sequence of actual
    pointed reader maps. This retains its earlier lexical context as
    well as every coordinate of its identity line. -/
theorem based_append :
    direct.checked.call.selected.arguments.identity.thenMap
      (pointed (firstTape.append nextTape).replay.move before direct).basedMap =
    (endCheck.checked.call.selected.arguments.identity.thenMap
      (pointed nextTape.replay.move midCheck.checked endCheck).basedMap).thenMap
        (pointed firstTape.replay.move before midCheck).basedMap :=
  (proof_replays (firstTape.append nextTape).replay.move before direct).trans
    ((congrArg (fun change => change.thenMap before.call.selected.arguments.identity) (lexical_append firstTape nextTape)).trans
      ((congrArg nextTape.replay.move.rename.change.thenMap
        (proof_replays firstTape.replay.move before midCheck).symm).trans
        (congrArg (fun argument => argument.thenMap (pointed firstTape.replay.move before midCheck).basedMap)
          (proof_replays nextTape.replay.move midCheck.checked endCheck).symm)))

/-- The original complete anchored request, including the next whole
    line, has the same readback after the split and combined checks. -/
theorem request_append :
    (argument direct.checked).thenMap (requestMap (firstTape.append nextTape).replay.move before direct) =
    ((argument endCheck.checked).thenMap (requestMap nextTape.replay.move midCheck.checked endCheck)).thenMap
      (requestMap firstTape.replay.move before midCheck) :=
  (argument_replays (firstTape.append nextTape).replay.move before direct).trans
    ((congrArg (fun change => change.thenMap (argument before)) (lexical_append firstTape nextTape)).trans
      ((congrArg nextTape.replay.move.rename.change.thenMap
        (argument_replays firstTape.replay.move before midCheck).symm).trans
        (congrArg (fun argument => argument.thenMap (requestMap firstTape.replay.move before midCheck))
          (argument_replays nextTape.replay.move midCheck.checked endCheck).symm)))

end Tape

end
end NatCubical.Glue.Sections.SignatureNativeWrittenProofGraphComposition
