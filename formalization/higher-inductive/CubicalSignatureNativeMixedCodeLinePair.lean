import CubicalSignatureNativeMixedTelescope
import CubicalSignatureNativePrefixCodeLinePathLegs
import CubicalSignatureNativePrefixCodeLinePairPath
import CubicalSignatureNativePrefixCodeLinePairMarkedPullback

namespace NatCubical.Glue.Sections.SignatureNativeMixedCodeLinePair

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Model Arrow pairArity pairEndpoints secondArity)
open SignatureNativePrefixCodeLineLimits (PathReady)
open SignatureNativePrefixCodeLinePathLegs (Readings ready)
open SignatureNativePrefixCodeLinePairPath (pair_atEnd pair_lower pair_line pair_whole pair_upper_read pair_graph_read)
open SignatureNativePrefixCodeLinePullbacks (pairPrefix pairCone pairEndpointCone)
open SignatureNativePrefixCodeLinePairPullback (pairOperations pairPullback pairArityCone totalCone leftKan)
open SignatureNativePrefixCodeLinePairMarkedPullback (markedSupport pairMarkedOperations
  pairMarkedPullback pairMarkedPullback_left)
open SignatureNativeMixedCodeLineExtension (Incoming Marked Cones withCones)
open SignatureNativePrefixCodeLineTerminal (pair_unit)

universe u

noncomputable section

variable {B : Context.{u}} (before : Prefix B) (S : Shape before.paths) (supported : before.Supported S)

/-- Both signed restrictions of the actual whole mapping path are the
    actual selected paths of the preceding universes, including the graph. -/
theorem pathReady {X Y : Model (pairEndpoints S)} (f : Arrow X Y) : PathReady f :=
  ready f (pair_atEnd S f)
    ⟨pair_lower S f, pair_line S f, pair_whole S f, pair_upper_read S f, pair_graph_read S f⟩

/-- Only the endpoint-compatible operations on the repaired pullbacks
    are supplied. The path data and terminal are constructed. -/
structure Repairs where
  matching : ∀ {X Y Z : Model (pairEndpoints S)} (a : Arrow X Z) (b : Arrow Y Z)
    (fib : Incoming (pairPrefix before S) (pairEndpoints S) b),
    pairOperations before S a b fib.1 supported fib.2
  marked : ∀ {X Y Z : Model (pairEndpoints S)} (a : Arrow X Z) (b : Arrow Y Z)
    (mark : Marked (pairPrefix before S) (pairEndpoints S) b),
    pairMarkedOperations before S a b mark.1
      (markedSupport before S supported a.native.old.old.old b.native.old.old.old mark.1.1.1)
      (Classical.choice mark.2)

variable (repairs : Repairs before S supported)

def cones : Cones (pairPrefix before S) (pairEndpoints S) where
  matching a b fib :=
    let old := (pairPrefix before S).pullback a.native.old b.native.old fib.1
    let ops := repairs.matching a b fib
    let selected := pairPullback before S a b fib.1 supported fib.2 ops
    ⟨⟨selected, old.1.atIndex, old.1.atTotal⟩,
      ⟨⟨old.2, leftKan a b (pairCone before S a b fib.1) fib.2
        (pairArityCone before S a b fib.1 supported) (pairEndpointCone before S a b fib.1 supported) ops⟩,
        totalCone a b (pairCone before S a b fib.1) fib.2
          (pairArityCone before S a b fib.1 supported) (pairEndpointCone before S a b fib.1 supported) ops⟩⟩
  uniform a b mark :=
    let old := (pairPrefix before S).markedPullback a.native.old b.native.old mark.1
    let arity := markedSupport before S supported a.native.old.old.old b.native.old.old.old mark.1.1.1
    let operation := Classical.choice mark.2
    let ops := repairs.marked a b mark
    let selected := pairMarkedPullback before S a b mark.1 arity operation ops
    ⟨⟨selected, old.val.atIndex, old.val.atTotal⟩,
      pairMarkedPullback_left before S a b mark.1 arity operation ops⟩

def adjoin : Prefix B :=
  withCones (pairPrefix before S) (pairEndpoints S) (pair_unit before S)
    (pathReady before S) (cones before S supported repairs)

/-- Compile the actual two universe declarations and their code line into
    the common mixed telescope, with only the pullback repairs supplied. -/
def telescope : Telescope before (adjoin before S supported repairs) :=
  .sort S supported (.sort (secondArity S) (before.universe_weaken_supported supported)
    (.repairedCodeLine (pairEndpoints S) (pair_unit before S) (pathReady before S)
      (cones before S supported repairs) (.endAt _)))

theorem length : (telescope before S supported repairs).length = 3 := rfl

end
end NatCubical.Glue.Sections.SignatureNativeMixedCodeLinePair
