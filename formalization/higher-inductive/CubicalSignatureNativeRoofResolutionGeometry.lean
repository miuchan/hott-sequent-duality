import CubicalSignatureNativeJointRoofMarkedFactor
import CubicalSignatureNativePrefixAmbientPathMarking
import CubicalSignatureNativePrefixIdentityReversal
import CubicalSignatureNativePrefixUniversePathSquareAction
import CubicalSignatureNativeJointIdentityPathKan
import CubicalSignatureNativeUniverseJointIdentityPathKan
import CubicalSignatureNativeGuardedJointIdentityPathKan
import CubicalSignatureNativeCodeLinePathSquareAction
import CubicalSignatureNativeCodeLineIdentityReversal
import CubicalSignatureNativeCodeLineMarkCancellation
import CubicalSignatureNativeCodeLineJointIdentityPathKan

namespace NatCubical.Glue.Sections.SignatureNativeRoofResolutionGeometry

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixPathSquareAction (Action Square)
open SignatureNativePrefixIdentityReversal (Reversals)
open SignatureNativePrefixIdentityPathAction (path)
open SignatureNativePrefixMarkCancellation (Cancel)
open SignatureNativeJointRoofMarkedFactor (AmbientRight)
open SignatureNativeJointRoofReplacement (identityPath identityJoint Reedy)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule TerminalFibres adjoin)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeGeneratedPathReversal (Reverses)
open SignatureNativePrefixEndpointTotals (ofExact)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)

universe u

noncomputable section

variable {B : Context.{u}}

/-- Earlier geometry consists of the original complete path squares,
    right cancellation of marks, and the selected joint identity fibration. -/
structure Geometry (P : Prefix B) where
  square : Action P
  cancellation : Cancel P
  reversal : Reversals P
  joint : ∀ X : P.models.Obj, P.Fibration (identityJoint P X)

def native (B : Context.{u}) : Geometry (Prefix.native B) :=
  ⟨SignatureNativePrefixPathSquareAction.native B,
    SignatureNativePrefixAmbientPathMarking.nativeCancel B,
    SignatureNativePrefixIdentityReversal.native B, SignatureNativeJointIdentityPathKan.identityFibration⟩

variable {P : Prefix B} (geometry : Geometry P)

include geometry in
theorem upperIdentity (X : P.models.Obj) : P.Marked (identityPath P X).right := by
  change P.Marked (SignatureNativePrefixIdentityPathAction.path P X).right
  rw [← geometry.reversal.left X]
  exact P.composeMarked
    (P.isoMarked (f := geometry.reversal.flip X)
      ⟨geometry.reversal.flip X, geometry.reversal.involutive X, geometry.reversal.involutive X⟩)
    (P.leftMarked (P.models.id X))

include geometry in
theorem ambientRight : AmbientRight P :=
  SignatureNativePrefixAmbientPathMarking.ofAction geometry.cancellation geometry.square (upperIdentity geometry)

/-- The square on an actual arrow between the two identity diagrams. -/
def reflexiveSquare {X Y : P.models.Obj} (f : P.models.Hom X Y) : Square P (P.models.id X) (P.models.id Y) :=
  ⟨f, f, (P.models.id_then f).trans (P.models.then_id f).symm⟩

/-- Restrict the original complete square action to identity paths,
    retaining the actual upper evaluation mark. -/
def identities : SignatureNativePrefixIdentityPathAction.Action P where
  move f := geometry.square.map (reflexiveSquare f)
  left f := geometry.square.left (reflexiveSquare f)
  right f := geometry.square.right (reflexiveSquare f)
  graph f := geometry.square.graph (reflexiveSquare f)
  identity X := geometry.square.identity (P.models.id X)
  compose f g := geometry.square.compose (reflexiveSquare f) (reflexiveSquare g)
  index f := geometry.square.index (reflexiveSquare f)
  total f := geometry.square.total (reflexiveSquare f)
  upperMarked := upperIdentity geometry

/-- The joint resolution geometry is preserved by an actual supported
    universe declaration at a generated earlier arity. -/
def universeStep {S : Shape P.paths} (arity : Generated P.paths S) : Geometry (P.adjoinUniverse S) where
  square := SignatureNativePrefixUniversePathSquareAction.adjoinUniverse geometry.square arity
  cancellation := SignatureNativePrefixMarkCancellation.adjoinUniverse geometry.cancellation
  reversal := SignatureNativePrefixIdentityReversal.adjoinUniverse geometry.reversal arity
  joint X := SignatureNativeUniverseJointIdentityPathKan.identityFibration X (P.generated_supported arity) (geometry.joint X.old)

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}
  (input : Generated P.paths rule.input)
  (resultSquare : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    Compatible f g square.target (geometry.square.map square) (total entry motion))
  (resultReverse : ∀ X, Reverses (P.models.id X) (geometry.reversal.flip X) (total entry motion))
  (names : Naming entry motion) (terminal : TerminalFibres rule P.terminal.obj)
  (base : P.Supported D) (support : EndpointSupport P entry)

/-- An installed guarded field inherits the old tests and exact joint
    product. Its own path squares and reversal preserve the whole field. -/
def guardStep : Geometry (adjoin rule names terminal base support) where
  square := geometry.square.adjoinGuardOfCompatible (fun square => geometry.square.generatedMotion square input)
    resultSquare names terminal base support
  cancellation := SignatureNativePrefixMarkCancellation.endpointGuard geometry.cancellation rule names terminal base support
  reversal := SignatureNativePrefixIdentityReversal.adjoinGuard geometry.reversal input resultReverse names terminal base support
  joint X := SignatureNativeGuardedJointIdentityPathKan.endpointGuard rule names terminal base support X (geometry.joint X.old)

section CodeLine

variable {S : Shape P.paths} {ends : Bool → Endpoint S} (generated : Generated P.paths S)
  (checked : Endpoints P ends)
  (endpointSquares : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V}
    (square : Square P f g) side,
    Compatible f g square.target (geometry.square.map square) (total (ends side) (ofExact (ends side) (checked.paths side))))
  (endpointReversals : ∀ X side, Reverses (P.models.id X) (geometry.reversal.flip X)
    (total (ends side) (ofExact (ends side) (checked.paths side))))

/-- The actual repaired code-line layer inherits the full marked path
    action, cancellation, signed reversal and joint identity fibration. -/
def codeLineStep : Geometry (SignatureNativeMixedCodeLineEvaluated.adjoin P checked) where
  square := SignatureNativeCodeLinePathSquareAction.installGenerated geometry.square checked endpointSquares generated
  cancellation := SignatureNativeCodeLineMarkCancellation.repaired geometry.cancellation checked
  reversal := SignatureNativeCodeLineIdentityReversal.reversals geometry.reversal generated checked endpointReversals
  joint X := SignatureNativeCodeLineJointIdentityPathKan.repaired X checked (geometry.joint X.old)

end CodeLine

end
end NatCubical.Glue.Sections.SignatureNativeRoofResolutionGeometry
