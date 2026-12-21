import CubicalSignatureNativePrefixMarkCancellation
import CubicalSignatureNativeJointRoofMarkedFactor
import CubicalSignatureNativeDependentMatchingCancellation

namespace NatCubical.Glue.Sections.SignatureNativePrefixAmbientPathMarking

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPathSquareAction (Action Square)
open SignatureNativePrefixMarkCancellation (Cancel)
open SignatureNativeJointRoofMarkedFactor (AmbientRight)
open SignatureNativeGuardedPrefixPaths (Evaluation)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixGuardedEndpoints (Rule TerminalFibres adjoin)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

/-- The actual upper evaluation of a marked map inherits the mark
    from the corresponding action on its target identity path. -/
theorem rightMarkedOfMarked (action : Action P)
    (upperIdentity : ∀ X, P.Marked (P.paths (P.models.id X)).right)
    {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f) :
    P.Marked (P.paths f).right := by
  let square : Square P f (P.models.id Y) := ⟨f, P.models.id Y, rfl⟩
  have lifted := action.map_marked square marked (P.markedFib (P.identityMarked Y))
  have composed := P.composeMarked lifted (upperIdentity Y)
  exact (congrArg (fun move => P.Marked move)
    ((action.right square).trans (P.models.then_id (P.paths f).right))).mp composed

/-- Under any actual marked triangle, first obtain the composite
    upper mark by the strict path square, then cancel along the
    original chosen right fibration. -/
theorem ofAction (cancel : Cancel P) (action : Action P)
    (upperIdentity : ∀ X, P.Marked (P.paths (P.models.id X)).right) :
    AmbientRight P := by
  intro X Y Z f after composite marked
  let square : Square P f (P.models.thenDo f after) :=
    ⟨P.models.id X, after, (P.models.id_then _).symm⟩
  have lifted := action.map_marked square (P.identityMarked X) (P.markedFib marked)
  have composed := P.composeMarked lifted (rightMarkedOfMarked action upperIdentity (P.models.thenDo f after) composite)
  exact cancel (P.paths f).right after ((congrArg (fun move => P.Marked move) (action.right square)).mp composed)
    marked (P.rightFib f)

theorem nativeCancel (B : Context.{u}) : Cancel (Prefix.native B) :=
  SignatureNativeDependentMatchingCancellation.cancelMarked

theorem native (B : Context.{u}) : AmbientRight (Prefix.native B) :=
  SignatureNativeDependentMatchingCancellation.ambientRightMarked

/-- The condition follows for an actual declared universe once its
    full marked path-square action and upper identity mark are given. -/
theorem adjoinUniverse {S : Shape P.paths} (oldCancel : Cancel P)
    (action : Action (P.adjoinUniverse S))
    (upperIdentity : ∀ X, (P.adjoinUniverse S).Marked ((P.adjoinUniverse S).paths ((P.adjoinUniverse S).models.id X)).right) :
    AmbientRight (P.adjoinUniverse S) :=
  ofAction (SignatureNativePrefixMarkCancellation.adjoinUniverse oldCancel) action upperIdentity

/-- Both lifted path legs and both original marks read back to precisely
    the old layer for an ordinary guarded cell. -/
theorem guard (prior : AmbientRight P) (rule : SignatureNativeGuardedCellModels.Rule P.carrier)
    (evaluate : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), Evaluation rule (P.paths f)) :
    AmbientRight (P.guard rule evaluate) :=
  fun f g composite marked => prior f.old g.old composite marked

/-- Guard installation on an evaluated endpoint also preserves the
    actual marked triangle condition. -/
theorem endpointGuard (prior : AmbientRight P)
    {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
    (rule : Rule entry motion) (names : Naming entry motion) (fibres : TerminalFibres rule P.terminal.obj)
    (base : P.Supported D) (output : EndpointSupport P entry) :
    AmbientRight (adjoin rule names fibres base output) :=
  fun f g composite marked => prior f.old g.old composite marked

end
end NatCubical.Glue.Sections.SignatureNativePrefixAmbientPathMarking
