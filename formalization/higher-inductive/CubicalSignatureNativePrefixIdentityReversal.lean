import CubicalSignatureNativeUniverseIdentityPathAction
import CubicalSignatureNativePrefixUniversePathReversal
import CubicalSignatureNativeDependentPathReversal

namespace NatCubical.Glue.Sections.SignatureNativePrefixIdentityReversal

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape indices totals)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGeneratedPathReversal (Reverses generated)
open SignatureNativePrefixIdentityPathAction (Action path)
open SignatureNativeUniverseIdentityPathAction (actionWithUpper)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow TerminalFibres adjoin)

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B)

/-- Actual involutions of the identity paths preserve the native
    coordinates and reverse their full trajectories. -/
structure Reversals where
  flip : ∀ X, P.models.Hom (path P X).apex (path P X).apex
  involutive : ∀ X, P.models.thenDo (flip X) (flip X) = P.models.id (path P X).apex
  left : ∀ X, P.models.thenDo (flip X) (path P X).left = (path P X).right
  index : ∀ X, Reverses (P.models.id X) (flip X) (indices P.paths)
  total : ∀ X, Reverses (P.models.id X) (flip X) (totals P.paths)

open SignatureNativeDependentPathReversal (reverse reverse_involutive reverse_left reverse_indexTrajectory reverse_totalTrajectory)

def native (B : Context.{u}) : Reversals (Prefix.native B) :=
  ⟨reverse, reverse_involutive, reverse_left, reverse_indexTrajectory, reverse_totalTrajectory⟩

variable {P} (reversal : Reversals P)

theorem ofGenerated {S : Shape P.paths} (arity : Generated P.paths S) (X : P.models.Obj) :
    Reverses (P.models.id X) (reversal.flip X) S :=
  generated (reversal.index X) (reversal.total X) arity

section Universe

variable {S : Shape P.paths} (arity : Generated P.paths S)

private def universeReversal (X : (P.adjoinUniverse S).models.Obj) : SignatureNativePrefixUniversePathReversal.Reversal X :=
  ⟨reversal.flip X.old, reversal.involutive X.old, reversal.left X.old, ofGenerated reversal arity X.old⟩

/-- The original upper mark at a new universe follows from actual
    reversal, including reversal of its complete decoded path. -/
def universeAction (action : Action P) : Action (P.adjoinUniverse S) :=
  actionWithUpper action arity fun X => SignatureNativePrefixUniversePathReversal.upperMarked (universeReversal reversal arity X)

def adjoinUniverse : Reversals (P.adjoinUniverse S) where
  flip X := (universeReversal reversal arity X).lift
  involutive X := (universeReversal reversal arity X).lift_involutive
  left X := (universeReversal reversal arity X).lift_left
  index X := reversal.index X.old
  total X := reversal.total X.old

theorem declared_reverses (X : (P.adjoinUniverse S).models.Obj) :
    Reverses ((P.adjoinUniverse S).models.id X) ((adjoinUniverse reversal arity).flip X)
      (SignatureNativePrefixUniverseShapes.declaredTotal S) :=
  (universeReversal reversal arity X).declaredTotal_reverses

end Universe

section Guard

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}
  (input : Generated P.paths rule.input) (output : ∀ X, Reverses (P.models.id X) (reversal.flip X) (total entry motion))
  (names : Naming entry motion) (terminal : TerminalFibres rule P.terminal.obj)
  (base : P.Supported D) (support : EndpointSupport P entry)

private def guardedReversal (X : Model rule) : SignatureNativeGuardedPathReversal.Reversal X :=
  ⟨reversal.flip X.old, reversal.involutive X.old, reversal.left X.old, ofGenerated reversal input X.old, output X.old⟩

/-- Extending a guarded field preserves reversal when its actual
    decoded result motion can also be reversed. -/
def adjoinGuard : Reversals (adjoin rule names terminal base support) where
  flip X := (guardedReversal reversal input output X).lift names
  involutive X := Arrow.ext (reversal.involutive X.old)
  left X := (guardedReversal reversal input output X).lift_left names
  index X := reversal.index X.old
  total X := reversal.total X.old

end Guard

end
end NatCubical.Glue.Sections.SignatureNativePrefixIdentityReversal
