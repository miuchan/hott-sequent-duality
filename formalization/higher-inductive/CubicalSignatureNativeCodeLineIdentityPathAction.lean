import CubicalSignatureNativeExactCodeLinePathSquares
import CubicalSignatureNativeCodeLineIdentityReversal

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineIdentityPathAction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixIdentityPathAction (Action path generatedMotion)
open SignatureNativePrefixIdentityReversal (Reversals)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeGeneratedPathReversal (Reverses)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category)
open SignatureNativeMixedCodeLineEvaluated (Endpoints adjoin)
open SignatureNativePrefixEndpointTotals (ofExact total)
open SignatureNativePrefixCodeLinePathSquares (Square)
open SignatureNativeExactCodeLinePathSquares (motions lift lift_left lift_right lift_graph lift_trajectory lift_identity lift_then)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {ends : Bool → Endpoint S}
  (action : Action old) (arity : Generated old.paths S) (checked : Endpoints old ends)
  (signs : ∀ {X Y} (f : old.models.Hom X Y) side,
    Compatible (old.models.id X) (old.models.id Y) f (action.move f)
      (total (ends side) (ofExact (ends side) (checked.paths side))))

private abbrev next := adjoin old checked

private theorem identitySquare {X Y : Model ends} (f : Arrow X Y) :
    (Arrow.id X).thenMap f = f.thenMap (Arrow.id Y) :=
  ((category ends).id_then f).trans ((category ends).then_id f).symm

private def square {X Y : Model ends} (f : Arrow X Y) :
    Square (f := Arrow.id X) (g := Arrow.id Y) f f (motions checked.paths) :=
  ⟨action.move f.native.old, action.left f.native.old, action.right f.native.old, generatedMotion action arity f.native.old, signs f.native.old⟩

/-- Act on the original installed signed identity paths. This keeps the
    whole cylinder family and uses the two chosen exact endpoint charts. -/
def move {X Y : Model ends} (f : Arrow X Y) : (next checked).models.Hom
    (path (next checked) X).apex (path (next checked) Y).apex :=
  lift checked.paths (square action arity checked signs f) (identitySquare f)

variable (reversal : Reversals old)
  (reverses : ∀ (X : old.models.Obj) side, Reverses (old.models.id X) (reversal.flip X)
    (total (ends side) (ofExact (ends side) (checked.paths side))))

/-- The chosen checked code-line extension inherits the strict earlier
    path action and its original upper marks from the signed reversal. -/
def install : Action (next checked) where
  move := move action arity checked signs
  left f := lift_left checked.paths (square action arity checked signs f) (identitySquare f)
  right f := lift_right checked.paths (square action arity checked signs f) (identitySquare f)
  graph f := lift_graph checked.paths (square action arity checked signs f) (identitySquare f) (action.graph f.native.old)
  identity X := lift_identity checked.paths (square action arity checked signs (Arrow.id X))
    (identitySquare (Arrow.id X)) (action.identity X.old)
  compose f g := (lift_then checked.paths (square action arity checked signs f) (identitySquare f)
    (square action arity checked signs g) (identitySquare g) (square action arity checked signs (f.thenMap g))
    (identitySquare (f.thenMap g)) (action.compose f.native.old g.native.old).symm).symm
  index f := action.index f.native.old
  total f := action.total f.native.old
  upperMarked X := SignatureNativeCodeLineIdentityReversal.upperMarked reversal arity checked reverses X

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineIdentityPathAction
