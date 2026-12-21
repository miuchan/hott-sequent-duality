import CubicalSignatureNativePrefixIdentityPathAction
import CubicalSignatureNativePrefixUniversePathSquares

namespace NatCubical.Glue.Sections.SignatureNativeUniverseIdentityPathAction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativePrefixIdentityPathAction (Action path generatedMotion)
open SignatureNativePrefixUniverseModels (Arrow)
open SignatureNativePrefixUniversePathSquares (Square)
open SignatureNativePrefixUniverseShapes (declaredTotal weaken)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {arity : Shape old.paths}
  (action : Action old) (generated : Generated old.paths arity)

private abbrev new := old.adjoinUniverse arity

private theorem identitySquare {X Y : (new (old := old) (arity := arity)).models.Obj}
    (f : (new (old := old) (arity := arity)).models.Hom X Y) : (Arrow.id X).thenMap f = f.thenMap (Arrow.id Y) :=
  ((new (old := old) (arity := arity)).models.id_then f).trans ((new (old := old) (arity := arity)).models.then_id f).symm

private def square {X Y : (new (old := old) (arity := arity)).models.Obj}
    (f : (new (old := old) (arity := arity)).models.Hom X Y) :
    Square (f := Arrow.id X) (g := Arrow.id Y) f f :=
  ⟨action.move f.old, action.left f.old, action.right f.old, generatedMotion action generated f.old⟩

/-- Every original universe-model arrow acts on its actual complete
    reflexive path, after acting on the selected earlier arity. -/
def move {X Y : (new (old := old) (arity := arity)).models.Obj} (f : (new (old := old) (arity := arity)).models.Hom X Y) :
    (new (old := old) (arity := arity)).models.Hom (path (new (old := old) (arity := arity)) X).apex
      (path (new (old := old) (arity := arity)) Y).apex :=
  (square action generated f).lift (identitySquare f)

theorem declared_motion {X Y : (new (old := old) (arity := arity)).models.Obj}
    (f : (new (old := old) (arity := arity)).models.Hom X Y) :
    Compatible ((new (old := old) (arity := arity)).models.id X) ((new (old := old) (arity := arity)).models.id Y) f
      (move action generated f) (declaredTotal arity) :=
  (square action generated f).declaredTotal_compatible (identitySquare f)

theorem weakened_motion {S : Shape old.paths} {X Y : (new (old := old) (arity := arity)).models.Obj}
    (f : (new (old := old) (arity := arity)).models.Hom X Y)
    (fit : Compatible (old.models.id X.old) (old.models.id Y.old) f.old (action.move f.old) S) :
    Compatible ((new (old := old) (arity := arity)).models.id X) ((new (old := old) (arity := arity)).models.id Y) f
      (move action generated f) (weaken arity S) :=
  (square action generated f).weaken_compatible (identitySquare f) fit

/-- Once the actual upper identity projections have their original
    marks, the declared-universe extension inherits the path action. -/
def actionWithUpper
    (upper : ∀ X, (new (old := old) (arity := arity)).Marked (path (new (old := old) (arity := arity)) X).right) :
    Action (new (old := old) (arity := arity)) where
  move := move action generated
  left f := (square action generated f).lift_left (identitySquare f)
  right f := (square action generated f).lift_right (identitySquare f)
  graph f := (square action generated f).lift_graph (identitySquare f) (action.graph f.old)
  identity X := Square.lift_identity (square action generated (Arrow.id X))
    (identitySquare (Arrow.id X)) (action.identity X.old)
  compose f g := (Square.lift_then (square action generated f) (identitySquare f) (square action generated g)
    (identitySquare g) (square action generated (f.thenMap g)) (identitySquare (f.thenMap g))
    (action.compose f.old g.old).symm).symm
  index f := action.index f.old
  total f := action.total f.old
  upperMarked := upper

end
end NatCubical.Glue.Sections.SignatureNativeUniverseIdentityPathAction
