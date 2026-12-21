import CubicalSignatureNativePrefixPathSquareAction
import CubicalSignatureNativePrefixUniversePathSquareMarks

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniversePathSquareAction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativePrefixPathSquareAction (Action Square)
open SignatureNativePrefixUniverseModels (Model Arrow)
open SignatureNativePrefixUniverseShapes (declaredTotal weaken)
open SignatureNativePrefixUniversePathSquareMarks (matchingUniform)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths}
  (action : Action old) (arity : Generated old.paths S)

private abbrev new := old.adjoinUniverse S

variable {X Y U V : Model S} {f : Arrow X Y} {g : Arrow U V}

private def drop (square : Square (new (S := S)) f g) : Square old f.old g.old :=
  ⟨square.source.old, square.target.old, congrArg Arrow.old square.commutes⟩

private def raw (square : Square (new (S := S)) f g) :
    SignatureNativePrefixUniversePathSquares.Square (f := f) (g := g) square.source square.target :=
  let underlying := drop square
  ⟨action.map underlying, action.left underlying, action.right underlying,
    action.generatedMotion underlying arity⟩

/-- An actual universe extension inherits the full strict path-square
    action. Its new original mark fills the actual relative square in
    the selected arity while retaining the inherited old mark. -/
def adjoinUniverse : Action (new (S := S)) where
  map square := (raw action arity square).lift square.commutes
  left square := (raw action arity square).lift_left square.commutes
  right square := (raw action arity square).lift_right square.commutes
  graph square := (raw action arity square).lift_graph square.commutes (action.graph (drop square))
  identity f := SignatureNativePrefixUniversePathSquares.Square.lift_identity
    (raw action arity (Square.identity (P := new (S := S)) f))
    (Square.identity (P := new (S := S)) f).commutes (action.identity f.old)
  compose first next := ((raw action arity first).lift_then first.commutes
    (raw action arity next) next.commutes (raw action arity (first.thenDo next))
    (first.thenDo next).commutes (action.compose (drop first) (drop next)).symm).symm
  index square := action.index (drop square)
  total square := action.total (drop square)
  map_marked square marked fib :=
    ⟨action.map_marked (drop square) marked.1 fib.1,
      ⟨matchingUniform (raw action arity square) square.commutes (Classical.choice marked.2) fib.2⟩⟩

/-- The introduced whole family reads the exact new path-square motion. -/
theorem declared_motion (square : Square (new (S := S)) f g) :
    Compatible f g square.target ((adjoinUniverse action arity).map square) (declaredTotal S) :=
  (raw action arity square).declaredTotal_compatible square.commutes

theorem weakened_motion (square : Square (new (S := S)) f g) {T : Shape old.paths}
    (fit : Compatible f.old g.old square.target.old (action.map (drop square)) T) :
    Compatible f g square.target ((adjoinUniverse action arity).map square) (weaken S T) :=
  (raw action arity square).weaken_compatible square.commutes fit

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniversePathSquareAction
