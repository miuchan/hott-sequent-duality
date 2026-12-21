import CubicalSignatureNativePrefixPathSquareAction
import CubicalSignatureNativePrefixUniversePathSquareMarks
import CubicalSignatureNativeExactCodeLinePathSquares
import CubicalSignatureNativeMixedCodeLineEvaluated

namespace NatCubical.Glue.Sections.SignatureNativeCodeLinePathSquareAction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativePrefixPathSquareAction (Action Square)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeMixedCodeLineEvaluated (Endpoints adjoin)
open SignatureNativePrefixCodeLineEndpointPaths (ready)
open SignatureNativePrefixEndpointTotals (ofExact total)
open SignatureNativeExactCodeLinePathSquares
  (motions rawSquare lift lift_left lift_right lift_graph lift_trajectory lift_identity lift_then)
open SignatureNativePrefixUniversePathSquareMarks (matchingUniform)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {ends : Bool → Endpoint S}
  (action : Action old) (checked : Endpoints old ends)

private abbrev new := adjoin old checked

variable {X Y U V : Model ends} {f : Arrow X Y} {g : Arrow U V}

def previous (square : Square (new checked) f g) : Square old f.native.old g.native.old :=
  ⟨square.source.native.old, square.target.native.old, congrArg (fun arrow => arrow.native.old) square.commutes⟩

variable (arity : ∀ {X Y U V : old.models.Obj} {f : old.models.Hom X Y} {g : old.models.Hom U V}
    (square : Square old f g), Compatible f g square.target (action.map square) S)
  (signs : ∀ {X Y U V : old.models.Obj} {f : old.models.Hom X Y} {g : old.models.Hom U V}
    (square : Square old f g) (side : Bool), Compatible f g square.target (action.map square)
      (total (ends side) (ofExact (ends side) (checked.paths side))))

private def chosen (square : Square (new checked) f g) :
    SignatureNativePrefixCodeLinePathSquares.Square (f := f) (g := g) square.source square.target (motions checked.paths) :=
  let oldSquare := previous checked square
  ⟨action.map oldSquare, action.left oldSquare, action.right oldSquare, arity oldSquare, signs oldSquare⟩

/-- The literal repaired code-line extension inherits the full strict
    path-square action. Its cylinder matching lift uses the actual
    universe square on the unchanged whole chosen paths. -/
def install : Action (new checked) where
  map square := lift checked.paths (chosen action checked arity signs square) square.commutes
  left square := lift_left checked.paths (chosen action checked arity signs square) square.commutes
  right square := lift_right checked.paths (chosen action checked arity signs square) square.commutes
  graph square := lift_graph checked.paths (chosen action checked arity signs square) square.commutes
    (action.graph (previous checked square))
  identity f := lift_identity checked.paths (chosen action checked arity signs (Square.identity (P := new checked) f))
    (Square.identity (P := new checked) f).commutes (action.identity f.native.old)
  compose first next := (lift_then checked.paths (chosen action checked arity signs first) first.commutes
    (chosen action checked arity signs next) next.commutes (chosen action checked arity signs (first.thenDo next))
    (first.thenDo next).commutes (action.compose (previous checked first) (previous checked next)).symm).symm
  index square := action.index (previous checked square)
  total square := action.total (previous checked square)
  map_marked square marked fib :=
    ⟨action.map_marked (previous checked square) marked.1 fib.1,
      ⟨matchingUniform (rawSquare checked.paths (chosen action checked arity signs square))
        (congrArg Arrow.native square.commutes) (Classical.choice marked.2) fib.2⟩⟩

abbrev wholeTotal : Shape (new checked).paths := SignatureNativeMixedCodeLineExtension.wholeTotalWith old ends checked.unitEnds
  (fun f => ready f checked.paths)
  (SignatureNativePrefixCodeLineMatchingGlue.cones old ends checked.arity checked.matching checked.kan)

/-- The declared total of the repaired line reads the complete target
    trajectory of this strict path square. -/
theorem whole_motion (square : Square (new checked) f g) :
    Compatible f g square.target ((install action checked arity signs).map square) (wholeTotal checked) :=
  lift_trajectory checked.paths (chosen action checked arity signs square) square.commutes

def installGenerated (generated : Generated old.paths S) : Action (new checked) :=
  install action checked (fun square => action.generatedMotion square generated) signs

end
end NatCubical.Glue.Sections.SignatureNativeCodeLinePathSquareAction
