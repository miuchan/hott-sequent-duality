import CubicalSignatureNativeDependentPathSquareMarks
import CubicalSignatureNativeGuardedPathSquares
import CubicalSignatureNativeGeneratedPathSquares

namespace NatCubical.Glue.Sections.SignatureNativePrefixPathSquareAction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape indices totals)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGeneratedPathSquares (Compatible generated)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow TerminalFibres adjoin)

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B)

/-- A commutative square of arbitrary original arrows in the prefix. -/
structure Square {X Y U V : P.models.Obj} (f : P.models.Hom X Y) (g : P.models.Hom U V) where
  source : P.models.Hom X U
  target : P.models.Hom Y V
  commutes : P.models.thenDo f target = P.models.thenDo source g

namespace Square

variable {P} {X Y U V W Z : P.models.Obj}
  {f : P.models.Hom X Y} {g : P.models.Hom U V} {h : P.models.Hom W Z}

def identity (f : P.models.Hom X Y) : Square P f f :=
  ⟨P.models.id X, P.models.id Y, (P.models.then_id f).trans (P.models.id_then f).symm⟩

def thenDo (first : Square P f g) (next : Square P g h) : Square P f h where
  source := P.models.thenDo first.source next.source
  target := P.models.thenDo first.target next.target
  commutes := (P.models.assoc f first.target next.target).symm.trans
    ((congrArg (P.models.thenDo · next.target) first.commutes).trans
      ((P.models.assoc first.source g next.target).trans
        ((congrArg (P.models.thenDo first.source) next.commutes).trans
          (P.models.assoc first.source next.source h).symm)))

end Square

/-- The actual chosen prefix path acts on complete commutative
    squares, with its original base matching conditions retained. -/
structure Action where
  map : ∀ {X Y U V} {f : P.models.Hom X Y} {g : P.models.Hom U V},
    Square P f g → P.models.Hom (P.paths f).apex (P.paths g).apex
  left : ∀ {X Y U V} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    P.models.thenDo (map square) (P.paths g).left = P.models.thenDo (P.paths f).left square.source
  right : ∀ {X Y U V} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    P.models.thenDo (map square) (P.paths g).right = P.models.thenDo (P.paths f).right square.target
  graph : ∀ {X Y U V} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    P.models.thenDo (P.paths f).graph (map square) = P.models.thenDo square.source (P.paths g).graph
  identity : ∀ {X Y} (f : P.models.Hom X Y), map (Square.identity f) = P.models.id (P.paths f).apex
  compose : ∀ {X Y U V W Z} {f : P.models.Hom X Y} {g : P.models.Hom U V} {h : P.models.Hom W Z}
    (first : Square P f g) (next : Square P g h), map (first.thenDo next) = P.models.thenDo (map first) (map next)
  index : ∀ {X Y U V} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    Compatible f g square.target (map square) (indices P.paths)
  total : ∀ {X Y U V} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    Compatible f g square.target (map square) (totals P.paths)
  map_marked : ∀ {X Y U V} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    P.Marked square.source → P.Fibration square.target → P.Marked (map square)

open SignatureNativeDependentPathSquares (map map_left map_right map_graph map_id map_comp mapIndex_trajectory map_trajectory)
open SignatureNativeDependentPathSquareMarks (map_marked_of_fibration)

/-- Both kinds of original native lifting supply the full base action. -/
def native (B : Context.{u}) : Action (Prefix.native B) where
  map square := map square.source square.target square.commutes
  left square := map_left square.source square.target square.commutes
  right square := map_right square.source square.target square.commutes
  graph square := map_graph square.source square.target square.commutes
  identity f := map_id f (Square.identity (P := Prefix.native B) f).commutes
  compose first next := (map_comp first.source first.target first.commutes next.source next.target next.commutes
    (first.thenDo next).commutes).symm
  index square := mapIndex_trajectory square.source square.target square.commutes
  total square := map_trajectory square.source square.target square.commutes
  map_marked square := map_marked_of_fibration square.source square.target square.commutes

namespace Action

variable {P} (action : Action P)

/-- The exact compatibility of a generated arity follows from the
    actual simultaneous change of both native carrier trajectories. -/
theorem generatedMotion {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V}
    (square : Square P f g) {S : Shape P.paths} (witness : Generated P.paths S) :
    Compatible f g square.target (action.map square) S :=
  generated (action.index square) (action.total square) witness

section Guard

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}
  (input : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    Compatible f g square.target (action.map square) rule.input)
  (result : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    Compatible f g square.target (action.map square) (SignatureNativePrefixEndpointTotals.total entry motion))
  (names : Naming entry motion) (terminal : TerminalFibres rule P.terminal.obj)
  (base : P.Supported D) (support : EndpointSupport P entry)

private abbrev larger := adjoin rule names terminal base support

variable {X Y U V : Model rule} {f : Arrow X Y} {g : Arrow U V}

private def drop (square : Square (larger names terminal base support) f g) : Square P f.old g.old :=
  ⟨square.source.old, square.target.old, congrArg Arrow.old square.commutes⟩

private def guardSquare (square : Square (larger names terminal base support) f g) :
    SignatureNativeGuardedPathSquares.Square (f := f) (g := g) square.source square.target :=
  let underlying := drop names terminal base support square
  ⟨action.map underlying, action.left underlying, action.right underlying,
    input underlying, result underlying⟩

/-- The full action lifts through an installed guarded declaration.
    Each actual guarded model has the original old match, and both
    whole motion compatibility tests determine its new field. -/
def adjoinGuardOfCompatible : Action (larger names terminal base support) where
  map square := (guardSquare action input result names terminal base support square).lift names
  left square := (guardSquare action input result names terminal base support square).lift_left names
  right square := (guardSquare action input result names terminal base support square).lift_right names
  graph square := (guardSquare action input result names terminal base support square).lift_graph names
    (action.graph (drop names terminal base support square))
  identity f := Arrow.ext (action.identity f.old)
  compose first next := Arrow.ext (action.compose (drop names terminal base support first) (drop names terminal base support next))
  index square := action.index (drop names terminal base support square)
  total square := action.total (drop names terminal base support square)
  map_marked square marked fib := action.map_marked (drop names terminal base support square) marked fib

/-- Generated input expressions satisfy the whole path-square condition
    inherited by the installed guarded declaration. -/
def adjoinGuard (generatedInput : Generated P.paths rule.input) : Action (larger names terminal base support) :=
  adjoinGuardOfCompatible action (fun square => action.generatedMotion square generatedInput) result names terminal base support

end Guard
end Action

end
end NatCubical.Glue.Sections.SignatureNativePrefixPathSquareAction
