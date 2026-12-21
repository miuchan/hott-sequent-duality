import CubicalSignatureNativeGeneratedPathSquares
import CubicalSignatureNativeGuardedPathSquares
import CubicalSignatureNativeGuardedWholeFieldPathMaps
import CubicalSignatureNativeDependentPathSquares
import CubicalSignatureNativeDependentPathReversal

namespace NatCubical.Glue.Sections.SignatureNativePrefixIdentityPathAction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape indices totals)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGeneratedPathSquares (Compatible generated)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow TerminalFibres adjoin)
open SignatureNativeGuardedWholeFieldPathMaps (Actions)

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B)

abbrev path (X : P.models.Obj) := P.paths (P.models.id X)

/-- Strict functoriality of the chosen identity paths, with the two
    native trajectories and the original upper mark retained. -/
structure Action where
  move : ∀ {X Y}, P.models.Hom X Y → P.models.Hom (path P X).apex (path P Y).apex
  left : ∀ {X Y} (f : P.models.Hom X Y), P.models.thenDo (move f) (path P Y).left = P.models.thenDo (path P X).left f
  right : ∀ {X Y} (f : P.models.Hom X Y), P.models.thenDo (move f) (path P Y).right = P.models.thenDo (path P X).right f
  graph : ∀ {X Y} (f : P.models.Hom X Y), P.models.thenDo (path P X).graph (move f) = P.models.thenDo f (path P Y).graph
  identity : ∀ X, move (P.models.id X) = P.models.id (path P X).apex
  compose : ∀ {X Y Z} (f : P.models.Hom X Y) (g : P.models.Hom Y Z),
    move (P.models.thenDo f g) = P.models.thenDo (move f) (move g)
  index : ∀ {X Y} (f : P.models.Hom X Y), Compatible (P.models.id X) (P.models.id Y) f (move f) (indices P.paths)
  total : ∀ {X Y} (f : P.models.Hom X Y), Compatible (P.models.id X) (P.models.id Y) f (move f) (totals P.paths)
  upperMarked : ∀ X, P.Marked (path P X).right

private theorem idSquare {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    P.models.thenDo (P.models.id X) f = P.models.thenDo f (P.models.id Y) :=
  (P.models.id_then f).trans (P.models.then_id f).symm

open SignatureNativeDependentPathSquares (map map_left map_right map_graph map_id map_comp mapIndex_trajectory map_trajectory)

/-- The actual native base has strictly functorial identity paths and
    a marked upper evaluation by its literal path reversal. -/
def native (B : Context.{u}) : Action (Prefix.native B) where
  move f := map f f (idSquare (Prefix.native B) f)
  left f := map_left f f (idSquare (Prefix.native B) f)
  right f := map_right f f (idSquare (Prefix.native B) f)
  graph f := map_graph f f (idSquare (Prefix.native B) f)
  identity X := map_id _ (idSquare (Prefix.native B) ((Prefix.native B).models.id X))
  compose f g := (map_comp f f (idSquare (Prefix.native B) f) g g (idSquare (Prefix.native B) g)
    (idSquare (Prefix.native B) ((Prefix.native B).models.thenDo f g))).symm
  index f := mapIndex_trajectory f f (idSquare (Prefix.native B) f)
  total f := map_trajectory f f (idSquare (Prefix.native B) f)
  upperMarked := SignatureNativeDependentPathReversal.upperMarked

variable {P} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}
  (action : Action P)

/-- A checked generated arity inherits the whole motion square from
    the original two carrier sorts. -/
theorem generatedMotion {S : Shape P.paths} (derived : Generated P.paths S) {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    Compatible (P.models.id X) (P.models.id Y) f (action.move f) S :=
  generated (action.index f) (action.total f) derived

variable (input : Generated P.paths rule.input)
  (result : ∀ {X Y} (f : P.models.Hom X Y), Compatible (P.models.id X) (P.models.id Y) f (action.move f) (total entry motion))

/-- The identity path action used by the strict guarded roof comparison
    is computed by the complete old trajectories. -/
def forRule : Actions rule where
  arrow f := ⟨action.move f, action.left f, action.right f, generatedMotion action input f, result f⟩
  identity := action.identity
  compose := action.compose
  upperMarked := action.upperMarked

section Guard

variable (names : Naming entry motion) (terminal : TerminalFibres rule P.terminal.obj)
  (base : P.Supported D) (support : EndpointSupport P entry)

private abbrev larger := adjoin rule names terminal base support

private def square {X Y : Model rule} (f : Arrow X Y) :
    SignatureNativeGuardedPathSquares.Square (f := Arrow.id X) (g := Arrow.id Y) f f :=
  ⟨action.move f.old, action.left f.old, action.right f.old, generatedMotion action input f.old, result f.old⟩

/-- Extend the same strict path action through an installed guarded
    field, using the literal cap and trajectory in that guarded model. -/
def adjoinGuard : Action (larger names terminal base support) where
  move f := (square action input result f).lift names
  left f := (square action input result f).lift_left names
  right f := (square action input result f).lift_right names
  graph f := (square action input result f).lift_graph names (action.graph f.old)
  identity X := Arrow.ext (action.identity X.old)
  compose f g := Arrow.ext (action.compose f.old g.old)
  index f := action.index f.old
  total f := action.total f.old
  upperMarked X := action.upperMarked X.old

end Guard

end
end NatCubical.Glue.Sections.SignatureNativePrefixIdentityPathAction
