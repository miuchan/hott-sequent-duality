import CubicalSignatureNativePrefixCodeLinePathSquares
import CubicalSignatureNativePrefixPathSquareAction
import CubicalSignatureNativePrefixUniversePathSquareMarks

namespace NatCubical.Glue.Sections.SignatureNativeNamedCodeLinePathSquareAction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativePrefixPathSquareAction (Action Square)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativeMixedCodeLineNamedExtension (TerminalChoice withNamed wholeTotal)
open SignatureNativeMixedCodeLineExtension (Cones)
open SignatureNativePrefixCodeLineNamedPathComparison (realigned displayIso)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativePrefixUniversePathSquareMarks (matchingUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {ends : Bool → Endpoint S}
  (motion : ∀ side, Motions (ends side)) (named : ∀ side, Naming (ends side) (motion side))

abbrev NamedSquare {X Y U V : Model ends} (f : Arrow X Y) (g : Arrow U V) (a : Arrow X U) (b : Arrow Y V) :=
  SignatureNativePrefixCodeLinePathSquares.Square (f := f) (g := g) a b motion

section Geometry

variable {motion named}
variable {X Y U V : Model ends} {f : Arrow X Y} {g : Arrow U V} {a : Arrow X U} {b : Arrow Y V}
  (square : NamedSquare motion f g a b) (commutes : f.thenMap b = a.thenMap g)

private abbrev rawSquare : SignatureNativePrefixUniversePathSquares.Square (f := f.native) (g := g.native) a.native b.native :=
  ⟨square.old, square.atSource, square.atTarget, square.cylinder_compatible⟩

private abbrev raw := (rawSquare square).lift (congrArg Arrow.native commutes)
private abbrev adjusted := (square.lift commutes named).native

variable (named)

private def matchingRead : Map (matchingTarget (adjusted square commutes (named := named)))
    (matchingTarget (raw square commutes)) where
  apply point := ⟨((displayIso g motion named).backward.apply point.val.1, point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext ((displayIso g motion named).backward.natural point.val.1 sub) rfl)

private def matchingName : Map (matchingTarget (raw square commutes))
    (matchingTarget (adjusted square commutes (named := named))) where
  apply point := ⟨((displayIso g motion named).forward.apply point.val.1, point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext ((displayIso g motion named).forward.natural point.val.1 sub) rfl)

/-- The realigned matching map retains the original square's lift
    operation through both actual charts over the same cylinder arity. -/
def namedUniform (sourceUniform : UniformFillers (over := matchingMap a.native) Cofibrations.original)
    (targetKan : Kan Cofibrations.original (matchingMap b.native)) :
    UniformFillers (over := matchingMap (adjusted square commutes (named := named))) Cofibrations.original :=
  let sourceChart := displayIso f motion named
  let targetChart := displayIso g motion named
  UniformFillers.retract (larger := matchingMap (raw square commutes)) {
    intoDomain := sourceChart.backward
    backDomain := sourceChart.forward
    intoBase := matchingRead (named := named) square commutes
    backBase := matchingName (named := named) square commutes
    intoSquare point := Subtype.ext (Prod.ext
      (congrArg (fun route => route.apply point) (square.lift_reads commutes named)).symm rfl)
    backSquare point := Subtype.ext (Prod.ext
      (congrArg (fun rawPoint => targetChart.forward.apply ((raw square commutes).value.value.apply rawPoint))
        (sourceChart.backward_forward point)) rfl)
    domainCancel := sourceChart.forward_backward
    baseCancel point := Subtype.ext (Prod.ext (targetChart.forward_backward point.val.1) rfl) }
    (matchingUniform (rawSquare square) (congrArg Arrow.native commutes) sourceUniform targetKan)

theorem lift_identity (f : Arrow X Y) (identity : NamedSquare motion f f (Arrow.id X) (Arrow.id Y))
    (commuting : f.thenMap (Arrow.id Y) = (Arrow.id X).thenMap f)
    (oldIdentity : identity.old = old.models.id (old.paths f.native.old).apex) :
    identity.lift commuting named = Arrow.id (realigned f motion named) := by
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext oldIdentity
  let chart := displayIso f motion named
  have reads := SignatureNativePrefixUniversePathSquares.Square.lift_identity
    (rawSquare identity) (congrArg Arrow.native commuting) oldIdentity
  exact Map.equal_of_apply_eq fun point =>
    (congrArg (fun arrow : SignatureNativePrefixUniverseModels.Arrow
      (SignatureNativePrefixUniversePaths.apex f.native) (SignatureNativePrefixUniversePaths.apex f.native) =>
      chart.forward.apply (arrow.value.value.apply (chart.backward.apply point))) reads).trans
      (chart.forward_backward point)

theorem lift_then {W Z : Model ends} {h : Arrow W Z} {c : Arrow U W} {d : Arrow V Z}
    (step : NamedSquare motion g h c d) (stepCommutes : g.thenMap d = c.thenMap h)
    (combined : NamedSquare motion f h (a.thenMap c) (b.thenMap d))
    (combinedCommutes : f.thenMap (b.thenMap d) = (a.thenMap c).thenMap h)
    (oldComposition : old.models.thenDo square.old step.old = combined.old) :
    (square.lift commutes named).thenMap (step.lift stepCommutes named) = combined.lift combinedCommutes named := by
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext oldComposition
  apply Map.equal_of_apply_eq
  intro rank point
  let input := (displayIso f motion named).backward.apply point
  let middle := (raw square commutes).value.value.apply input
  let chart := displayIso g motion named
  let output := (displayIso h motion named).forward
  change output.apply ((raw step stepCommutes).value.value.apply (chart.backward.apply (chart.forward.apply middle))) = _
  exact (congrArg (fun cube => output.apply ((raw step stepCommutes).value.value.apply cube))
    (chart.backward_forward middle)).trans
      (congrArg (fun arrow => output.apply (arrow.value.value.apply input))
        ((rawSquare square).lift_then (congrArg Arrow.native commutes) (rawSquare step) (congrArg Arrow.native stepCommutes)
          (rawSquare combined) (congrArg Arrow.native combinedCommutes) oldComposition))

end Geometry

section Prefix

variable (action : Action old) (terminal : TerminalChoice old ends) (cones : Cones old ends)

private abbrev new := withNamed old ends terminal motion named cones

variable {X Y U V : Model ends} {f : Arrow X Y} {g : Arrow U V}

private def previous (square : Square (new motion named terminal cones) f g) : Square old f.native.old g.native.old :=
  ⟨square.source.native.old, square.target.native.old, congrArg (fun arrow => arrow.native.old) square.commutes⟩

variable (arity : ∀ {X Y U V : old.models.Obj} {f : old.models.Hom X Y} {g : old.models.Hom U V}
    (square : Square old f g), Compatible f g square.target (action.map square) S)
  (signs : ∀ {X Y U V : old.models.Obj} {f : old.models.Hom X Y} {g : old.models.Hom U V}
    (square : Square old f g) (side : Bool), Compatible f g square.target (action.map square) (total (ends side) (motion side)))

private def chosen (square : Square (new motion named terminal cones) f g) : NamedSquare motion f g square.source square.target :=
  let below := previous motion named terminal cones square
  ⟨action.map below, action.left below, action.right below, arity below, signs below⟩

/-- The actual named code-line prefix has the full strict path-square
    action, with the new match transported through its exact alignment. -/
def install : Action (new motion named terminal cones) where
  map square := (chosen motion named action terminal cones arity signs square).lift square.commutes named
  left square := (chosen motion named action terminal cones arity signs square).lift_left square.commutes named
  right square := (chosen motion named action terminal cones arity signs square).lift_right square.commutes named
  graph square := (chosen motion named action terminal cones arity signs square).lift_graph square.commutes named
    (action.graph (previous motion named terminal cones square))
  identity f := lift_identity named f
    (chosen motion named action terminal cones arity signs (Square.identity (P := new motion named terminal cones) f))
    (Square.identity (P := new motion named terminal cones) f).commutes (action.identity f.native.old)
  compose first next := (lift_then (named := named) (chosen motion named action terminal cones arity signs first) first.commutes
    (chosen motion named action terminal cones arity signs next) next.commutes
    (chosen motion named action terminal cones arity signs (first.thenDo next)) (first.thenDo next).commutes
    (action.compose (previous motion named terminal cones first) (previous motion named terminal cones next)).symm).symm
  index square := action.index (previous motion named terminal cones square)
  total square := action.total (previous motion named terminal cones square)
  map_marked square marked fib :=
    ⟨action.map_marked (previous motion named terminal cones square) marked.1 fib.1,
      ⟨namedUniform (named := named) (chosen motion named action terminal cones arity signs square) square.commutes
        (Classical.choice marked.2) fib.2⟩⟩

theorem whole_motion (square : Square (new motion named terminal cones) f g) :
    Compatible f g square.target ((install motion named action terminal cones arity signs).map square)
      (wholeTotal old ends terminal motion named cones) :=
  (chosen motion named action terminal cones arity signs square).lift_trajectory square.commutes named

def installGenerated (generated : Generated old.paths S) : Action (new motion named terminal cones) :=
  install motion named action terminal cones (fun square => action.generatedMotion square generated) signs

end Prefix

end
end NatCubical.Glue.Sections.SignatureNativeNamedCodeLinePathSquareAction
