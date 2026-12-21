import CubicalSignatureNativeGuardedOneClockComparison
import CubicalSignatureNativePrefixIdentityPathAction
import CubicalSignatureNativePrefixDisplayPresentation

namespace NatCubical.Glue.Sections.SignatureNativeGuardedPresentedPathAction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism indices totals projection)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixIdentityPathAction (Action path forRule generatedMotion)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model)
open SignatureNativeGuardedWholeFieldPathMaps (Actions)
open SignatureNativeGuardedOneClockComparison (allRanks)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {A D : Shape P.paths} {over : Morphism A D}
  (display : Presentation over) (action : Action P) {rule : Rule display.endpoint display.motions}

/-- Conjugating an entire path by a chosen small display chart preserves
    its motion square strictly, including on computed result indices. -/
theorem resultCompatible {X Y : P.models.Obj} (f : P.models.Hom X Y)
    (compatible : Compatible (P.models.id X) (P.models.id Y) f (action.move f) A) :
    Compatible (P.models.id X) (P.models.id Y) f (action.move f) display.packed := by
  let move := action.move f
  let observe := display.unpack
  let before := (display.packed.change move).thenMap (display.packed.motion (P.models.id Y))
  let after := (display.packed.motion (P.models.id X)).thenMap (applyPaths (display.packed.change f))
  have reads : before.thenMap (applyPaths (observe.map Y)) = after.thenMap (applyPaths (observe.map Y)) :=
    (congrArg (display.packed.change move).thenMap (observe.preserves (P.models.id Y)).symm).trans
      ((congrArg (fun map => map.thenMap (A.motion (P.models.id Y))) (observe.natural move).symm).trans
        ((congrArg (observe.map (path P X).apex).thenMap compatible).trans
          ((congrArg (fun map => map.thenMap (applyPaths (A.change f))) (observe.preserves (P.models.id X))).trans
            (congrArg (display.packed.motion (P.models.id X)).thenMap (congrArg applyPaths (observe.natural f))))))
  apply Map.equal_of_apply_eq
  intro d point
  exact ((display.read Y).backward_forward (before.apply point)).symm.trans
    ((congrArg (display.read Y).backward.apply (congrArg (fun map => map.apply point) reads)).trans
      ((display.read Y).backward_forward (after.apply point)))

/-- Generated input and pre-presentation result expressions give an
    actual path action on the rule's chosen small output. -/
def presented (input : Generated P.paths rule.input) (result : Generated P.paths A) : Actions rule :=
  forRule action input (fun f => resultCompatible display action f (generatedMotion action result f))

/-- The realization comparison on all actual roof nerves is available
    for a generated arity and a result given by a generated displayed
    expression, once the original support and naming are checked. -/
def compare (input : Generated P.paths rule.input) (result : Generated P.paths A)
    (source target : Model rule) (names : Naming display.endpoint display.motions)
    (base : P.Supported D) (support : EndpointSupport P display.endpoint) :=
  allRanks rule source target names base support (presented display action input result)

end
end NatCubical.Glue.Sections.SignatureNativeGuardedPresentedPathAction
