import CubicalSignatureNativePrefixCodeLineNamedPaths

namespace NatCubical.Glue.Sections.SignatureNativeMixedCodeLineNamedExtension

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixMatchingLimits (Terminal)
open SignatureNativePrefixCodeLineModels (Endpoint Model category)
open SignatureNativePrefixCodeLineLimits (extendedCarrier)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativeMixedCodeLineExtension (Cones Incoming Marked)
open SignatureNativePrefixUniverseMatchingComposition (identityUniform composeUniform composeKan inverseUniform)
open SignatureNativePrefixUniversePaths (trajectory trajectory_lower trajectory_upper trajectory_graph)
open SignatureNativePrefixCodeLineNamedPathComparison (displayIso)
open SignatureNativePrefixCodeLineNamedPaths (diagram rightKan leftUniform)
open SignatureNativePrefixCylinders (cylinder)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (constant)

universe u

noncomputable section

variable {B : Context.{u}} (old : Prefix B) {S : Shape old.paths} (ends : Bool → Endpoint S)

/-- A terminal choice for the signed code-line models, carrying the old
    fibration and actual whole matching Kan for each terminal arrow. -/
structure TerminalChoice where
  terminal : Terminal (extendedCarrier ends)
  fibration : ∀ X, Incoming old ends (terminal.arrow X)

variable (terminal : TerminalChoice old ends) (motion : ∀ side, Motions (ends side))
  (named : ∀ side, Naming (ends side) (motion side)) (cones : Cones old ends)

/-- Extend a prefix by the actual signed code-line models. The named
    path choice installs the original prescribed signed fibrant families. -/
def withNamed : Prefix B where
  models := category ends
  carrier := extendedCarrier ends
  paths f := diagram f motion named
  Fibration := Incoming old ends
  Marked := Marked old ends
  coreMarked mark := old.coreMarked mark.1
  coreFib fib := old.coreFib fib.1
  identityMarked X := ⟨old.identityMarked X.old, ⟨identityUniform X.native⟩⟩
  composeFib {_ _ _} {a b} lo hi := ⟨old.composeFib lo.1 hi.1, composeKan a.native b.native lo.2 hi.2⟩
  composeMarked {_ _ _} {a b} lo hi := ⟨old.composeMarked lo.1 hi.1,
    ⟨composeUniform a.native b.native (Classical.choice lo.2) (Classical.choice hi.2)⟩⟩
  isoMarked {_ _} {f} inverse :=
    ⟨old.isoMarked ⟨inverse.inv.native.old,
      congrArg (fun arrow => arrow.native.old) inverse.forward_inv,
      congrArg (fun arrow => arrow.native.old) inverse.inv_forward⟩,
      ⟨inverseUniform f.native ⟨inverse.inv.native,
        congrArg SignatureNativePrefixCodeLineModels.Arrow.native inverse.forward_inv,
        congrArg SignatureNativePrefixCodeLineModels.Arrow.native inverse.inv_forward⟩⟩⟩
  markedFib mark := ⟨old.markedFib mark.1, (Classical.choice mark.2).kan⟩
  terminal := terminal.terminal
  terminalFib := terminal.fibration
  pullback a b fib :=
    let chosen := cones.matching a b fib
    ⟨chosen.1, chosen.2.1⟩
  markedPullback := cones.uniform
  rightFib f := ⟨old.rightFib f.native.old, rightKan f motion named⟩
  leftMarked f := ⟨old.leftMarked f.native.old, ⟨leftUniform f motion named⟩⟩

/-- The actual whole family over the constrained prefix, with its
    trajectory read through the named path's carrier isomorphism. -/
def wholeTotal : Shape (withNamed old ends terminal motion named cones).paths where
  space X := X.native.total
  change f := f.native.value.value
  change_id _ := rfl
  change_comp _ _ := rfl
  motion f := (displayIso f motion named).backward.thenMap (trajectory f.native)
  motion_lower f := congrArg (displayIso f motion named).backward.thenMap (trajectory_lower f.native)
  motion_upper f := congrArg (displayIso f motion named).backward.thenMap (trajectory_upper f.native)
  motion_graph f := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (trajectory f.native).apply ((displayIso f motion named).backward_forward
      ((SignatureNativePrefixUniversePaths.graph f.native).value.value.apply point))).trans
      (congrArg (fun map => map.apply point) (trajectory_graph f.native))

/-- The chosen constrained cones compute the pullbacks of the actual
    whole total space at all probes. -/
def wholeSupported : (withNamed old ends terminal motion named cones).Supported
    (wholeTotal old ends terminal motion named cones) :=
  fun a b fib => (cones.matching a b fib).2.2

end
end NatCubical.Glue.Sections.SignatureNativeMixedCodeLineNamedExtension
