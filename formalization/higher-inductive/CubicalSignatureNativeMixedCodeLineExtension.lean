import CubicalSignatureNativePrefixCodeLineTerminal

namespace NatCubical.Glue.Sections.SignatureNativeMixedCodeLineExtension

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix Cone)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category)
open SignatureNativePrefixCodeLineLimits (PathReady PullbackReady extendedCarrier pathDiagram)
open SignatureNativePrefixCodeLineTerminal (terminal)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixUniverseMatchingComposition (identityUniform composeUniform composeKan inverseUniform)
open SignatureNativePrefixUniversePullbacks (presheafTotal)
open SignatureNativePrefixCylinders (cylinder_pullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} (old : Prefix B) {S : Shape old.paths} (ends : Bool → Endpoint S)

abbrev Incoming {X Y : Model ends} (f : Arrow X Y) :=
  old.Fibration f.native.old × Kan Cofibrations.original (matchingMap f.native)

abbrev Marked {X Y : Model ends} (f : Arrow X Y) :=
  old.Marked f.native.old ∧ Nonempty (UniformFillers (over := matchingMap f.native) Cofibrations.original)

/-- The compatibility required to install an actual constrained code line.
    It checks precisely the previously constructed whole-family operations
    on the two signed endpoint families and their commuting inclusions. -/
structure Ready where
  unitEnds : ∀ side, (ends side).family old.terminal.obj =
    SignatureNativePointedRoofs.unitFamily (S.space old.terminal.obj)
  path : ∀ {X Y : Model ends} (f : Arrow X Y), PathReady f
  arity : old.Supported S
  pullback : ∀ {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z) (fib : Incoming old ends b),
    PullbackReady a b (old.pullback a.native.old b.native.old fib.1).1.cone fib.2
  arityMarked : ∀ {X Y Z : old.models.Obj} (a : old.models.Hom X Z) (b : old.models.Hom Y Z) (mark : old.Marked b),
    AtPullback S (old.markedPullback a b mark).val.cone
  markedPullback : ∀ {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z) (mark : Marked old ends b),
    PullbackReady a b (old.markedPullback a.native.old b.native.old mark.1).val.cone (Classical.choice mark.2).kan

variable {old} in

abbrev ConeOf {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z) :=
  Cone (extendedCarrier ends) (C := category ends) a b

variable {old} in

abbrev WholeCone {X Y Z : Model ends} {a : Arrow X Z} {b : Arrow Y Z}
    (choice : ConeOf ends a b) :=
  TotalPullback a.native.value.value b.native.value.value
    choice.cone.left.native.value.value choice.cone.right.native.value.value

/-- Actual constrained cones can use literal endpoint compatibility or an
    endpoint realignment of the whole-family pullback. -/
structure Cones where
  matching : ∀ {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z), Incoming old ends b →
    Σ choice : ConeOf ends a b, Incoming old ends choice.cone.left × WholeCone ends choice
  uniform : ∀ {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z), Marked old ends b →
    {choice : ConeOf ends a b // Marked old ends choice.cone.left}

variable (unitEnds : ∀ side, (ends side).family old.terminal.obj =
    SignatureNativePointedRoofs.unitFamily (S.space old.terminal.obj))
  (selectedPath : ∀ {X Y : Model ends} (f : Arrow X Y), PathReady f)
  (cones : Cones old ends)

/-- All earlier tests and the new cylinder test are retained under the
    endpoint-compatible whole-family operations. -/
def withCones : Prefix B where
  models := category ends
  carrier := extendedCarrier ends
  paths f := pathDiagram f (selectedPath f)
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
      ⟨inverseUniform f.native ⟨inverse.inv.native, congrArg Arrow.native inverse.forward_inv,
        congrArg Arrow.native inverse.inv_forward⟩⟩⟩
  markedFib mark := ⟨old.markedFib mark.1, (Classical.choice mark.2).kan⟩
  terminal := terminal old.terminal unitEnds
  terminalFib X := ⟨old.terminalFib X.old,
    SignatureNativePrefixCodeLineTerminal.matchingKan old.terminal unitEnds X⟩
  pullback a b fib :=
    let chosen := cones.matching a b fib
    ⟨chosen.1, chosen.2.1⟩
  markedPullback := cones.uniform
  rightFib f := ⟨old.rightFib f.native.old, SignatureNativePrefixUniversePaths.rightKan f.native⟩
  leftMarked f := ⟨old.leftMarked f.native.old, ⟨SignatureNativePrefixUniversePaths.leftUniform f.native⟩⟩

/-- The whole cylinder family can be read over the exact constrained path. -/
def wholeTotalWith : Shape (withCones old ends unitEnds selectedPath cones).paths where
  space X := X.native.total
  change f := f.native.value.value
  change_id _ := rfl
  change_comp _ _ := rfl
  motion f := SignatureNativePrefixUniversePaths.trajectory f.native
  motion_lower f := SignatureNativePrefixUniversePaths.trajectory_lower f.native
  motion_upper f := SignatureNativePrefixUniversePaths.trajectory_upper f.native
  motion_graph f := SignatureNativePrefixUniversePaths.trajectory_graph f.native

/-- The actual constrained cone computes the presheaf pullback of total spaces. -/
def whole_supportedWith : (withCones old ends unitEnds selectedPath cones).Supported
    (wholeTotalWith old ends unitEnds selectedPath cones) :=
  fun a b fib => (cones.matching a b fib).2.2

/-- Literal compatibility supplies one choice of constrained cones. -/
def literalCones (data : Ready old ends) : Cones old ends where
  matching a b fib :=
    let previous := old.pullback a.native.old b.native.old fib.1
    let cone := SignatureNativePrefixCodeLineLimits.pullback a b previous.1.cone fib.2
      (data.pullback a b fib) (data.arity a.native.old b.native.old fib.1)
    ⟨⟨cone, previous.1.atIndex, previous.1.atTotal⟩,
      ⟨⟨previous.2, SignatureNativePrefixUniversePullbacks.leftKan a.native b.native previous.1.cone fib.2⟩,
        presheafTotal a.native b.native previous.1.cone fib.2
          (cylinder_pullback _ _ (data.arity a.native.old b.native.old fib.1))⟩⟩
  uniform a b mark :=
    let previous := old.markedPullback a.native.old b.native.old mark.1
    let uniform := Classical.choice mark.2
    let cone := SignatureNativePrefixCodeLineLimits.pullback a b previous.val.cone uniform.kan
      (data.markedPullback a b mark) (data.arityMarked a.native.old b.native.old mark.1)
    ⟨⟨cone, previous.val.atIndex, previous.val.atTotal⟩,
      ⟨previous.property, ⟨SignatureNativePrefixUniversePullbacks.leftUniform a.native b.native
        previous.val.cone uniform.kan uniform⟩⟩⟩

variable (data : Ready old ends)

def adjoin : Prefix B := withCones old ends data.unitEnds data.path (literalCones old ends data)

abbrev wholeTotal : Shape (adjoin old ends data).paths :=
  wholeTotalWith old ends data.unitEnds data.path (literalCones old ends data)

def whole_supported : (adjoin old ends data).Supported (wholeTotal old ends data) :=
  fun a b fib => ((literalCones old ends data).matching a b fib).2.2

end
end NatCubical.Glue.Sections.SignatureNativeMixedCodeLineExtension
