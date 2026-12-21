import CubicalSignatureNativeSmallAttachmentPrefixPaths
import CubicalSignatureNativeSmallAttachmentTerminal
import CubicalSignatureNativeGuardedAttachmentShapes

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentPrefix

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixMatchingLimits (Terminal)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category Marked)
open SignatureNativeSmallAttachmentPrefixPaths (Motion carrier pathsOver)
open SignatureNativeSmallAttachmentHypercovers (displays pullback)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixUniverseMatchingComposition (identityUniform composeKan composeUniform inverseUniform)
open SignatureNativePrefixUniversePaths (rightKan leftUniform)
open SignatureNativeGuardedAttachmentCandidates (attachment)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)
  (motion : Motion attached)

private def terminal : Terminal (carrier attached) where
  obj := SignatureNativeSmallAttachmentTerminal.model attached
  arrow := SignatureNativeSmallAttachmentTerminal.arrow attached
  unique {X} f := SignatureNativeSmallAttachmentTerminal.unique attached X f
  fibration X := P.terminal.fibration X.old
  sectionMap := P.terminal.sectionMap
  section_over := P.terminal.section_over
  retract := P.terminal.retract

/-- The strict attachment model category is itself a full native prefix.
    It keeps the earlier carrier, both actual factorization legs, and
    the original matching marks on the newly chosen family. -/
def extend : Prefix B where
  models := category attached
  carrier := carrier attached
  paths := pathsOver attached motion
  Fibration f := P.Fibration f.old × Kan Cofibrations.original (matchingMap f.display)
  Marked := Marked attached
  coreMarked h := P.coreMarked h.1
  coreFib h := P.coreFib h.1
  identityMarked X := ⟨P.identityMarked X.old, ⟨identityUniform X.display⟩⟩
  composeFib {_ _ _} {a b} first next := ⟨P.composeFib first.1 next.1, composeKan a.display b.display first.2 next.2⟩
  composeMarked {_ _ _} {a b} first next :=
    ⟨P.composeMarked first.1 next.1, ⟨composeUniform a.display b.display (Classical.choice first.2) (Classical.choice next.2)⟩⟩
  isoMarked {_ _} {f} iso := ⟨P.isoMarked ⟨iso.inv.old, congrArg Arrow.old iso.forward_inv, congrArg Arrow.old iso.inv_forward⟩,
    ⟨inverseUniform f.display (mapInverse (displays attached) iso)⟩⟩
  markedFib mark := ⟨P.markedFib mark.1, (Classical.choice mark.2).kan⟩
  terminal := terminal attached
  terminalFib X := ⟨P.terminalFib X.old, SignatureNativeSmallAttachmentTerminal.matching attached X⟩
  pullback a b fib :=
    let old := P.pullback a.old b.old fib.1
    let cone := pullback attached a b old.1.cone fib.2
    ⟨⟨cone, old.1.atIndex, old.1.atTotal⟩,
      ⟨old.2, SignatureNativePrefixUniversePullbacks.leftKan a.display b.display old.1.cone fib.2⟩⟩
  markedPullback a b marked :=
    let old := P.markedPullback a.old b.old marked.1
    let uniform := Classical.choice marked.2
    let cone := pullback attached a b old.val.cone uniform.kan
    ⟨⟨cone, old.val.atIndex, old.val.atTotal⟩,
      ⟨old.property, ⟨SignatureNativePrefixUniversePullbacks.leftUniform a.display b.display old.val.cone uniform.kan uniform⟩⟩⟩
  rightFib f := ⟨P.rightFib f.old, rightKan f.display⟩
  leftMarked f := ⟨P.leftMarked f.old, ⟨leftUniform f.display⟩⟩

def weaken (T : Shape P.paths) : Shape (extend attached motion).paths where
  space X := T.space X.old
  change f := T.change f.old
  change_id X := T.change_id X.old
  change_comp f g := T.change_comp f.old g.old
  motion f := T.motion f.old
  motion_lower f := T.motion_lower f.old
  motion_upper f := T.motion_upper f.old
  motion_graph f := T.motion_graph f.old

def weakenMap {T U : Shape P.paths} (map : Morphism T U) :
    Morphism (weaken attached motion T) (weaken attached motion U) where
  map X := map.map X.old
  natural f := map.natural f.old
  preserves f := map.preserves f.old

open SignatureNativePrefixUniversePaths (trajectory trajectory_lower trajectory_upper trajectory_graph trajectory_projects)

def declaredTotal : Shape (extend attached motion).paths where
  space X := X.total
  change f := f.value
  change_id _ := rfl
  change_comp _ _ := rfl
  motion f := trajectory f.display
  motion_lower f := trajectory_lower f.display
  motion_upper f := trajectory_upper f.display
  motion_graph f := trajectory_graph f.display

def declaredProjection : Morphism (declaredTotal attached motion) (weaken attached motion arity) where
  map X := X.project
  natural f := Map.equal_of_apply_eq fun point => (f.display.value.over point).symm
  preserves f := (trajectory_projects f.display).symm

def weaken_supported {T : Shape P.paths} (supports : P.Supported T) :
    (extend attached motion).Supported (weaken attached motion T) :=
  fun a b fib => supports a.old b.old fib.1

/-- A supported earlier arity gives exact chosen pullbacks for the new
    display total itself. The apex keeps the whole earlier name. -/
def declaredTotal_supported (supports : P.Supported arity) :
    (extend attached motion).Supported (declaredTotal attached motion) :=
  fun a b fib => SignatureNativePrefixUniversePullbacks.presheafTotal a.display b.display
    (P.pullback a.old b.old fib.1).1.cone fib.2 (supports a.old b.old fib.1)

def declaredTotal_kan
    (earlier : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → Kan Cofibrations.original (arity.change f))
    {X Y : (extend attached motion).models.Obj} (f : (extend attached motion).models.Hom X Y)
    (marked : (extend attached motion).Marked f) :
    Kan Cofibrations.original ((declaredTotal attached motion).change f) :=
  SignatureNativePrefixUniverseMatchingComposition.totalKan f.display
    (earlier f.old marked.1) (Classical.choice marked.2).kan

private def raw : Shape P.paths where
  space := attached.total
  change f := (attached.map f).value
  change_id := attached.map_id
  change_comp := attached.map_comp
  motion := motion.value
  motion_lower := motion.lower
  motion_upper := motion.upper
  motion_graph := motion.graph

def recordedName : Morphism (weaken attached motion (raw attached motion)) (declaredTotal attached motion) where
  map X := X.name.value
  natural f := f.reads
  preserves f := (SignatureNativeUniversePathNames.name_whole f.display
    (SignatureNativeSmallAttachmentPrefixPaths.request f motion))

section Guarded

variable {D : Shape P.paths} {entry : Endpoint D} {moving : Motions entry} (rule : Rule entry moving)

/-- The compiled guard, seed and input determine all whole-motion data
    for installing the actual raw attachment as a native prefix. -/
def guardedMotion : Motion (attachment rule) where
  value := SignatureNativeGuardedAttachmentShapes.trajectory rule
  projects := SignatureNativeGuardedAttachmentShapes.trajectory_index rule
  lower := SignatureNativeGuardedAttachmentShapes.trajectory_lower rule
  upper := SignatureNativeGuardedAttachmentShapes.trajectory_upper rule
  graph := SignatureNativeGuardedAttachmentShapes.trajectory_graph rule

abbrev guarded := extend (attachment rule) (guardedMotion rule)

/-- A subsequent declaration may use the actually installed constructor
    at every earlier argument, along the complete chosen path of a model map. -/
def selectedCell : Morphism (weaken (attachment rule) (guardedMotion rule) rule.input)
    (declaredTotal (attachment rule) (guardedMotion rule)) :=
  (weakenMap (attachment rule) (guardedMotion rule) (SignatureNativeGuardedAttachmentShapes.cell rule)).thenMap
    (recordedName (attachment rule) (guardedMotion rule))

theorem selectedCell_over :
    (selectedCell rule).thenMap (declaredProjection (attachment rule) (guardedMotion rule)) =
      weakenMap (attachment rule) (guardedMotion rule) rule.result :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    X.name.over ((SignatureNativePrefixGuardedCellAttachment.newLeg rule X.old).apply point))

theorem selectedCell_guard (X : (guarded rule).models.Obj) :
    (rule.includeGuard.map X.old).thenMap ((selectedCell rule).map X) =
      ((SignatureNativePrefixGuardedCellAttachment.guardValue rule X.old).thenMap
        (SignatureNativePrefixGuardedCellAttachment.oldLeg rule X.old)).thenMap X.name.value :=
  congrArg (fun map => map.thenMap X.name.value)
    (SignatureNativePrefixCellAttachment.glue
      (SignatureNativePrefixGuardedCellAttachment.includeGuard rule X.old)
      (SignatureNativePrefixGuardedCellAttachment.guardValue rule X.old)).symm

end Guarded

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentPrefix
