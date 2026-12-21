import CubicalSignatureNativeSmallAttachmentPrefix
import CubicalSignatureNativeReindexedPointGuard
import CubicalSignatureNativeDependentGuardedCellInitiality

namespace NatCubical.Glue.Sections.SignatureNativeFinitePointGuardTelescope

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeGuardedAttachmentCandidates (attachment small localizedInitial)
open SignatureNativeSmallAttachmentPrefix (guarded guardedMotion declaredTotal declaredProjection weakenMap selectedCell
  declaredTotal_supported declaredTotal_kan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open GuardedDerivedInitiality (Initial)

universe u

noncomputable section

variable {B : Context.{u}} (K : Context.{u})

/-- One declaration chooses an earlier pointed display over the external
    profile, and one original guard on that profile. -/
structure Declaration where
  seed : SignatureNativePointedRoofs.Model K
  face : CofibrantParameterFace Cofibrations.original K

/-- The actual installed prefix and its next available dependent result
    arity carry the induction hypotheses for a subsequent declaration. -/
structure Stage where
  old : Prefix B
  result : Shape old.paths
  parameter : Morphism result (external old.paths K)
  supports : old.Supported result
  smallResult : ∀ X, Small.{u} (result.space X)
  relativeKan : ∀ {X Y : old.models.Obj} (f : old.models.Hom X Y), old.Marked f →
    Kan Cofibrations.original (result.change f)
  center : old.models.Obj
  initial : Initial (D := Localization.category (D := old.models) old.Marked) center

variable {K} (stage : Stage (B := B) K) (written : Declaration K)

abbrev checkedRule := SignatureNativeReindexedPointGuard.rule stage.parameter written.seed written.face

private abbrev raw := attachment (checkedRule stage written)
private abbrev motion := guardedMotion (checkedRule stage written)

private abbrev smallSeed (X : stage.old.models.Obj) : Small.{u}
    ((SignatureNativeReindexedPointGuard.entry stage.parameter written.seed).family X).family.total :=
  displayedSmall ((SignatureNativeReindexedPointGuard.entry stage.parameter written.seed).family X).family (stage.smallResult X)

abbrev nextCenter : (guarded (checkedRule stage written)).models.Obj :=
  candidate stage.smallResult (small (checkedRule stage written)
    (smallSeed stage written stage.center) (stage.smallResult stage.center))

/-- The actual named guarded attachment becomes the next native prefix.
    Its whole declared total is the next dependent result arity. -/
def advance : Stage (B := B) K where
  old := guarded (checkedRule stage written)
  result := declaredTotal (raw stage written) (motion stage written)
  parameter := (declaredProjection (raw stage written) (motion stage written)).thenMap
    (weakenMap (raw stage written) (motion stage written) stage.parameter)
  supports := declaredTotal_supported (raw stage written) (motion stage written) stage.supports
  smallResult X := displayedSmall X.family.family (stage.smallResult X.old)
  relativeKan := declaredTotal_kan (raw stage written) (motion stage written) stage.relativeKan
  center := nextCenter stage written
  initial := localizedInitial (checkedRule stage written) stage.smallResult (smallSeed stage written)
    stage.smallResult stage.initial stage.relativeKan
    (fun f _ => SignatureNativeReindexedPointGuard.inputCartesian f)
    (fun f _ => SignatureNativeReindexedPointGuard.seedCartesian stage.parameter written.seed f)

/-- The just-installed value is an evaluated expression available to
    the next declaration, with its literal earlier result parameter. -/
abbrev constructor :=
  selectedCell (checkedRule stage written)

theorem constructor_projects :
    (constructor stage written).thenMap (declaredProjection (raw stage written) (motion stage written)) =
      weakenMap (raw stage written) (motion stage written) (Morphism.id stage.result) :=
  SignatureNativeSmallAttachmentPrefix.selectedCell_over (checkedRule stage written)

variable {stage written}

/-- Execute a finite dependent telescope, updating the actual result
    family and earlier marked initial model at each declaration. -/
def run : Stage (B := B) K → List (Declaration K) → Stage (B := B) K
  | start, [] => start
  | start, first :: rest => run (advance start first) rest

theorem run_append (start : Stage (B := B) K) (first next : List (Declaration K)) :
    run start (first ++ next) = run (run start first) next := by
  induction first generalizing start with
  | nil => rfl
  | cons item rest step => exact step (advance start item)

/-- The theorem gives initiality in the actual inherited marked model
    category of the installed finite telescope. -/
def completed (start : Stage (B := B) K) (written : List (Declaration K)) :
    Initial (D := Localization.category (D := (run start written).old.models) (run start written).old.Marked)
      (run start written).center :=
  (run start written).initial

open SignatureNativePathInputRule (Clock)
open SignatureNativeDependentGuardedCellInitiality (arity profile site resultKan aritySmall)

def startClocks (old : Prefix B) (smallBase : Small.{u} B) (seed : SignatureNativePointedRoofs.Model Clock.{u})
    {center : old.models.Obj} (initial : Initial (D := Localization.category (D := old.models) old.Marked) center) :
    Stage (B := B) Clock.{u} where
  old := old
  result := arity old
  parameter := profile old
  supports := old.generated_supported (site old seed).generated
  smallResult := aritySmall old smallBase
  relativeKan := resultKan old
  center := center
  initial := initial

end
end NatCubical.Glue.Sections.SignatureNativeFinitePointGuardTelescope
