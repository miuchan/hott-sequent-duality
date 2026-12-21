import CubicalSignatureNativeGuardedBoundaryContractions
import CubicalSignatureNativeGuardedCoverInitiality

namespace NatCubical.Glue.Sections.SignatureNativeGuardedSeedCoverInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativeGuardedAttachmentCandidates (span attachment small)
open SignatureNativeGuardedMatchingContraction (relative rawComparison_reads guardSquare)
open SignatureNativeGuardedBoundaryContractions (FaceChart Setup)
open SignatureNativeGuardedCompatibleContractions (Compatible contracted readTarget)
open SignatureNativePrefixCartesianAttachmentBaseChange (Span SpanMap pulled pullbackIso)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixGuardedCellAttachment (includeGuard guardValue fits)
open SignatureNativeGuardedCellFilling (faceContext pullFace)
open SignatureNativeSmallAttachmentCandidateBaseChange (rawComparison)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres UniformFillers)
open CubicalMaps (Iso)
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection

universe u

noncomputable section

section Comparison

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion) {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev original := span rule X
private abbrev target := span rule Y
private abbrev pulledTarget := pulled (D.change f) (target rule (Y := Y))

/-- The actual matching square on the boundary into the earlier seed.
    It is separate from the relative cell map and the seed comparison. -/
abbrev SeedBoundaryCartesian :=
  TotalPullback (relative rule f).seed (pulledTarget rule f).boundary
    (original rule (X := X)).boundary (relative rule f).guard

private def originalFace : FaceChart (original rule (X := X)) where
  face := rule.originalArity.face X
  chart := ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩
  reads := rfl

private abbrev pulledFace := pullFace (rule.originalArity.face Y)
  ((target rule (Y := Y)).cellOver.pullbackForget (D.change f))

private def namesGuard : Map (pulledTarget rule f).guard (faceContext (pulledFace rule f)) where
  apply point := ⟨(pulledTarget rule f).includeGuard.apply point, point.val.2.property⟩
  natural _ _ := rfl

private def readsGuard : Map (faceContext (pulledFace rule f)) (pulledTarget rule f).guard where
  apply point := ⟨(point.val.val.1, ⟨point.val.val.2, point.property⟩),
    (congrArg (fun map => map.apply ⟨point.val.val.2, point.property⟩) (fits rule Y)).trans point.val.property⟩
  natural _ _ := rfl

private def targetFace : FaceChart (pulledTarget rule f) where
  face := pulledFace rule f
  chart := ⟨namesGuard rule f, readsGuard rule f, fun _ => rfl, fun _ => rfl⟩
  reads := rfl

/-- Pulling back the target leaves the literal original incidence face.
    Seed transport need only contract along the relative seed map. -/
def ofBoundary (seeds : ContractedFibres (relative rule f).seed)
    (cells : UniformFillers (over := (relative rule f).cell) Cofibrations.original)
    (boundary : SeedBoundaryCartesian rule f) :
    Compatible (relative rule f) :=
  Setup.compatible ⟨seeds, cells, boundary, originalFace rule (X := X), targetFace rule f⟩

def rawCover (compatible : Compatible (relative rule f)) :
    ContractedFibres (rawComparison (attachment rule) f) :=
  rawComparison_reads rule f ▸ readTarget (relative rule f).map (pullbackIso (D.change f) (target rule (Y := Y)))
    (contracted (relative rule f) compatible)

end Comparison

section Installation

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion)
  (baseSmall : ∀ X, Small.{u} (D.space X))
  (seedSmall : ∀ X, Small.{u} (entry.family X).family.total)
  (inputSmall : ∀ X, Small.{u} (rule.input.space X))
  {start : P.models.Obj}
  (prior : Initial (D := Localization.category (D := P.models) P.Marked) start)
  (relativeKan : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
    Kan Cofibrations.original (D.change f))

/-- Initiality of the original selectable attachment with compatible
    contractions on all marked earlier maps, with no Cartesian seed test. -/
def localizedInitial
    (covers : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → Compatible (relative rule f)) :
    Initial (D := Localized (attachment rule)) (candidate baseSmall (small rule (seedSmall start) (inputSmall start))) :=
  SignatureNativeSmallAttachmentInitialPrefix.localizedInitial (attachment rule) baseSmall
    (fun X => small rule (seedSmall X) (inputSmall X))
    (fun f marked => SignatureNativeGuardedCoverInitiality.invert_candidate (attachment rule) baseSmall
      (fun X => small rule (seedSmall X) (inputSmall X)) f marked (relativeKan f marked) (rawCover rule f (covers f marked))) prior

/-- A contracted seed and a uniformly lifting cell are sufficient
    when the original attaching boundary is Cartesian into the seed. -/
def localizedInitial_of_boundary
    (seeds : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → ContractedFibres (relative rule f).seed)
    (cells : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      UniformFillers (over := (relative rule f).cell) Cofibrations.original)
    (boundary : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → SeedBoundaryCartesian rule f) :
    Initial (D := Localized (attachment rule)) (candidate baseSmall (small rule (seedSmall start) (inputSmall start))) :=
  localizedInitial rule baseSmall seedSmall inputSmall prior relativeKan
    (fun f marked => ofBoundary rule f (seeds f marked) (cells f marked) (boundary f marked))

end Installation

section Copies

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} (entry : Endpoint D) (motion : Motions entry)
  {K : Context.{u}} (profile : Morphism (total entry motion) (external P.paths K))
  (face : CofibrantParameterFace Cofibrations.original K)

/-- Attach a second copy of the seed family, identifying exactly its
    original guard. Both relative matching maps can collapse fibres. -/
def duplicate : Rule entry motion where
  profile := K
  input := total entry motion
  parameter := profile
  face := face
  result := projection entry motion
  boundary := guardInclusion (total entry motion) profile face
  describes := rfl

variable {X Y : P.models.Obj} (f : P.models.Hom X Y)

def duplicate_boundary : SeedBoundaryCartesian (duplicate entry motion profile face) f :=
  guardSquare (duplicate entry motion profile face) f

/-- Uniform matching of the seed alone supplies compatible data for
    this actual nonempty-face-capable guarded rule. -/
def duplicate_cover (uniform : UniformFillers (over := (relative (duplicate entry motion profile face) f).seed) Cofibrations.original) :
    Compatible (relative (duplicate entry motion profile face) f) :=
  ofBoundary (duplicate entry motion profile face) f uniform.contractedFibres uniform
    (duplicate_boundary entry motion profile face f)

end Copies
end
end NatCubical.Glue.Sections.SignatureNativeGuardedSeedCoverInitiality
