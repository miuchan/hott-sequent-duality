import CubicalSignatureNativeTorusCommonAttachments
import CubicalSignatureNativeSmallAttachmentProducts

namespace NatCubical.Glue.Sections.SignatureNativeTorusRecordedModels

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment restrictSeeded)
open SignatureNativeSmallAttachmentRelativeInitiality (Localized free localizedInitial)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeTorusHornAttachment (FilledWedge namedWedge)
open SignatureNativeTorusCommonAttachments (Attach Sweep geometric adjacent globular collapse rotate faceMap geometric_reads
  atEnd atEnd_seed atEnd_square attachSmall sweepSmall)
open SignatureNativeRawTorusProduct (Torus boundaryInclusion boundaryToWedge wedge square)
open SignatureNativePrefixCellAttachment (seed cell descend glue)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality (Initial)

universe u

noncomputable section

abbrev Geometric := Attach geometric.{u}
abbrev Adjacent := Attach adjacent.{u}
abbrev Globular := Attach globular.{u}
abbrev Collapse := Sweep collapse.{u}
abbrev Rotate := Sweep rotate.{u}

/-- Enlarge the geometric torus by the two named composition horns. -/
def raw : Map Torus.{u} Geometric.{u} :=
  descend boundaryInclusion boundaryToWedge (namedWedge.thenMap (seed boundaryInclusion (faceMap geometric)))
    (cell boundaryInclusion (faceMap geometric))
    ((congrArg (fun map => map.thenMap (seed boundaryInclusion (faceMap geometric))) geometric_reads.symm).trans
      (glue boundaryInclusion (faceMap geometric)))

theorem raw_wedge : wedge.thenMap raw.{u} = namedWedge.thenMap (seed boundaryInclusion (faceMap geometric)) := rfl

theorem raw_square : square.thenMap raw.{u} = cell boundaryInclusion (faceMap geometric) := rfl

abbrev collapseStart : Map Geometric.{u} Collapse.{u} := atEnd collapse false
abbrev collapseFinish : Map Adjacent.{u} Collapse.{u} := atEnd collapse true
abbrev rotateStart : Map Adjacent.{u} Rotate.{u} := atEnd rotate false
abbrev rotateFinish : Map Globular.{u} Rotate.{u} := atEnd rotate true

section Models

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths) (old : P.models.Obj)

/-- This is a strict diagram of models under the same earlier seed.
    Each arrow retains the complete selected display and its marking. -/
abbrev geometricRestriction := restrictSeeded arity collapseStart.{u} old
abbrev adjacentFromCollapse := restrictSeeded arity collapseFinish.{u} old
abbrev adjacentFromRotate := restrictSeeded arity rotateStart.{u} old
abbrev globularRestriction := restrictSeeded arity rotateFinish.{u} old

variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))

def globularInitial : Initial (D := Localized (attachment arity Globular.{u}) old)
    (free (attachment arity Globular.{u}) old base (SignatureNativeSmallAttachmentProducts.small arity Globular (base old) (attachSmall globular))) :=
  localizedInitial (attachment arity Globular.{u}) old base
    (SignatureNativeSmallAttachmentProducts.small arity Globular (base old) (attachSmall globular))

def collapseInitial : Initial (D := Localized (attachment arity Collapse.{u}) old)
    (free (attachment arity Collapse.{u}) old base (SignatureNativeSmallAttachmentProducts.small arity Collapse (base old) (sweepSmall collapse))) :=
  localizedInitial (attachment arity Collapse.{u}) old base
    (SignatureNativeSmallAttachmentProducts.small arity Collapse (base old) (sweepSmall collapse))

def rotateInitial : Initial (D := Localized (attachment arity Rotate.{u}) old)
    (free (attachment arity Rotate.{u}) old base (SignatureNativeSmallAttachmentProducts.small arity Rotate (base old) (sweepSmall rotate))) :=
  localizedInitial (attachment arity Rotate.{u}) old base
    (SignatureNativeSmallAttachmentProducts.small arity Rotate (base old) (sweepSmall rotate))

end Models
end
end NatCubical.Glue.Sections.SignatureNativeTorusRecordedModels
