import CubicalSignatureNativeFiniteAttachmentRoofs
import CubicalSignatureNativeCheckedGuardedCoverTelescope

namespace NatCubical.Glue.Sections.SignatureNativeCheckedGuardedBatchRoofs

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead ResultGeometry rule)
open SignatureNativeCheckedGuardedCoverTelescope (Admission cells inputSmall)
open SignatureNativeCheckedOpeningCartesian (ofLift)
open SignatureNativeGuardedAttachmentCandidates (attachment small)
open SignatureNativeSmallAttachmentModels (Attachment Model)
open SignatureNativeSmallAttachmentPrefix (extend guardedMotion)
open SignatureNativeSmallAttachmentPrefixPaths (Motion)
open SignatureNativeSmallAttachmentCandidateBaseChange (rawComparison)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeGuardedMatchingContraction (rawContraction)
open SignatureNativePrefixGuardedCellAttachment (includeGuard guardValue oldLeg newLeg)
open SignatureNativeFiniteAttachmentRoofs (joint jointMotion name install)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {host : Host.{u}}
variable {scope : Scope.{u}} {site : Site P.paths scope}

/-- These checked declarations have one result arity, while each
declaration retains its own lexical opening, decoded seed and guard. -/
structure Clause (D : Shape P.paths) (host : Host.{u}) {scope : Scope.{u}} (site : Site P.paths scope) where
  written : RawType
  formed : TypeForm scope.total
  head : CheckedHead.{u,v} host site written formed
  ready : Admission head
  common : head.result = D

namespace Clause

variable (branch : Clause.{u,v} D host site)

theorem replays : RawType.elaborate host scope branch.written = some branch.formed :=
  SignatureNativeCheckedGuardedTelescope.checked branch.head

def part : Attachment D := branch.common ▸ attachment (rule branch.head)

def motion : Motion branch.part := by
  obtain ⟨_, _, head, _, rfl⟩ := branch
  exact guardedMotion (rule head)

theorem smallAt (X : P.models.Obj) : Small.{u} (branch.part.total X) := by
  obtain ⟨_, _, head, ready, rfl⟩ := branch
  exact small (rule head) (displayedSmall (head.seed.family X).family (ready.result.small X)) (inputSmall head ready X)

/-- The original checked opening computes the relative cell fillers,
and the original seed lift provides the other side of the contraction. -/
def contracting {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f) :
    ContractedFibres (rawComparison branch.part f) := by
  obtain ⟨_, _, head, ready, rfl⟩ := branch
  exact rawContraction (rule head) f (ofLift (head.seed.change f) (ready.seed f marked)) (cells head ready f marked)

def original (model : Model branch.part) : Model (attachment (rule branch.head)) := by
  obtain ⟨_, _, _, _, rfl⟩ := branch
  exact model

end Clause

variable {n : Nat} (written : Fin n → Clause.{u,v} D host site)

abbrev parts := fun i => (written i).part
abbrev motions := fun i => (written i).motion
abbrev installedPrefix := extend (joint (parts written)) (jointMotion (parts written) (motions written))

/-- Assemble a finite family of actually checked guarded branches from
their original recipes, retaining the earlier model and contracting
every outgoing original marked roof nerve in all degrees. -/
def compiled (geometry : ResultGeometry D) (prior : SignatureNativeRawRoofInitiality.Model P) :
    SignatureNativeRawRoofInitiality.Model (installedPrefix written) :=
  install (parts written) (motions written) geometry.small (fun i => (written i).smallAt) prior
    (fun f marked => (geometry.uniform f marked).kan) (fun f marked i => (written i).contracting f marked)

theorem compiled_retains (geometry : ResultGeometry D) (prior : SignatureNativeRawRoofInitiality.Model P) :
    (compiled written geometry prior).object.old = prior.object := rfl

/-- Read the selected name back over its original, possibly transported
checked endpoint; the other branches need not be replayed. -/
def branchModel (model : (installedPrefix written).models.Obj) (i : Fin n) :
    Model (attachment (rule (written i).head)) :=
  (written i).original ⟨model.display, name (parts written) model i⟩

def namedSeed (model : (installedPrefix written).models.Obj) (i : Fin n) :=
  let retained := branchModel written model i
  (oldLeg (rule (written i).head) retained.old).thenMap retained.name.value

def namedCell (model : (installedPrefix written).models.Obj) (i : Fin n) :=
  let retained := branchModel written model i
  (newLeg (rule (written i).head) retained.old).thenMap retained.name.value

/-- On every original guard, the actually selected new cell agrees
with the actually selected seed along the whole checked boundary. -/
theorem namedBoundary (model : (installedPrefix written).models.Obj) (i : Fin n) :
    let retained := branchModel written model i
    let branch := rule (written i).head
    (guardValue branch retained.old).thenMap (namedSeed written model i) =
      (includeGuard branch retained.old).thenMap (namedCell written model i) := by
  dsimp only [namedSeed, namedCell]
  exact congrArg (fun f => f.thenMap (branchModel written model i).name.value)
    (SignatureNativePrefixCellAttachment.glue (includeGuard (rule (written i).head) (branchModel written model i).old)
      (guardValue (rule (written i).head) (branchModel written model i).old))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedGuardedBatchRoofs
