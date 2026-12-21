import CubicalSignatureNativeAttachmentRoofCompletion
import CubicalSignatureNativeCheckedLoopAttachmentModels
import CubicalSignatureNativeInhabitedLoopInitiality

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopRoofInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed)
open SignatureNativeCheckedLoopAttachmentModels
  (attached checked readFunctor writeFunctor read_then_write read_write readMap_marked writeMap_marked)
open SignatureNativeCheckedLoopKanCompletion (raw_small source)
open SignatureNativeCheckedTwoPointsFree (inhabitedSite)
open SignatureNativePrefixPointedUniverseFree (pointProfile)
open SignatureNativeCodeLineInitiality (emptyFamily)
open SignatureNativeDependentSortInitiality (emptyOver emptyInitial)
open SignatureNativeSmallAttachmentModels (Marked)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureCocycleNerveInitiality (InitialAt transfer)
open SignatureNativeAttachmentRoofCompletion (contractCandidate)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves

universe u v w x y

noncomputable section

private def transOfEq {D : SortCategory.{v,w}} {E : SortCategory.{x,y}} {F G : Functor D E}
    (reads : F = G) : Transformation F G := by
  cases reads
  exact ⟨fun X => E.id (F.obj X), fun move => (E.then_id _).trans (E.id_then _).symm⟩

private def transInverse {D : SortCategory.{v,w}} {E : SortCategory.{x,y}} {F G : Functor D E}
    (reads : F = G) (X : D.Obj) : Inverse ((transOfEq reads).component X) := by
  cases reads
  exact ⟨E.id _, E.id_then _, E.id_then _⟩

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
variable (site : Site P.paths scope) (host : Host.{u}) (accepted : AdmitsPoint site host)
variable (small : ∀ X : P.models.Obj, Small.{u} (site.input.space X))

/-- The actual checked universe, point and loop have contractible original
marked roof nerves out of their native completed model. The all-degree
contraction uses the literal attachment completion and the checked model's
strict point-and-whole-loop readback. -/
def initialAt {start : P.models.Obj} (initial : Initial (D := P.models) start) :
    InitialAt (installed site host accepted).Marked (source site host accepted start (small start)) := by
  intro target
  let native := installed site host accepted
  let read := readFunctor site host accepted
  let write := writeFunctor site host accepted
  let geometric := candidate (attached := attached site) small (raw_small site start (small start))
  let oldSource := source site host accepted start (small start)
  have exactSource : read.obj oldSource = geometric := read_write site host accepted geometric
  let counit := transOfEq (read_then_write site host accepted)
  have marked : native.Marked (counit.component oldSource) :=
    native.isoMarked (transInverse (read_then_write site host accepted) oldSource)
  let roofs := contractCandidate small initial (raw_small site start (small start)) (read.obj target)
  exact transfer (Marked (attached site)) native.Marked native.hypercovers write read
    (fun f h => (writeMap_marked site host accepted f).mpr h)
    (fun f h => (readMap_marked site host accepted f).mpr h)
    counit oldSource target marked (exactSource.symm ▸ roofs)

private theorem inhabitedSmall (X : (Prefix.native pointProfile.{u}).models.Obj) :
    Small.{u} (inhabitedSite.input.space X) :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, by rintro ⟨⟩; exact ⟨PUnit.unit, rfl⟩⟩⟩

/-- This is the actual earlier strict initial model and the exact chosen
inhabited circle of `InhabitedLoopInitiality`, with all higher roof degrees. -/
def inhabited (host : Host.{u}) (accepted : AdmitsPoint inhabitedSite host) :
    InitialAt (installed inhabitedSite host accepted).Marked (SignatureNativeInhabitedLoopInitiality.model host accepted) :=
  initialAt inhabitedSite host accepted inhabitedSmall (emptyInitial pointProfile.{u})

end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopRoofInitiality
