import CubicalSignatureNativeCheckedLoopRoofInitiality
import CubicalSignatureNativeAttachmentMatchingLift
import CubicalSignatureNativeRawRoofInitiality

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopRoofContinuation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed)
open SignatureNativeCheckedLoopDisplays (underlying)
open SignatureNativeCheckedLoopAttachmentModels
  (attached readFunctor writeFunctor read_then_write read_write readMap_marked writeMap_marked)
open SignatureNativeCheckedLoopKanCompletion (raw_small source)
open SignatureNativeSmallAttachmentModels (Marked)
open SignatureNativeSmallAttachmentCompletion (candidate raw)
open SignatureNativeAttachmentRoofCompletion (EarlierRoofRetraction matchingSeed retractToEarlier contractFromEarlier)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureCocycleNerveInitiality (InitialAt transfer)
open SignatureNativeKanLeftLifting (Lifts nativeCompletion)
open SignatureNativeRawRoofInitiality (Model)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves

universe u

noncomputable section

private def counitOfEq {D : SortCategory.{u+1,u+1}} {F G : Functor D D} (reads : F = G) : Transformation F G := by
  cases reads
  exact ⟨fun X => D.id (F.obj X), fun move => (D.then_id _).trans (D.id_then _).symm⟩

private def counitInverse {D : SortCategory.{u+1,u+1}} {F G : Functor D D} (reads : F = G) (X : D.Obj) :
    Inverse ((counitOfEq reads).component X) := by
  cases reads
  exact ⟨D.id _, D.id_then _, D.id_then _⟩

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
variable (site : Site P.paths scope) (host : Host.{u}) (accepted : AdmitsPoint site host)
variable (small : ∀ X : P.models.Obj, Small.{u} (site.input.space X))

/-- A marked earlier leg changes the original loop arity by an actual
isomorphism. This includes the original fixed one-point arity. -/
abbrev ArityIso := ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
  {change : Iso (site.input.space X) (site.input.space Y) // change.forward = site.input.change f}

private abbrev geometric (start : P.models.Obj) :=
  candidate (attached := attached site) small (raw_small site start (small start))

private theorem matchingLifts (isomorphic : ArityIso site) {start X : P.models.Obj} (leg : P.models.Hom X start)
    (marked : P.Marked leg) : Lifts (matchingSeed (geometric site small start) leg).project :=
  let chart := isomorphic leg marked
  SignatureNativeAttachmentMatchingLift.loop site (geometric site small start) leg chart.val chart.property
    (nativeCompletion (raw (attached site) start).carrier (small start) (raw_small site start (small start)))

/-- The relative completion lifts each actual earlier roof through its
original left matching object and contracts back in every simplex degree. -/
def retractGeometric (isomorphic : ArityIso site) (start : P.models.Obj)
    (target : SignatureNativeSmallAttachmentModels.Model (attached site)) : EarlierRoofRetraction (geometric site small start) target :=
  retractToEarlier (geometric site small start) small target (fun X => raw_small site X (small X))
    (matchingLifts site small isomorphic)

/-- The exact checked loop can follow an earlier model with contracted
marked roofs. This uses the chosen completion and the original relative
matching maps on earlier roofs. -/
def initialAt (isomorphic : ArityIso site) {start : P.models.Obj} (earlier : InitialAt P.Marked start) :
    InitialAt (installed site host accepted).Marked (source site host accepted start (small start)) := by
  intro target
  let native := installed site host accepted
  let read := readFunctor site host accepted
  let write := writeFunctor site host accepted
  let chosen := geometric site small start
  let checked := source site host accepted start (small start)
  have exactSource : read.obj checked = chosen := read_write site host accepted chosen
  let counit := counitOfEq (read_then_write site host accepted)
  have mark : native.Marked (counit.component checked) :=
    native.isoMarked (counitInverse (read_then_write site host accepted) checked)
  let roofs := contractFromEarlier chosen small (read.obj target) (fun X => raw_small site X (small X))
    (matchingLifts site small isomorphic) (earlier (read.obj target).old)
  exact transfer (Marked (attached site)) native.Marked native.hypercovers write read
    (fun f h => (writeMap_marked site host accepted f).mpr h)
    (fun f h => (readMap_marked site host accepted f).mpr h)
    counit checked target mark (exactSource.symm ▸ roofs)

def extendModel (isomorphic : ArityIso site) (prior : Model P) : Model (installed site host accepted) :=
  ⟨source site host accepted prior.object (small prior.object), initialAt site host accepted small isomorphic prior.outgoing⟩

theorem extendModel_retains (isomorphic : ArityIso site) (prior : Model P) :
    (underlying site host accepted (extendModel site host accepted small isomorphic prior).object).old = prior.object := rfl

/-- A constant external input may be nonempty and dependent in its
internal cube coordinates, but all earlier arrows act by its identity. -/
def externalSite (P : Prefix B) (A : Context.{u}) : Site P.paths (Scope.empty A) where
  input := SignatureNativePrefixExpressions.external P.paths A
  generated := .fixed A
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

def externalArityIso (P : Prefix B) (A : Context.{u}) : ArityIso (externalSite P A) :=
  fun _ _ => ⟨⟨Map.identityMap A, Map.identityMap A, fun _ => rfl, fun _ => rfl⟩, rfl⟩

end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopRoofContinuation
