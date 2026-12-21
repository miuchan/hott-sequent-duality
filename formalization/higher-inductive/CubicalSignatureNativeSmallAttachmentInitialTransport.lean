import CubicalSignatureNativeSmallAttachmentExtensionUnit
import CubicalSignatureNativeSmallAttachmentInitiality
import CubicalSignatureLocalizedRestrictionInitiality

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentInitialTransport

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment restrictModel restrictArrow restrict restrictSeeded)
open SignatureNativeSmallAttachmentModels (Arrow Marked category)
open SignatureNativeSmallAttachmentRelativeInitiality (Seeded Move join_localized)
open SignatureNativeSmallAttachmentHomotopy (Localized includeMaps)
open SignatureNativeSmallAttachmentPushout (Source Target extendModel extend unit evaluation unit_evaluation unit_natural)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection
open RoofLocalization (Functor Inverse)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) {A D : Context.{u}} (along : Map A D)
  (smallBase : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (smallCell : Small.{u} D)
  (lifting : ∀ X : P.models.Obj, Lifts (tensor (Map.identityMap (arity.space X)) along))

private abbrev restrictUnit (Y : Target arity (D := D)) :=
  restrictArrow arity along (SignatureNativeSmallAttachmentCompletion.unit smallBase Y)

private theorem restrictUnit_reads (Y : Target arity (D := D)) : restrictUnit arity along smallBase Y =
    SignatureNativeSmallAttachmentCompletion.unit smallBase (restrictModel arity along Y) := Arrow.ext rfl rfl

private abbrev liftsUnit (X : Source arity (A := A)) : Lifts (unit arity along X smallBase smallCell).value :=
  SignatureNativeSmallAttachmentExtensionUnit.unit_lifts arity along smallBase smallCell X (lifting X.old)

/-- Kan left lifting of the named shape change lets us restrict an
    initial model in the marked localization along that change. -/
def restrictInitial {start : Target arity (D := D)} (initial : Initial (D := Localized (attachment arity D)) start) :
    Initial (D := Localized (attachment arity A)) (restrictModel arity along start) :=
  Localization.restrictInitial (C := category (attachment arity A)) (D := category (attachment arity D))
    (fun {_ _} f => Marked (attachment arity A) f) (fun {_ _} f => Marked (attachment arity D) f)
    (extend arity along smallBase smallCell) (restrict arity along)
    (fun f proof => Localization.inverts (D := category (attachment arity A)) (fun {_ _} map => Marked (attachment arity A) map)
      (restrictArrow arity along f) ((SignatureNativeSmallAttachmentProducts.marked arity along f).2 proof))
    (fun X => unit arity along X smallBase smallCell) (unit_natural arity along smallBase smallCell)
    (fun X => SignatureNativeSmallAttachmentExtensionUnit.unitInverse arity along smallBase smallCell X
      (liftsUnit arity along smallBase smallCell lifting X)) initial
    (evaluation arity along smallBase smallCell start) (SignatureNativeSmallAttachmentCompletion.unit smallBase start)
    ((congrArg (fun map => Inverse ((includeMaps (attachment arity A)).map map)) (restrictUnit_reads arity along smallBase start)).mpr
      (SignatureNativeSmallAttachmentInitiality.unitInverse (attachment arity A) smallBase (restrictModel arity along start)))
    ((unit_evaluation arity along smallBase smallCell start).trans (restrictUnit_reads arity along smallBase start).symm)

section Seeded

variable (old : P.models.Obj)

private abbrev source := SignatureNativeSmallAttachmentRelativeInitiality.category (attachment arity A) old
private abbrev target := SignatureNativeSmallAttachmentRelativeInitiality.category (attachment arity D) old
private abbrev restrictSeed := restrictSeeded arity along old

def extendSeeded : Functor (source arity old (A := A)) (target arity old (D := D)) where
  obj X := ⟨extendModel arity along X.model smallBase smallCell, X.route⟩
  map f := ⟨(extend arity along smallBase smallCell).map f.val, f.property⟩
  map_id X := Subtype.ext ((extend arity along smallBase smallCell).map_id X.model)
  map_comp f g := Subtype.ext ((extend arity along smallBase smallCell).map_comp f.val g.val)

private def seededUnit (X : Seeded (attachment arity A) old) :
    Move X ((restrictSeed arity along old).obj ((extendSeeded arity along smallBase smallCell old).obj X)) :=
  ⟨unit arity along X.model smallBase smallCell, P.models.then_id X.route⟩

private def seededRetraction (X : Seeded (attachment arity A) old) :
    Move ((restrictSeed arity along old).obj ((extendSeeded arity along smallBase smallCell old).obj X)) X :=
  ⟨SignatureNativeSmallAttachmentExtensionUnit.retraction arity along smallBase smallCell X.model
    (liftsUnit arity along smallBase smallCell lifting X.model), P.models.then_id X.route⟩

private abbrev LocA := SignatureNativeSmallAttachmentRelativeInitiality.Localized (attachment arity A) old
private abbrev LocD := SignatureNativeSmallAttachmentRelativeInitiality.Localized (attachment arity D) old
private abbrev qA := SignatureNativeSmallAttachmentRelativeInitiality.includeMaps (attachment arity A) old

private def seededInverse (X : Seeded (attachment arity A) old) :
    Inverse ((qA arity old (A := A)).map (seededUnit arity along smallBase smallCell old X)) :=
  let Q := qA arity old (A := A)
  let retract := seededRetraction arity along smallBase smallCell lifting old X
  ⟨Q.map retract,
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (Subtype.ext
      (SignatureNativeSmallAttachmentExtensionUnit.retract_unit arity along smallBase smallCell X.model
        (liftsUnit arity along smallBase smallCell lifting X.model)))).trans (Q.map_id _)),
    (Q.map_comp _ _).symm.trans ((join_localized (attachment arity A) old
      (first := (source arity old (A := A)).thenDo retract (seededUnit arity along smallBase smallCell old X))
      (next := (source arity old (A := A)).id _)
      (SignatureNativeSmallAttachmentExtensionUnit.unit_retract_paths arity along smallBase smallCell X.model
        (liftsUnit arity along smallBase smallCell lifting X.model))).trans (Q.map_id _))⟩

private abbrev replaceD := SignatureNativeSmallAttachmentRelativeInitiality.completion (attachment arity D) old smallBase
private abbrev replaceA := SignatureNativeSmallAttachmentRelativeInitiality.completion (attachment arity A) old smallBase

private def compareSeeded (Y : Seeded (attachment arity D) old) :
    Move ((extendSeeded arity along smallBase smallCell old).obj ((restrictSeed arity along old).obj Y))
      ((replaceD arity smallBase old (D := D)).obj Y) :=
  ⟨evaluation arity along smallBase smallCell Y.model, P.models.then_id Y.route⟩

private def designated (Y : Seeded (attachment arity D) old) : Move Y ((replaceD arity smallBase old (D := D)).obj Y) :=
  ⟨SignatureNativeSmallAttachmentCompletion.unit smallBase Y.model, P.models.then_id Y.route⟩

private def designatedA (X : Seeded (attachment arity A) old) : Move X ((replaceA arity smallBase old (A := A)).obj X) :=
  ⟨SignatureNativeSmallAttachmentCompletion.unit smallBase X.model, P.models.then_id X.route⟩

private theorem designated_reads (Y : Seeded (attachment arity D) old) :
    (restrictSeed arity along old).map (designated arity smallBase old Y) =
      designatedA arity smallBase old ((restrictSeed arity along old).obj Y) :=
  Subtype.ext (restrictUnit_reads arity along smallBase Y.model)

/-- The transport also retains the prescribed old route, giving
    initiality in the localization of the original strict comma. -/
def restrictSeededInitial {start : Seeded (attachment arity D) old} (initial : Initial (D := LocD arity old (D := D)) start) :
    Initial (D := LocA arity old (A := A)) ((restrictSeed arity along old).obj start) :=
  Localization.restrictInitial (C := source arity old (A := A)) (D := target arity old (D := D))
    (fun {_ _} f => SignatureNativeSmallAttachmentRelativeInitiality.mark (attachment arity A) old f)
    (fun {_ _} f => SignatureNativeSmallAttachmentRelativeInitiality.mark (attachment arity D) old f)
    (extendSeeded arity along smallBase smallCell old) (restrictSeed arity along old)
    (fun f proof => Localization.inverts (D := source arity old (A := A))
      (fun {_ _} map => SignatureNativeSmallAttachmentRelativeInitiality.mark (attachment arity A) old map)
      ((restrictSeed arity along old).map f) ((SignatureNativeSmallAttachmentProducts.marked arity along f.val).2 proof))
    (seededUnit arity along smallBase smallCell old)
    (fun f => Subtype.ext (unit_natural arity along smallBase smallCell f.val))
    (seededInverse arity along smallBase smallCell lifting old) initial
    (compareSeeded arity along smallBase smallCell old start) (designated arity smallBase old start)
    ((congrArg (fun map => Inverse ((qA arity old (A := A)).map map)) (designated_reads arity along smallBase old start)).mpr
      (SignatureNativeSmallAttachmentRelativeInitiality.unitInverse (attachment arity A) old smallBase
        ((restrictSeed arity along old).obj start)))
    (Subtype.ext ((unit_evaluation arity along smallBase smallCell start.model).trans (restrictUnit_reads arity along smallBase start.model).symm))

end Seeded
end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentInitialTransport
