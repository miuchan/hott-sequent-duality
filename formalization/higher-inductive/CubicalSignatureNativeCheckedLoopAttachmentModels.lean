import CubicalSignatureNativeCheckedLoopDisplays
import CubicalSignatureNativeSmallAttachmentModels
import CubicalSignatureAdaptiveRoofNerves
import CubicalSignatureGuardedCarrierReflection
import CubicalSignatureNativeSmallAttachmentInitiality
import CubicalSignatureNativeCheckedLoopKanCompletion

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopAttachmentModels

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed)
open SignatureNativeCheckedLoopDisplays
  (Models underlying readAttachment fromDisplay read_from fromArrow arrow_reads arrows_ext)
open SignatureNativePrefixLoopAttachment (attachment projection mapAlong)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open PrincipalMatching (SortCategory)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality
  (Initial)
open SignatureNativeRelativeKanSmallness (Small)

universe u x y a b

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)

/-- The original loop attachment varies by the actual earlier arity map. -/
def attached : Attachment site.input where
  total X := attachment (site.input.space X)
  project X := projection (site.input.space X)
  map f := mapAlong (site.input.change f)
  map_id X := Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point.1) (site.input.change_id X)) rfl
  map_comp f g := Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point.1) (site.input.change_comp f g)) rfl

variable (host : Host.{u}) (accepted : AdmitsPoint site host)

abbrev checked := (installed site host accepted).models
abbrev attachments := category (attached site)

def read (X : Models site host accepted) : Model (attached site) :=
  ⟨underlying site host accepted X, readAttachment site host accepted X⟩

def write (X : Model (attached site)) : Models site host accepted :=
  fromDisplay site host accepted X.display X.name

theorem read_write (X : Model (attached site)) : read site host accepted (write site host accepted X) = X := by
  cases X with
  | mk display name =>
    exact congrArg (Model.mk display) (read_from site host accepted display name)

def readMap {X Y : Models site host accepted} (f : (checked site host accepted).Hom X Y) :
    Arrow (read site host accepted X) (read site host accepted Y) :=
  ⟨f.old.old, arrow_reads site host accepted f⟩

def readFunctor : Functor (checked site host accepted) (attachments site) where
  obj := read site host accepted
  map := readMap site host accepted
  map_id _ := Arrow.ext rfl rfl
  map_comp _ _ := Arrow.ext rfl rfl

theorem readMap_marked {X Y : Models site host accepted} (f : (checked site host accepted).Hom X Y) :
    Marked (attached site) (readMap site host accepted f) ↔ (installed site host accepted).Marked f :=
  Iff.rfl

def writeMap {X Y : Model (attached site)} (f : Arrow X Y) :
    (checked site host accepted).Hom (write site host accepted X) (write site host accepted Y) :=
  fromArrow site host accepted f.display (by
    have first := read_from site host accepted X.display X.name
    have next := read_from site host accepted Y.display Y.name
    exact (congrArg (fun name => name.value.thenMap f.value) first).trans
      (f.reads.trans (congrArg (fun name => ((attached site).map f.old).value.thenMap name.value) next.symm)))

def writeFunctor : Functor (attachments site) (checked site host accepted) where
  obj := write site host accepted
  map := writeMap site host accepted
  map_id _ := arrows_ext site host accepted rfl
  map_comp _ _ := arrows_ext site host accepted rfl

theorem writeMap_marked {X Y : Model (attached site)} (f : Arrow X Y) :
    (installed site host accepted).Marked (writeMap site host accepted f) ↔ Marked (attached site) f :=
  Iff.rfl

section Guarded

open SignatureNativePrefixGuardedEndpoints in
private theorem guarded_eq_of_identity {B : Context.{u}} {C : SortCategory.{x,y}}
    {carrier : Functor C (SignatureNativeDependentSorts.category B)} {paths : Paths carrier}
    {D : Shape paths} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}
    {X Y : Model rule} (old : X.old = Y.old) (f : Arrow X Y) (unchanged : HEq f.old (C.id X.old)) : X = Y := by
  rcases X with ⟨first, firstValue, firstOver, firstBoundary⟩
  rcases Y with ⟨next, nextValue, nextOver, nextBoundary⟩
  change first = next at old
  cases old
  have fOld : f.old = C.id first := eq_of_heq unchanged
  have preservation := f.preserves
  rw [fOld, entry.map_id, rule.input.change_id] at preservation
  have values : firstValue = nextValue := preservation
  cases values
  rfl

open SignatureNativePrefixGuardedEndpoints in
private theorem guarded_arrow_heq {B : Context.{u}} {C : SortCategory.{x,y}}
    {carrier : Functor C (SignatureNativeDependentSorts.category B)} {paths : Paths carrier}
    {D : Shape paths} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}
    {X Y first next : Model rule} (source : X = first) (target : Y = next)
    {f : Arrow X Y} {g : Arrow first next} (old : HEq f.old g.old) : HEq f g := by
  cases source
  cases target
  exact heq_of_eq (Arrow.ext (eq_of_heq old))

end Guarded

private def restoreMap (X : Models site host accepted) :
    (checked site host accepted).Hom (write site host accepted (read site host accepted X)) X :=
  let old := SignatureNativePrefixUniverseModels.Arrow.id (underlying site host accepted X)
  fromArrow site host accepted old (by
    have reads := read_from site host accepted (underlying site host accepted X) (readAttachment site host accepted X)
    exact (congrArg (fun name => name.value.thenMap old.value.value) reads).trans
      (congrArg (fun map => map.thenMap (readAttachment site host accepted X).value)
        ((attached site).map_id (underlying site host accepted X).old)).symm)

/-- Reading and naming restore the original checked universe, point and
    loop as a literal model. Both constructor equations detect equality
    over the identity of their prescribed old model. -/
theorem write_read (X : Models site host accepted) : write site host accepted (read site host accepted X) = X := by
  let restored := restoreMap site host accepted X
  have points : (write site host accepted (read site host accepted X)).old = X.old :=
    guarded_eq_of_identity rfl restored.old HEq.rfl
  exact guarded_eq_of_identity points restored (guarded_arrow_heq rfl points.symm HEq.rfl)

theorem write_read_map {X Y : Models site host accepted} (f : (checked site host accepted).Hom X Y) :
    HEq (writeMap site host accepted (readMap site host accepted f)) f := by
  have first := write_read site host accepted X
  have next := write_read site host accepted Y
  have firstPoint : (write site host accepted (read site host accepted X)).old = X.old :=
    congrArg (fun value => value.old) first
  have nextPoint : (write site host accepted (read site host accepted Y)).old = Y.old :=
    congrArg (fun value => value.old) next
  apply guarded_arrow_heq first next
  apply guarded_arrow_heq firstPoint nextPoint
  rfl

private theorem attachment_arrow_heq {X Y first next : Model (attached site)} (source : X = first) (target : Y = next)
    {f : Arrow X Y} {g : Arrow first next} (display : HEq f.display g.display) : HEq f g := by
  cases source
  cases target
  have same := eq_of_heq display
  cases f
  cases g
  cases same
  rfl

theorem read_write_map {X Y : Model (attached site)} (f : Arrow X Y) :
    HEq (readMap site host accepted (writeMap site host accepted f)) f :=
  attachment_arrow_heq site (read_write site host accepted X) (read_write site host accepted Y) HEq.rfl

private theorem functor_eq {D : SortCategory.{x,y}} {E : SortCategory.{a,b}} {first next : Functor D E}
    (objects : first.obj = next.obj)
    (arrows : ∀ {X Y : D.Obj} (f : D.Hom X Y), HEq (first.map f) (next.map f)) : first = next := by
  apply Functor.ext objects
  cases first
  cases next
  cases objects
  apply heq_of_eq
  funext _ _ f
  exact eq_of_heq (arrows f)

theorem read_then_write : (readFunctor site host accepted).comp (writeFunctor site host accepted) =
    Nerve.identity (checked site host accepted) :=
  functor_eq (funext (write_read site host accepted)) (write_read_map site host accepted)

theorem write_then_read : (writeFunctor site host accepted).comp (readFunctor site host accepted) =
    Nerve.identity (attachments site) :=
  functor_eq (funext (read_write site host accepted)) (read_write_map site host accepted)

abbrev checkedMarked {X Y : Models site host accepted} (f : (checked site host accepted).Hom X Y) :=
  (installed site host accepted).Marked f

abbrev CheckedLocalized := Localization.category (D := checked site host accepted) (checkedMarked site host accepted)

abbrev AttachmentsLocalized := Localization.category (D := attachments site) (Marked (attached site))

private abbrev checkedGraph := Localization.includeMaps (D := checked site host accepted) (checkedMarked site host accepted)
private abbrev attachmentGraph := Localization.includeMaps (D := attachments site) (Marked (attached site))

def readLocalized : Functor (CheckedLocalized site host accepted) (AttachmentsLocalized site) :=
  Localization.descend (D := checked site host accepted)
    (checkedMarked site host accepted) ((readFunctor site host accepted).comp (attachmentGraph site))
    (fun f mark => Localization.inverts (D := attachments site) (Marked (attached site)) (readMap site host accepted f)
      ((readMap_marked site host accepted f).2 mark))

def writeLocalized : Functor (AttachmentsLocalized site) (CheckedLocalized site host accepted) :=
  Localization.descend (D := attachments site) (Marked (attached site))
    ((writeFunctor site host accepted).comp (checkedGraph site host accepted))
    (fun f mark => Localization.inverts (D := checked site host accepted)
      (checkedMarked site host accepted) (writeMap site host accepted f)
      ((writeMap_marked site host accepted f).2 mark))

theorem readLocalized_graph : (checkedGraph site host accepted).comp (readLocalized site host accepted) =
    (readFunctor site host accepted).comp (attachmentGraph site) :=
  Functor.ext rfl HEq.rfl

theorem writeLocalized_graph : (attachmentGraph site).comp (writeLocalized site host accepted) =
    (writeFunctor site host accepted).comp (checkedGraph site host accepted) :=
  Functor.ext rfl HEq.rfl

private theorem localized_functor_eq {D : SortCategory.{x,y}} {E : SortCategory.{a,b}}
    (marked : ∀ {X Y}, D.Hom X Y → Prop)
    (first next : Functor (Localization.category marked) E)
    (same : (Localization.includeMaps marked).comp first = (Localization.includeMaps marked).comp next) :
    first = next := by
  let graph := (Localization.includeMaps marked).comp first
  let invert {X Y : D.Obj} (f : D.Hom X Y) (mark : marked f) : Inverse (graph.map f) :=
    mapInverse first (Localization.inverts marked f mark)
  exact (Localization.descend_unique marked graph invert first rfl).trans
    (Localization.descend_unique marked graph invert next same.symm).symm

theorem read_then_write_localized : (readLocalized site host accepted).comp (writeLocalized site host accepted) =
    Nerve.identity (CheckedLocalized site host accepted) := by
  apply localized_functor_eq (checkedMarked site host accepted)
  calc
    _ = ((checkedGraph site host accepted).comp (readLocalized site host accepted)).comp (writeLocalized site host accepted) := rfl
    _ = ((readFunctor site host accepted).comp (attachmentGraph site)).comp (writeLocalized site host accepted) :=
      congrArg (fun functor => functor.comp (writeLocalized site host accepted)) (readLocalized_graph site host accepted)
    _ = (readFunctor site host accepted).comp ((attachmentGraph site).comp (writeLocalized site host accepted)) := rfl
    _ = (readFunctor site host accepted).comp ((writeFunctor site host accepted).comp (checkedGraph site host accepted)) :=
      congrArg (readFunctor site host accepted).comp (writeLocalized_graph site host accepted)
    _ = ((readFunctor site host accepted).comp (writeFunctor site host accepted)).comp (checkedGraph site host accepted) := rfl
    _ = _ := congrArg (fun functor => functor.comp (checkedGraph site host accepted)) (read_then_write site host accepted)

theorem write_then_read_localized : (writeLocalized site host accepted).comp (readLocalized site host accepted) =
    Nerve.identity (AttachmentsLocalized site) := by
  apply localized_functor_eq (D := attachments site) (Marked (attached site))
  calc
    _ = ((attachmentGraph site).comp (writeLocalized site host accepted)).comp (readLocalized site host accepted) := rfl
    _ = ((writeFunctor site host accepted).comp (checkedGraph site host accepted)).comp (readLocalized site host accepted) :=
      congrArg (fun functor => functor.comp (readLocalized site host accepted)) (writeLocalized_graph site host accepted)
    _ = (writeFunctor site host accepted).comp ((checkedGraph site host accepted).comp (readLocalized site host accepted)) := rfl
    _ = (writeFunctor site host accepted).comp ((readFunctor site host accepted).comp (attachmentGraph site)) :=
      congrArg (writeFunctor site host accepted).comp (readLocalized_graph site host accepted)
    _ = ((writeFunctor site host accepted).comp (readFunctor site host accepted)).comp (attachmentGraph site) := rfl
    _ = _ := congrArg (fun functor => functor.comp (attachmentGraph site)) (write_then_read site host accepted)

private def renameArrow {D : SortCategory.{x,y}} {X Y first next : D.Obj} (source : X = first) (target : Y = next)
    (f : D.Hom X Y) : D.Hom first next := by
  cases source
  cases target
  exact f

private theorem renameArrow_heq {D : SortCategory.{x,y}} {X Y first next : D.Obj} (source : X = first) (target : Y = next)
    (f : D.Hom X Y) : HEq (renameArrow source target f) f := by
  cases source
  cases target
  rfl

private theorem map_arrow_heq {D : SortCategory.{x,y}} {E : SortCategory.{a,b}} (F : Functor D E)
    {X Y first next : D.Obj} (source : X = first) (target : Y = next)
    {f : D.Hom X Y} {g : D.Hom first next} (same : HEq f g) : HEq (F.map f) (F.map g) := by
  cases source
  cases target
  cases same
  rfl

private theorem equal_functor_map {D : SortCategory.{x,y}} {E : SortCategory.{a,b}} {F G : Functor D E}
    (same : F = G) {X Y : D.Obj} (arrow : D.Hom X Y) : HEq (F.map arrow) (G.map arrow) := by
  cases same
  rfl

private def initial_of_inverse {D : SortCategory.{x,y}} {E : SortCategory.{a,b}}
    (F : Functor D E) (G : Functor E D) (onSource : F.comp G = Nerve.identity D)
    (onTarget : G.comp F = Nerve.identity E) {start : D.Obj} (initial : Initial (D := D) start) :
    Initial (D := E) (F.obj start) where
  arrow target := renameArrow rfl (congrArg (fun functor => functor.obj target) onTarget) (F.map (initial.arrow (G.obj target)))
  unique target other := by
    have source : G.obj (F.obj start) = start := congrArg (fun functor => functor.obj start) onSource
    have finish : F.obj (G.obj target) = target := congrArg (fun functor => functor.obj target) onTarget
    let returned := renameArrow source rfl (G.map other)
    have undo : HEq returned (G.map other) := renameArrow_heq source rfl (G.map other)
    have forward : HEq (F.map (G.map other)) other := equal_functor_map onTarget other
    have reads : renameArrow rfl finish (F.map returned) = other := eq_of_heq
      ((renameArrow_heq rfl finish (F.map returned)).trans ((map_arrow_heq F source.symm rfl undo).trans forward))
    exact reads.symm.trans (congrArg (fun move => renameArrow rfl finish (F.map move)) (initial.unique (G.obj target) returned))

variable (base : ∀ X : P.models.Obj, Small.{u} (site.input.space X)) {X₀ : P.models.Obj}

abbrev candidate := write site host accepted (SignatureNativeSmallAttachmentCompletion.candidate (attached := attached site)
  base (SignatureNativeCheckedLoopKanCompletion.raw_small site X₀ (base X₀)))

theorem candidate_eq : candidate site host accepted base (X₀ := X₀) =
    SignatureNativeCheckedLoopKanCompletion.source site host accepted X₀ (base X₀) := rfl

/-- The generic attachment theorem applies to the actual written model
    over an initial earlier prefix, with the original native marks. -/
def localizedInitial (initial : Initial (D := P.models) X₀) :
    Initial (D := CheckedLocalized site host accepted) (candidate site host accepted base (X₀ := X₀)) :=
  initial_of_inverse (writeLocalized site host accepted) (readLocalized site host accepted)
    (write_then_read_localized site host accepted) (read_then_write_localized site host accepted)
    (SignatureNativeSmallAttachmentInitiality.localizedInitial (attached site) base
      (SignatureNativeCheckedLoopKanCompletion.raw_small site X₀ (base X₀)) initial)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopAttachmentModels
