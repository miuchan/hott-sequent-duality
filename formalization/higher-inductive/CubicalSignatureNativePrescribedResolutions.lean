import CubicalSignatureNativePrescribedResolutionFibres
import CubicalSignatureNativeResolutionLocalization
import CubicalSignatureNativePrefixResolutionDescent

namespace NatCubical.Glue.Sections.SignatureNativePrescribedResolutions

open BoundSides (CubeSub)
open FibreAxes (specialize lift_specialize_exterior)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof Uniform localized includeMaps shapes)
open SignatureNativeGuardedCellFilling (pullFace)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (resolution : Resolution S) (parameter : Morphism S (external P K))
  (face : CofibrantParameterFace Cofibrations.original K)

structure Prescribed where
  value : Morphism (guardShape S parameter face) resolution.arity
  over : value.thenMap resolution.toArgument = guardInclusion S parameter face

namespace Prescribed

variable {resolution parameter face} (chosen : Prescribed resolution parameter face)

private abbrev p := resolution.toArgument
private abbrev Guard := guardShape S parameter face
private abbrev guardAt (X : C.Obj) := pullFace face (parameter.map X)

abbrev space (X : C.Obj) := SignatureNativePrescribedResolutionFibres.Total (p.map X) (guardAt X) (chosen.value.map X)

private theorem splits (X : C.Obj) :
    (chosen.value.map X).thenMap (p.map X) = ((guardInclusion S parameter face).map X) :=
  congrArg (fun map => map.map X) chosen.over

private theorem value_at {X : C.Obj} {d : Nat} {cube : (resolution.arity.space X).At d}
    (point : (Guard.space X).At d) (reads : cube = (chosen.value.map X).apply point)
    (visible : (guardAt X).Holds ((p.map X).apply cube)) :
    cube = (chosen.value.map X).apply ⟨(p.map X).apply cube, visible⟩ :=
  reads.trans (congrArg (chosen.value.map X).apply (Subtype.ext
    ((congrArg (fun map => map.apply point) (chosen.splits X)).symm.trans (congrArg (p.map X).apply reads.symm))))

variable {X Y : C.Obj} (f : C.Hom X Y)

private theorem change_certificate {d : Nat} (point : (chosen.space X).At d) :
    SignatureNativePrescribedResolutionFibres.Respects (p.map Y) (guardAt Y) (chosen.value.map Y)
      ((resolution.arity.change f).apply point.val) := by
  intro e probe visible
  let A := resolution.arity
  let prior := (A.space X).restrict point.val probe
  let after := (A.space Y).restrict ((A.change f).apply point.val) probe
  have moved : after = (A.change f).apply prior := (A.change f).natural point.val probe
  have base : (p.map Y).apply after = (S.change f).apply ((p.map X).apply prior) :=
    (congrArg (p.map Y).apply moved).trans (congrArg (fun map => map.apply prior) (p.natural f)).symm
  have clock : (parameter.map Y).apply ((p.map Y).apply after) = (parameter.map X).apply ((p.map X).apply prior) :=
    (congrArg (parameter.map Y).apply base).trans
      (congrArg (fun map => map.apply ((p.map X).apply prior)) (parameter.natural f)).symm
  have there : (guardAt X).Holds ((p.map X).apply prior) :=
    (congrArg (fun value => face.Holds value) clock) ▸ visible
  let active : (Guard.space X).At e := ⟨(p.map X).apply prior, there⟩
  have localRead : after = (chosen.value.map Y).apply ((Guard.change f).apply active) :=
    moved.trans ((congrArg (A.change f).apply (point.property probe there)).trans
      (congrArg (fun map => map.apply active) (chosen.value.natural f)))
  exact chosen.value_at ((Guard.change f).apply active) localRead visible

private def move : Map (chosen.space X) (chosen.space Y) where
  apply point := ⟨(resolution.arity.change f).apply point.val, chosen.change_certificate f point⟩
  natural point sub := Subtype.ext ((resolution.arity.change f).natural point.val sub)

private theorem motion_certificate {d : Nat} (point : (chosen.space (P f).apex).At d) :
    SignatureNativePrescribedResolutionFibres.Respects (p.map Y) (guardAt Y) (chosen.value.map Y)
      ((resolution.arity.motion f).apply point.val) := by
  intro e probe visible
  let A := resolution.arity
  let M := (P f).apex
  let old := exteriorMap probe
  let tick := specialize (probe 0)
  let prior := (A.space M).restrict point.val old
  let after := (A.space Y).restrict ((A.motion f).apply point.val) probe
  let atBase := (p.map M).apply point.val
  let baseMotion := (S.motion f).apply atBase
  let baseClock := (parameter.map M).apply atBase
  have readMotion : (p.map Y).apply ((A.motion f).apply point.val) = baseMotion :=
    (congrArg (fun map => map.apply point.val) (p.preserves f)).symm
  have clockMotion : (parameter.map Y).apply baseMotion = K.restrict baseClock CubeSub.weaken :=
    (congrArg (fun map => map.apply atBase) (parameter.preserves f)).symm
  have baseProbe : (p.map Y).apply after = (S.space Y).restrict baseMotion probe :=
    ((p.map Y).natural ((A.motion f).apply point.val) probe).symm.trans
      (congrArg (fun value => (S.space Y).restrict value probe) readMotion)
  have clock : (parameter.map Y).apply ((p.map Y).apply after) = (parameter.map M).apply ((p.map M).apply prior) := by
    exact (congrArg (parameter.map Y).apply baseProbe).trans
      (((parameter.map Y).natural baseMotion probe).symm.trans
        ((congrArg (fun value => K.restrict value probe) clockMotion).trans
          ((K.compose baseClock CubeSub.weaken probe).trans
            (((parameter.map M).natural atBase old).trans
              (congrArg (parameter.map M).apply ((p.map M).natural point.val old))))))
  have there : (guardAt M).Holds ((p.map M).apply prior) :=
    (congrArg (fun value => face.Holds value) clock) ▸ visible
  let active : (Guard.space M).At e := ⟨(p.map M).apply prior, there⟩
  have named : (A.motion f).apply prior = (chosen.value.map Y).apply ((Guard.motion f).apply active) :=
    (congrArg (A.motion f).apply (point.property old there)).trans
      (congrArg (fun map => map.apply active) (chosen.value.preserves f))
  have specializeRead : after = (A.space Y).restrict ((A.motion f).apply prior) tick :=
    (congrArg ((A.space Y).restrict ((A.motion f).apply point.val)) (lift_specialize_exterior probe).symm).trans
      (((A.space Y).compose ((A.motion f).apply point.val) old.lift tick).symm.trans
        (congrArg (fun value => (A.space Y).restrict value tick) ((A.motion f).natural point.val old)))
  let atGuard := (Guard.space Y).restrict ((Guard.motion f).apply active) tick
  have localRead : after = (chosen.value.map Y).apply atGuard :=
    specializeRead.trans ((congrArg (fun value => (A.space Y).restrict value tick) named).trans
      ((chosen.value.map Y).natural ((Guard.motion f).apply active) tick))
  exact chosen.value_at atGuard localRead visible

private def motion : Map (chosen.space (P f).apex) (BrownMappingPaths.paths (chosen.space Y)) where
  apply point := ⟨(resolution.arity.motion f).apply point.val, chosen.motion_certificate f point⟩
  natural point sub := Subtype.ext ((resolution.arity.motion f).natural point.val sub)

/-- The constrained choices form an evaluated arity. Even a mixed probe of
the independent model clock reads the exact prescribed original member. -/
def arity : Shape P where
  space := chosen.space
  change := chosen.move
  change_id X := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) (resolution.arity.change_id X))
  change_comp f g := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) (resolution.arity.change_comp f g))
  motion := chosen.motion
  motion_lower f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) (resolution.arity.motion_lower f))
  motion_upper f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) (resolution.arity.motion_upper f))
  motion_graph f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) (resolution.arity.motion_graph f))

def inclusion : Morphism chosen.arity resolution.arity where
  map X := SignatureNativePrescribedResolutionFibres.forget (p.map X) (guardAt X) (chosen.value.map X)
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

/-- Imposing the original guarded assignment still leaves a denominator. -/
def refine : Resolution S where
  arity := chosen.arity
  toArgument := chosen.inclusion.thenMap p
  uniform X := SignatureNativePrescribedResolutionFibres.uniform (p.map X) (guardAt X) (chosen.value.map X)
    (chosen.splits X) (resolution.uniform X)

def pinned : Morphism (guardShape S parameter face) chosen.arity where
  map X := SignatureNativePrescribedResolutionFibres.pin (p.map X) (guardAt X) (chosen.value.map X) (chosen.splits X)
  natural f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point) (chosen.value.natural f))
  preserves f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point) (chosen.value.preserves f))

theorem pinned_reads : chosen.pinned.thenMap chosen.inclusion = chosen.value :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem pinned_over : chosen.pinned.thenMap chosen.refine.toArgument = guardInclusion S parameter face :=
  (congrArg (fun map => map.thenMap p) chosen.pinned_reads).trans chosen.over

theorem reads {X : C.Obj} {d : Nat} (point : (chosen.arity.space X).At d)
    (visible : (guardAt X).Holds ((chosen.refine.toArgument.map X).apply point)) :
    (chosen.inclusion.map X).apply point = (chosen.value.map X).apply ⟨(chosen.refine.toArgument.map X).apply point, visible⟩ :=
  SignatureNativePrescribedResolutionFibres.reads (p.map X) (guardAt X) (chosen.value.map X) point visible

variable {T : Shape P} (read : Morphism resolution.arity T)

/-- A chosen guarded assignment refines the original roof, preserving its
localized value and imposing the chosen read literally wherever active. -/
def roof : Roof S T := ⟨chosen.refine, chosen.inclusion.thenMap read⟩

theorem localized_exact : (chosen.roof read).localizedMap = (⟨resolution, read⟩ : Roof S T).localizedMap :=
  Roof.refine_reads (includeMaps P) (Localization.inverts (D := shapes P) Uniform)
    (chosen.roof read) ⟨resolution, read⟩ chosen.inclusion rfl rfl

end Prescribed

end
end NatCubical.Glue.Sections.SignatureNativePrescribedResolutions
