import CubicalSignatureNativePrefixGuardedEndpointLimits
import CubicalSignatureNativePrefixGuardedRoofComma
import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureMarkedComma

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCompletedCommaTerminal

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow GuardedRoof TerminalFibres terminalArrow terminalArrow_unique hypercovers EarlierRoof forgetRoof roofFunctor)
open SignatureNativePrefixGuardedRoofComma (After Before)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open SignatureCocycleNerveInitiality (constant Contraction)
open RoofLocalization (Transformation)
open RoofNerves GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (base : old.Supported D) (support : EndpointSupport old entry)
  (source target : Model rule) {common : Model rule}
  (left : Arrow source common) (right : Arrow target common) (marked : old.Marked right.old)

private abbrev native := SignatureNativePrefixGuardedEndpoints.category rule
private abbrev selected := (hypercovers base support).baseChange left right marked

/-- The actual marked pullback realizes both endpoint arrows in a
    single strict guarded roof. -/
def center : GuardedRoof source target :=
  ⟨(selected base support source target left right marked).val.apex,
    (selected base support source target left right marked).val.left,
    (selected base support source target left right marked).val.right,
    (selected base support source target left right marked).property⟩

variable (agree : ∀ roof : GuardedRoof source target, native.thenDo roof.left left = native.thenDo roof.right right)

private def toCenter (roof : GuardedRoof source target) :
    (After source target).Hom roof (center base support source target left right marked) :=
  let p := (selected base support source target left right marked).val
  ⟨p.lift roof.left roof.right (agree roof), p.lift_left _ _ _, p.lift_right _ _ _⟩

private theorem toCenter_unique (roof : GuardedRoof source target)
    (other : (After source target).Hom roof (center base support source target left right marked)) :
    other = toCenter base support source target left right marked agree roof :=
  Cocycle.Refinement.ext (D := native (rule := rule)) (fun {_ _} move => old.Marked move.old)
    ((selected base support source target left right marked).val.unique _ _ (agree roof)
      other.value other.left other.right)

/-- Every strict original refinement compares to the same marked
    pullback. This moves each receiving apex, with no field
    uniqueness condition on the individual earlier roofs. -/
def comparison : Transformation (Nerve.identity (After source target))
    (constant (After source target) (After source target) (center base support source target left right marked)) where
  component := toCenter base support source target left right marked agree
  natural {first next} move :=
    ((After source target).then_id (toCenter base support source target left right marked agree first)).symm ▸
      toCenter_unique base support source target left right marked agree first
        ((After source target).thenDo move (toCenter base support source target left right marked agree next))

def contraction : Contraction (After source target) :=
  ⟨center base support source target left right marked,
    .step (Nerve.transformationHomotopy (comparison base support source target left right marked agree))⟩

/-- For maps to the actual terminal guarded model, the needed
    compatibility follows from its universal property. Only the
    terminal arrow of the receiving target needs the original mark. -/
def contractionAtTerminal (fibres : TerminalFibres rule old.terminal.obj)
    (targetMarked : old.Marked (terminalArrow rule old.terminal fibres target).old) :
    Contraction (After source target) :=
  contraction base support source target (terminalArrow rule old.terminal fibres source)
    (terminalArrow rule old.terminal fibres target) targetMarked fun roof =>
      (terminalArrow_unique rule old.terminal fibres roof.apex
        (native.thenDo roof.left (terminalArrow rule old.terminal fibres source))).trans
      (terminalArrow_unique rule old.terminal fibres roof.apex
        (native.thenDo roof.right (terminalArrow rule old.terminal fibres target))).symm

section Under

variable (earlierAgree : ∀ roof : EarlierRoof source target,
  old.models.thenDo roof.left left.old = old.models.thenDo roof.right right.old)

private def oldToCenter (roof : EarlierRoof source target) :
    (Before source target).Hom roof (forgetRoof source target (center base support source target left right marked)) :=
  let p := (old.markedPullback left.old right.old marked).val.cone
  ⟨p.lift roof.left roof.right (earlierAgree roof), p.lift_left _ _ _, p.lift_right _ _ _⟩

private theorem oldToCenter_unique (roof : EarlierRoof source target)
    (other : (Before source target).Hom roof (forgetRoof source target (center base support source target left right marked))) :
    other = oldToCenter base support source target left right marked earlierAgree roof :=
  Cocycle.Refinement.ext old.Marked
    ((old.markedPullback left.old right.old marked).val.cone.unique _ _ (earlierAgree roof)
      other.value other.left other.right)

private abbrev fromEarlier := MarkedComma.category (roofFunctor source target)

private def underCenter (roof : EarlierRoof source target) : (fromEarlier source target roof).Obj :=
  ⟨center base support source target left right marked, oldToCenter base support source target left right marked earlierAgree roof⟩

private def underMove (roof : EarlierRoof source target) (X : (fromEarlier source target roof).Obj) :
    (fromEarlier source target roof).Hom X (underCenter base support source target left right marked earlierAgree roof) :=
  let compatibility := fun guarded => Arrow.ext (earlierAgree (forgetRoof source target guarded))
  let refined := toCenter base support source target left right marked compatibility X.model
  ⟨refined, oldToCenter_unique base support source target left right marked earlierAgree roof
    ((Before source target).thenDo X.route ((roofFunctor source target).map refined))⟩

/-- If the original cospan is compatible at every *earlier* roof, its
    guarded pullback also contracts the opposite comma over any earlier
    roof. The particular guarded choices are transported by the
    strict map into this common apex. -/
def oppositeCommaContraction (roof : EarlierRoof source target) : Contraction (fromEarlier source target roof) := by
  let point := underCenter base support source target left right marked earlierAgree roof
  refine ⟨point, .step (Nerve.transformationHomotopy ?_)⟩
  refine {
    component := underMove base support source target left right marked earlierAgree roof
    natural := ?_
  }
  intro X Y move
  apply Subtype.ext
  change (After source target).thenDo move.val
      (underMove base support source target left right marked earlierAgree roof Y).val =
    (After source target).thenDo
      (underMove base support source target left right marked earlierAgree roof X).val
      ((After source target).id point.model)
  exact (toCenter_unique base support source target left right marked
    (fun guarded => Arrow.ext (earlierAgree (forgetRoof source target guarded))) X.model
    ((After source target).thenDo move.val
      (underMove base support source target left right marked earlierAgree roof Y).val)).trans
    ((After source target).then_id
      (underMove base support source target left right marked earlierAgree roof X).val).symm

/-- The exact terminal cospan contracts the opposite comma for every
    original earlier roof, with literal maps into the same guarded
    pullback as the global contraction. -/
def oppositeCommaAtTerminal (fibres : TerminalFibres rule old.terminal.obj)
    (targetMarked : old.Marked (terminalArrow rule old.terminal fibres target).old)
    (roof : EarlierRoof source target) :
    Contraction (MarkedComma.category (roofFunctor source target) roof) :=
  oppositeCommaContraction base support source target (terminalArrow rule old.terminal fibres source)
    (terminalArrow rule old.terminal fibres target) targetMarked (fun r =>
      (old.terminal.unique (old.models.thenDo r.left (old.terminal.arrow source.old))).trans
        (old.terminal.unique (old.models.thenDo r.right (old.terminal.arrow target.old))).symm) roof

end Under

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCompletedCommaTerminal
