import CubicalSignatureNativeTorusRequestAttachment

namespace NatCubical.Glue.Sections.SignatureNativeTorusRequestFifthUniformRepair

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusRequestAttachment
  (Horns Fifth fifthGuard fifthBoundary hornsQuotient quotient quotient_seed quotient_cell quotient_onto)
open SignatureNativePrefixCellAttachment (seed cell glue descend ext)
open SignatureNativePrefixCellAttachmentCubes (product_ext)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeCheckedTorusRecordedGuard (seedIn cellIn)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRawTorusProduct (boundaryInclusion)
open SignatureNativeTorusCommonAttachments (faceMap globular)
open SignatureNativeSqueezedAttachmentUniform (boundary)
open SignatureNativeGuardedCellFilling (pathRequest)
open SignatureMixedFramePullbacks (constantLine)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open SignatureNativeUniformNameMotion (trajectory endpointRequest)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (constant paths)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

private abbrev hornSeed := seed (fifthGuard (scope := scope)) (fifthBoundary reader)

section Extension

variable {E B : Context.{u}} {over : Map E B}

/-- Extend any fixed data on the request horns across the actual
    written fifth boundary, whenever the requested projection is uniform. -/
theorem extend (uniform : UniformFillers (over := over) Cofibrations.original)
    (onHorn : Map (Horns reader) E) (base : Map (Fifth reader) B)
    (fits : onHorn.thenMap over = (hornSeed reader).thenMap base) :
    ∃ onFifth : Map (Fifth reader) E,
      (hornSeed reader).thenMap onFifth = onHorn ∧ onFifth.thenMap over = base := by
  let shape := fifthGuard (scope := scope)
  let attaches := fifthBoundary reader
  have exactGuard : (attaches.thenMap onHorn).thenMap over = shape.thenMap ((cell shape attaches).thenMap base) :=
    (congrArg attaches.thenMap fits).trans (congrArg (fun map => map.thenMap base) (glue shape attaches))
  obtain ⟨cube, onBoundary, atBase⟩ := (boundary scope.total) over uniform (attaches.thenMap onHorn)
    ((cell shape attaches).thenMap base) exactGuard
  exact ⟨descend shape attaches onHorn cube onBoundary.symm, rfl, ext shape attaches fits atBase⟩

end Extension

section Descent

private abbrev withQ {S T : Context.{u}} (f : Map S T) := tensor f (Map.identityMap scope.total)
private abbrev namedHorn := withQ (scope := scope) seedIn.{u}
private abbrev namedCell := withQ (scope := scope) cellIn.{u}

variable {E : Context.{u}}
  (before : Map (Product Globular.{u} scope.total) E) (onHorns : Map (Horns reader) E)
  (same : (namedHorn (scope := scope)).thenMap before = (hornsQuotient reader).thenMap onHorns)

include same in
/-- The fifth interior is retained literally by the request quotient.
    Only the original horn restriction needs to descend. -/
theorem descend_fifth : ∃ after : Map (Fifth reader) E,
    (quotient reader).thenMap after = before ∧ (hornSeed reader).thenMap after = onHorns := by
  let newCell := (namedCell (scope := scope)).thenMap before
  have coherent : (fifthBoundary reader).thenMap onHorns = (fifthGuard (scope := scope)).thenMap newCell :=
    (congrArg (withQ (scope := scope) (faceMap globular.{u})).thenMap same.symm).trans
      (congrArg (fun map => (withQ (scope := scope) map).thenMap before)
        (glue boundaryInclusion.{u} (faceMap globular.{u})))
  let chosen := descend (fifthGuard (scope := scope)) (fifthBoundary reader) onHorns newCell coherent
  refine ⟨chosen, ?_, rfl⟩
  apply product_ext boundaryInclusion.{u} (faceMap globular.{u}) scope.total
  · exact (congrArg (fun map => map.thenMap chosen) (quotient_seed reader)).trans same.symm
  · exact congrArg (fun map => map.thenMap chosen) (quotient_cell reader)

end Descent

section PathDescent

variable {E B : Context.{u}} {over : Map E B}
  (base : Map (Fifth reader) B)
  (whole : RelativeMapHomotopy ((quotient reader).thenMap base) over)
  (correctedHorn : RelativeMapHomotopy ((hornSeed reader).thenMap base) over)

/-- A raw fifth correction descends with both endpoints and the full
    canonical horn correction, provided those horn paths agree exactly. -/
theorem descend_motion
    (agrees : (namedHorn (scope := scope)).thenMap (trajectory whole) =
      (hornsQuotient reader).thenMap (trajectory correctedHorn)) :
    ∃ lifted : RelativeMapHomotopy base over,
      (∀ side, (quotient reader).thenMap (lifted.atEnd side).value = (whole.atEnd side).value) ∧
      (hornSeed reader).thenMap (trajectory lifted) = trajectory correctedHorn := by
  obtain ⟨through, raw, horns⟩ := descend_fifth reader (trajectory whole) (trajectory correctedHorn) agrees
  let lifted : RelativeMapHomotopy base over := {
    line := through.apply
    natural := through.natural
    lineAt := by
      intro d point
      obtain ⟨input, rfl⟩ := quotient_onto reader point
      exact (congrArg (fun map => over.apply (map.apply input)) raw).trans (whole.lineAt input) }
  exact ⟨lifted, fun side => Map.equal_of_apply_eq fun point =>
    congrArg (fun cube => E.restrict cube (CubeSub.close side)) (congrArg (fun map => map.apply point) raw), horns⟩

end PathDescent

section Comparison

variable {A E Q : Context.{u}} {over : Map E Q} {parameter : Map A Q} (comparison : RelativeMapHomotopy parameter over)
  (name : Map (Fifth reader) A)

private abbrev req := name.thenMap (endpointRequest comparison)
private abbrev original := name.thenMap (trajectory comparison)
private abbrev stationary := (name.thenMap (comparison.atEnd false).value).thenMap (constant E)

private theorem original_over : (original reader comparison name).thenMap (relativeEndsMap over) = req reader comparison name :=
  Map.equal_of_apply_eq fun p => RelativeEnds.ext over (comparison.lineAt (name.apply p)) rfl

private theorem stationary_over
    (same : name.thenMap (comparison.atEnd false).value = name.thenMap (comparison.atEnd true).value) :
    (stationary reader comparison name).thenMap (relativeEndsMap over) = req reader comparison name := by
  apply Map.equal_of_apply_eq
  intro d p
  let low := (comparison.atEnd false).value.apply (name.apply p)
  apply RelativeEnds.ext
  · exact (over.natural low CubeSub.weaken).symm.trans
      (congrArg (fun q => Q.restrict q CubeSub.weaken) ((comparison.atEnd false).over (name.apply p)))
  · funext side
    refine (restrict_weaken_close E low side).trans ?_
    cases side
    · rfl
    · exact congrArg (fun map => map.apply p) same

variable (same : name.thenMap (comparison.atEnd false).value = name.thenMap (comparison.atEnd true).value)

private abbrev ends (side : Bool) := if side then stationary reader comparison name else original reader comparison name

include same in
private theorem fits (side : Bool) : (ends reader comparison name side).thenMap (relativeEndsMap over) = req reader comparison name := by
  cases side
  · exact original_over reader comparison name
  · exact stationary_over reader comparison name same

private abbrev goal := pathRequest (relativeEndsMap over) (constantLine (req reader comparison name))
  (ends reader comparison name) (fits reader comparison name same)

variable (onHorns : RelativeMapHomotopy ((hornSeed reader).thenMap (req reader comparison name)) (relativeEndsMap over))

include same in
/-- If the target has uniform fillers over its parameter, an exact
    stationary correction on the common request horns extends across
    the whole fifth name, keeping both comparison endpoints. -/
theorem extend_stationary (uniform : UniformFillers (over := over) Cofibrations.original)
    (reads : ∀ side, (onHorns.atEnd side).value = (hornSeed reader).thenMap (ends reader comparison name side)) :
    ∃ corrected : RelativeMapHomotopy (req reader comparison name) (relativeEndsMap over),
      (∀ side, (corrected.atEnd side).value = ends reader comparison name side) ∧
      (hornSeed reader).thenMap (trajectory corrected) = trajectory onHorns := by
  have correct : (trajectory onHorns).thenMap (relativeEndsMap (relativeEndsMap over)) =
      (hornSeed reader).thenMap (goal reader comparison name same) := by
    apply Map.equal_of_apply_eq
    intro d p
    exact RelativeEnds.ext _ (onHorns.lineAt p) (funext fun side => congrArg (fun m => m.apply p) (reads side))
  obtain ⟨full, onName, projects⟩ := extend reader (relativeEndsUniform (relativeEndsMap over) (relativeEndsUniform over uniform))
    (trajectory onHorns) (goal reader comparison name same) correct
  let line : RelativeMapHomotopy (req reader comparison name) (relativeEndsMap over) :=
    ⟨full.apply, fun p => congrArg (fun m => (m.apply p).named) projects, full.natural⟩
  exact ⟨line, fun side => Map.equal_of_apply_eq fun p => congrArg (fun m => (m.apply p).point side) projects, onName⟩

end Comparison
end
end NatCubical.Glue.Sections.SignatureNativeTorusRequestFifthUniformRepair
