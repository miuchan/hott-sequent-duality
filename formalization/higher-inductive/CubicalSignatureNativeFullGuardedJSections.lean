import CubicalSignatureNativeFullGuardedJReflexivity
import CubicalSignatureNativeGuardResolutionSections

namespace NatCubical.Glue.Sections.SignatureNativeFullGuardedJSections

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativePrefixNativeResolvedCall (chosen chosen_at)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeFullGuardedJReflexivity (resolution prescribe argument point chosenGuard chosenGuard_over)
open SignatureNativeGuardResolutionExtension (extend evaluateGuard)
open SignatureNativeGuardResolutionSections (selected_over onGuard_reads)
open SignatureNativeGuardedCellFilling (pullFace)
open SignatureNativePrescribedResolutionFibres (Respects)
open SignatureNativeResolutionLocalization (reindex)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base) (X : P.models.Obj)

/-- The original modelwise choice of J, over the original unrefined site. -/
def originalChoice : Map (site.input.space X) (earlier.evaluate.resolution.arity.space X) where
  apply point := ⟨(point, (chosen_at type earlier.start earlier.call earlier.prepared.code.index
    (earlier.prepared.names (chosen type earlier.start earlier.call)) earlier.prepared.method earlier.prepared.typed
    earlier.represented X).apply point), rfl⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((chosen_at type earlier.start earlier.call earlier.prepared.code.index
    (earlier.prepared.names (chosen type earlier.start earlier.call)) earlier.prepared.method earlier.prepared.typed
    earlier.represented X).natural point sub))

abbrev originalValue := (originalChoice earlier X).thenMap (earlier.evaluate.read.map X)

private abbrev localRead := (SignatureNativeGuardedLocalizedJReflexivity.roof earlier face).resolution

private abbrev extended := extend site.parameter face (localRead earlier face)

private abbrev selectedTable := SignatureNativeGuardResolutionSections.selected site.parameter face
  (localRead earlier face) X (chosenGuard earlier face X) (chosenGuard_over earlier face X)

private abbrev unpinned := reindex earlier.evaluate.resolution (extended earlier face).toArgument

private def originalPair : Map (site.input.space X) ((unpinned earlier face).arity.space X) where
  apply point := ⟨((selectedTable earlier face X).apply point, (originalChoice earlier X).apply point), rfl⟩
  natural point sub := Subtype.ext (Prod.ext ((selectedTable earlier face X).natural point sub)
    ((originalChoice earlier X).natural point sub))

private abbrev q := ((unpinned earlier face).toArgument.map X)

private abbrev guard := pullFace face (((extended earlier face).toArgument.thenMap site.parameter).map X)

private theorem root_read {d : Nat} (cube : (site.input.space X).At d)
    (active : face.Holds ((site.parameter.map X).apply cube)) :
    (originalPair earlier face X).apply cube = ((prescribe earlier face).value.map X).apply
      ⟨(q earlier face X).apply ((originalPair earlier face X).apply cube), active⟩ := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  let original : ((SignatureNativePrefixCheckedBoundaries.onFace site face).input.space X).At d := ⟨cube, active⟩
  let faceChoice := SignatureNativeGuardResolutionSections.onGuard site.parameter face
    (localRead earlier face) X (chosenGuard earlier face X) (chosenGuard_over earlier face X)
  have selected : ((evaluateGuard site.parameter face (localRead earlier face)).map X).apply (faceChoice.apply original) =
      (chosenGuard earlier face X).apply original :=
    congrArg (fun map => map.apply original) (onGuard_reads site.parameter face (localRead earlier face) X
      (chosenGuard earlier face X) (chosenGuard_over earlier face X))
  exact (congrArg (fun (value : ((localRead earlier face).arity.space X).At d) => value.val.2) selected).symm

private theorem respects {d : Nat} (cube : (site.input.space X).At d) :
    Respects (q earlier face X) (guard earlier face X) ((prescribe earlier face).value.map X)
      ((originalPair earlier face X).apply cube) := by
  intro e probe active
  let value := (site.input.space X).restrict cube probe
  have moved := (originalPair earlier face X).natural cube probe
  have visible : face.Holds ((site.parameter.map X).apply value) :=
    (congrArg (fun point => (guard earlier face X).Holds ((q earlier face X).apply point)) moved) ▸ active
  exact moved.trans ((root_read earlier face X value visible).trans
    (congrArg ((prescribe earlier face).value.map X).apply (Subtype.ext (congrArg (q earlier face X).apply moved.symm))))

/-- Use the same original kernel choice for the global J and every
guarded slot. This gives a section of the full prescribed input in
each model, including the cubes outside the guard. -/
def selected : Map (site.input.space X) ((resolution earlier face).arity.space X) where
  apply cube := ⟨(originalPair earlier face X).apply cube, respects earlier face X cube⟩
  natural cube sub := Subtype.ext ((originalPair earlier face X).natural cube sub)

theorem selected_over : (selected earlier face X).thenMap ((argument earlier face).map X) = Map.identityMap _ := rfl

theorem selected_point : (selected earlier face X).thenMap ((point earlier face).map X) = originalValue earlier X := rfl

end
end NatCubical.Glue.Sections.SignatureNativeFullGuardedJSections
