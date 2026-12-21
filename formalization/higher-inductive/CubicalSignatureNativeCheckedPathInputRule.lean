import CubicalSignatureNativeCheckedPathInputSyntax
import CubicalSignatureNativePathInputRule

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPathInputRule

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureKaposiKovacsDecodedFields (FibreLine)
open SignatureNativeDependentSorts (Model)
open SignatureNativeDependentSortDisplays (fibrant classify decode_classify unpack unpack_projection)
open SignatureNativeMemberPathTraceMaps (Realization pathDomain pathReading)
open SignatureNativeRecursiveLoopCell (Index Total)
open SignatureNativePathInputRule
  (PathInput evaluatedModel input nameInput pathsAtIndex pairIndex pairEnd rule guard_side boundary_endpoint)
open SignatureNativeArityMotions (projection)
open SignatureNativeArityRelativeIdentities (write)

universe u

noncomputable section

variable {B : Context.{u}} (X : Model B) (host : Host.{u})
  (reflexive : host.identity.converts (pathDomain (Index X)).name (pathDomain (Index X)).name)
  (source : Realization (Index X))
  (chart : source.binders.upper.lift.thenMap (pathDomain (Index X)).name = classify X)

private def checkedMeaning := (pathReading host (Index X) reflexive).meaning.substitute source.binders.upper.lift

include chart in
private theorem checkedFamily : (source.model host reflexive).family = fibrant X :=
  (congrArg Russell.decodeFibrant chart).trans (decode_classify X)

private def retagPath {C : Context.{u}} {first next : Fibrant.{u+1,u} C} (same : first = next)
    (line : RelativeMapHomotopy (Map.identityMap C) first.family.projection) :
    RelativeMapHomotopy (Map.identityMap C) next.family.projection :=
  cast (congrArg (fun family => RelativeMapHomotopy (Map.identityMap C) family.family.projection) same) line

private def retagMember {C : Context.{u}} {first next : Fibrant.{u+1,u} C} (same : first = next)
    (member : Map C first.family.total) : Map C next.family.total :=
  cast (congrArg (fun family => Map C family.family.total) same) member

private theorem retag_endpoint {C : Context.{u}} {first next : Fibrant.{u+1,u} C} (same : first = next)
    (line : RelativeMapHomotopy (Map.identityMap C) first.family.projection) (side : Bool) :
    ((retagPath same line).atEnd side).value = retagMember same (line.atEnd side).value := by
  cases same
  rfl

/-- Decode the chosen proof in the actual accepted identity family and identify its index chart. -/
def decodedProof : RelativeMapHomotopy (Map.identityMap (Index X)) (fibrant X).family.projection :=
  retagPath (checkedFamily X host reflexive source chart) (source.model host reflexive).path

/-- The two boundary terms are the checked local variables in the written identity annotation. -/
def checkedEndpoint (side : Bool) : Map (Index X) (Total X) :=
  (retagMember (checkedFamily X host reflexive source chart)
    (if side then (checkedMeaning X host reflexive source).next else (checkedMeaning X host reflexive source).first)).thenMap (unpack X)

private theorem original_endpoint (side : Bool) : ((source.model host reflexive).path.atEnd side).value =
    if side then (checkedMeaning X host reflexive source).next else (checkedMeaning X host reflexive source).first :=
  (Map.equal_of_apply_eq fun point => (source.localLine host reflexive).line.end_at point side).trans
    (FibreLine.ofProof_endpoint (checkedMeaning X host reflexive source) ((pathReading host (Index X) reflexive).proofAt source.path) side)

def line : RelativeMapHomotopy (Map.identityMap (Index X)) X.projection.value where
  line point := (unpack X).apply ((decodedProof X host reflexive source chart).line point)
  lineAt point :=
    (congrArg (fun map => map.apply ((decodedProof X host reflexive source chart).line point)) (unpack_projection X)).trans
      ((decodedProof X host reflexive source chart).lineAt point)
  natural point sub := ((unpack X).natural ((decodedProof X host reflexive source chart).line point) sub.lift).trans
    (congrArg (unpack X).apply ((decodedProof X host reflexive source chart).natural point sub))

theorem line_endpoint (side : Bool) : ((line X host reflexive source chart).atEnd side).value =
    checkedEndpoint X host reflexive source chart side := by
  have square : ((line X host reflexive source chart).atEnd side).value =
      (((decodedProof X host reflexive source chart).atEnd side).value).thenMap (unpack X) :=
    Map.equal_of_apply_eq fun point => (unpack X).natural ((decodedProof X host reflexive source chart).line point) (CubeSub.close side)
  exact square.trans (congrArg (fun member => member.thenMap (unpack X))
    ((retag_endpoint (checkedFamily X host reflexive source chart) (source.model host reflexive).path side).trans
      (congrArg (retagMember (checkedFamily X host reflexive source chart)) (original_endpoint X host reflexive source side))))

private def pairAt {d : Nat} (point : (Index X).At d) : ((SignatureNativePathInputRule.endpointPair B).space X).At d :=
  let lower := (line X host reflexive source chart).atEnd false
  let upper := (line X host reflexive source chart).atEnd true
  ⟨(lower.value.apply point, upper.value.apply point), (upper.over point).trans (lower.over point).symm⟩

/-- Retain the checked proof and its actual endpoint members above the same decoded index. -/
def operand {d : Nat} (point : (Index X).At d) : PathInput X d where
  parameter := pairAt X host reflexive source chart point
  line := (line X host reflexive source chart).line point
  endpoint side := by cases side <;> rfl
  projects := ((line X host reflexive source chart).lineAt point).trans
    (congrArg (fun index => (Index X).restrict index CubeSub.weaken)
      (((line X host reflexive source chart).atEnd false).over point).symm)

def operands : Map (Index X) ((pathsAtIndex B).space X) where
  apply point := write (projection B) (pairIndex B) (pairEnd B) (operand X host reflexive source chart point)
  natural point sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (((line X host reflexive source chart).atEnd false).value.natural point sub)
      (((line X host reflexive source chart).atEnd true).value.natural point sub)))
    ((line X host reflexive source chart).natural point sub))

/-- On both written signed faces the generated rule reads the corresponding original checked local. -/
theorem boundary_reads {d : Nat} (point : (Index X).At d) (side : Bool) :
    ((rule B).boundary X).apply ⟨nameInput (operand X host reflexive source chart point) (RelativeMapHomotopy.endPosition side),
      (guard_side (nameInput (operand X host reflexive source chart point) (RelativeMapHomotopy.endPosition side))).mpr ⟨side, rfl⟩⟩ =
      (checkedEndpoint X host reflexive source chart side).apply point := by
  refine (boundary_endpoint (operand X host reflexive source chart point) side).trans ?_
  have named := congrArg (fun map => map.apply point) (line_endpoint X host reflexive source chart side)
  cases side <;> exact named

/-- At the fresh generalized clock, the compiled model displays the complete proof it received. -/
theorem evaluated_reads {d : Nat} (point : (Index X).At d) :
    (evaluatedModel X).value.apply
      (nameInput (operand X host reflexive source chart ((Index X).restrict point CubeSub.weaken))
        (SignatureNativePathInputRule.newestClock d)) = (line X host reflexive source chart).line point := by
  change SignatureNativePathInputRule.evaluateCube (Total X)
    ((line X host reflexive source chart).line ((Index X).restrict point CubeSub.weaken))
    (SignatureNativePathInputRule.newestClock d) = _
  rw [← (line X host reflexive source chart).natural point CubeSub.weaken]
  exact SignatureNativePathInputRule.evaluateCube_generic (Total X) ((line X host reflexive source chart).line point)

section Realization

variable (chosen : RelativeMapHomotopy (Map.identityMap (Index X)) (fibrant X).family.projection)

/-- Install any chosen native relative line into the actual accepted small identity field. -/
def install : Realization (Index X) := SignatureNativeMemberPathTraceMaps.realizeCode (classify X)
  (retagPath (decode_classify X).symm chosen)

theorem install_chart : (install X chosen).binders.upper.lift.thenMap (pathDomain (Index X)).name = classify X :=
  ((install X chosen).sampled_code).trans rfl

private theorem retag_model {C : Context.{u}} {first next : SignatureNativeMemberPathTraceMaps.Model C}
    (same : first = next) {value : Fibrant.{u+1,u} C} (chart : next.family = value) :
    retagPath ((congrArg SignatureNativeMemberPathTraceMaps.Model.family same).trans chart) first.path =
      retagPath chart next.path := by
  cases same
  rfl

private theorem retag_inverse {C : Context.{u}} {first next : Fibrant.{u+1,u} C} (same : first = next)
    (path : RelativeMapHomotopy (Map.identityMap C) next.family.projection) :
    retagPath same (retagPath same.symm path) = path := by
  cases same
  rfl

/-- The native checker, literal proof chart and generated rule can use every original relative line. -/
theorem decodedProof_install : decodedProof X host reflexive (install X chosen) (install_chart X chosen) = chosen :=
  (retag_model (SignatureNativeMemberPathTraceMaps.realizeCode_model (classify X)
    (retagPath (decode_classify X).symm chosen) host reflexive) (decode_classify X)).trans
      (retag_inverse (decode_classify X) chosen)

theorem evaluated_reads_install {d : Nat} (point : (Index X).At d) :
    (evaluatedModel X).value.apply
      (nameInput (operand X host reflexive (install X chosen) (install_chart X chosen) ((Index X).restrict point CubeSub.weaken))
        (SignatureNativePathInputRule.newestClock d)) = (unpack X).apply (chosen.line point) :=
  (evaluated_reads X host reflexive (install X chosen) (install_chart X chosen) point).trans
    (congrArg (fun relative : RelativeMapHomotopy (Map.identityMap (Index X)) (fibrant X).family.projection =>
      (unpack X).apply (relative.line point)) (decodedProof_install X host reflexive chosen))

end Realization

end
end NatCubical.Glue.Sections.SignatureNativeCheckedPathInputRule
