import CubicalSignatureNativeBasedJWholeComparison
import CubicalSignatureNativePointedEndpointFilling
import CubicalSignatureNativeRelativeSectionCubes

namespace NatCubical.Glue.Sections.SignatureNativeBasedJMethodPathTransport

open BoundSides (CubeSub)
open BasedIdentity (PointedFamily PointedMap Motive)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths relativeLower relativeLowerUniform constant)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)
open BrownDenominators (UniformFillers)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open SignatureNativeRelativeSectionCubes (pathMap)

universe u

noncomputable section

variable {C D : Presheaf.{u}} {source : PointedFamily.{u,u} C} {target : PointedFamily.{u,u} D}
  {change : Map C D} {base : PointedMap source target change}
  {before : Motive.{u,u,u} source} {after : Motive.{u,u,u} target}

/-- The original native map of the motives, accompanied by a path
    between the two reflexivity methods over the same target reflexivity.
    The chosen Kan operations need not be preserved. -/
structure MethodPath (base : PointedMap source target change)
    (before : Motive.{u,u,u} source) (after : Motive.{u,u,u} target) where
  values : FamilyMap before.over after.over base.basedMap
  method : RelativeMapHomotopy (change.thenMap target.reflexivity) after.over
  transported : (method.atEnd false).value = before.method.thenMap values.value
  chosen : (method.atEnd true).value = change.thenMap after.method

variable (comparison : MethodPath base before after)

private abbrev Request := (endpoint target.based false).pullback after.over
private abbrev requestMap := relativeLower after.over

private def targetPath : Map source.based (paths target.based) :=
  base.basedMap.thenMap ⟨target.contraction, target.contraction_natural⟩

private def firstFill : Map source.based (paths after.total) :=
  (⟨before.filler, before.filler_natural⟩ : Map source.based (paths before.total)).thenMap (applyPaths comparison.values.value)

private def lastFill : Map source.based (paths after.total) :=
  base.basedMap.thenMap ⟨after.filler, after.filler_natural⟩

private def endpointFill (side : Bool) : Map source.based (paths after.total) :=
  if side then lastFill (base := base) (after := after) else firstFill comparison

private theorem endpoint_cap (side : Bool) {d : Nat} (point : source.Based d) :
    (endpoint after.total false).apply ((endpointFill comparison side).apply point) =
      (comparison.method.atEnd side).value.apply point.parameter := by
  cases side with
  | false =>
    exact (comparison.values.value.natural (before.filler point) (CubeSub.close false)).trans
      ((congrArg comparison.values.value.apply
        (before.kan.cchmFilling.lower (before.box point) (Extent.empty_allowed d))).trans
        ((congrArg (fun move => move.apply point.parameter) comparison.transported).symm))
  | true =>
    exact (after.kan.cchmFilling.lower (after.box (base.basedMap.apply point)) (Extent.empty_allowed d)).trans
      ((congrArg (fun move => move.apply point.parameter) comparison.chosen).symm)

private theorem endpoint_base (side : Bool) {d : Nat} (point : source.Based d) :
    after.over.apply ((endpointFill comparison side).apply point) =
      (targetPath (base := base)).apply point := by
  cases side with
  | false =>
    exact (comparison.values.over (before.filler point)).trans
      ((congrArg base.basedMap.apply (before.filler_at point)).trans (base.contraction point))
  | true => exact after.filler_at (base.basedMap.apply point)

private def requestLine {d : Nat} (point : source.Based d) :
    (Request (after := after)).At (d+1) :=
  ⟨(comparison.method.line point.parameter, (constant (paths target.based)).apply ((targetPath (base := base)).apply point)),
    ((comparison.method.lineAt point.parameter).trans
      ((congrArg (fun value => target.based.restrict value CubeSub.weaken)
        (target.contraction_lower (base.basedMap.apply point)).symm).trans
          (Box.end_restrict (context := target.based)
            (target.contraction (base.basedMap.apply point)) CubeSub.weaken false))).symm⟩

private theorem requestLine_natural {d e : Nat} (point : source.Based d) (sub : CubeSub d e) :
    (Request (after := after)).restrict (requestLine comparison point) sub.lift =
      requestLine comparison (source.based.restrict point sub) :=
  Subtype.ext (Prod.ext (comparison.method.natural point.parameter sub)
    (((targetPath (base := base)).thenMap (constant (paths target.based))).natural point sub))

private theorem requestLine_end (side : Bool) {d : Nat} (point : source.Based d) :
    (requestMap (after := after)).apply ((endpointFill comparison side).apply point) =
      (Request (after := after)).restrict (requestLine comparison point) (CubeSub.close side) :=
  Subtype.ext (Prod.ext (endpoint_cap comparison side point)
    ((endpoint_base comparison side point).trans
      (restrict_weaken_close (paths target.based) ((targetPath (base := base)).apply point) side).symm))

private def squareRequest : Map source.based (relativeEnds (requestMap (after := after))) where
  apply point := ⟨requestLine comparison point, fun side => (endpointFill comparison side).apply point,
    fun side => requestLine_end comparison side point⟩
  natural point sub := RelativeEnds.ext _ (requestLine_natural comparison point sub)
    (funext fun side => (endpointFill comparison side).natural point sub)

private abbrev allowed := relativeEndsUniform (requestMap (after := after)) (relativeLowerUniform after.over after.kan)

/-- Lift the whole request with both chosen fillers prescribed. One
    coordinate is the original J contraction and the other compares
    the methods over the original target reflexivity. -/
def square : Map source.based (paths (paths after.total)) :=
  (squareRequest comparison).thenMap (allowed (after := after)).contractedFibres.centre

theorem square_exact :
    (square comparison).thenMap (relativeEndsMap (requestMap (after := after))) = squareRequest comparison :=
  Map.equal_of_apply_eq fun point =>
    (allowed (after := after)).contractedFibres.sectionAt ((squareRequest comparison).apply point)

theorem square_end_transported :
    (square comparison).thenMap (endpoint (paths after.total) false) = firstFill comparison :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun req => req.point false) (congrArg (fun m => m.apply point) (square_exact comparison))

theorem square_end_chosen :
    (square comparison).thenMap (endpoint (paths after.total) true) = lastFill (base := base) (after := after) :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun req => req.point true) (congrArg (fun m => m.apply point) (square_exact comparison))

/-- The original cap of the square is the supplied method path, not a
    separate comparison obtained by evaluating its two endpoints. -/
theorem square_cap :
    (square comparison).thenMap (applyPaths (endpoint after.total false)) =
      ⟨fun point => comparison.method.line point.parameter, fun p sub => comparison.method.natural p.parameter sub⟩ :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun req => req.named.val.1) (congrArg (fun m => m.apply point) (square_exact comparison))

theorem square_base {d : Nat} (point : source.Based d) :
    after.over.apply ((square comparison).apply point) =
      target.based.restrict (target.contraction (base.basedMap.apply point)) CubeSub.weaken.lift :=
  congrArg (fun req => req.named.val.2) (congrArg (fun m => m.apply point) (square_exact comparison))

/-- Compare the transported and recomputed J results over the same
    actual target proof. The square itself retains the complete fill. -/
def jComparison : RelativeMapHomotopy base.basedMap after.over where
  line point := (endpoint after.total true).apply ((square comparison).apply point)
  lineAt point :=
    (after.over.natural ((square comparison).apply point) (CubeSub.close true)).symm.trans
      ((congrArg (fun value => target.based.restrict value (CubeSub.close true)) (square_base comparison point)).trans
        ((Box.end_restrict (target.contraction (base.basedMap.apply point)) CubeSub.weaken true).symm.trans
          (congrArg (fun value => target.based.restrict value CubeSub.weaken)
            (target.contraction_upper (base.basedMap.apply point)))))
  natural point sub := ((square comparison).thenMap (applyPaths (endpoint after.total true))).natural point sub

theorem jComparison_transported : ((jComparison comparison).atEnd false).value =
    before.eliminateMap.thenMap comparison.values.value := by
  apply Map.equal_of_apply_eq
  intro d input
  have first := congrArg (fun m => m.apply input) (square_end_transported comparison)
  exact ((endpoint after.total true).natural ((square comparison).apply input) (CubeSub.close false)).trans
    ((congrArg (endpoint after.total true).apply first).trans
      ((comparison.values.value.natural (before.filler input) (CubeSub.close true)).trans
        (congrArg comparison.values.value.apply
          (before.kan.cchmFilling.upper (before.box input) (Extent.empty_allowed d)))))

theorem jComparison_chosen : ((jComparison comparison).atEnd true).value =
    base.basedMap.thenMap after.eliminateMap := by
  apply Map.equal_of_apply_eq
  intro d input
  have target := congrArg (fun m => m.apply input) (square_end_chosen comparison)
  exact ((endpoint after.total true).natural ((square comparison).apply input) (CubeSub.close true)).trans
    ((congrArg (endpoint after.total true).apply target).trans
      (after.kan.cchmFilling.upper (after.box (base.basedMap.apply input)) (Extent.empty_allowed d)))

section Moving

variable {A : Presheaf.{u}} (input : Map A source.based)

private abbrev previous : Map A D :=
  input.thenMap ⟨fun p => change.apply p.parameter, fun p sub => change.natural p.parameter sub⟩

/-- The prescribed comparison of the actual arguments fixes the
    target lexical parameter while allowing the proof to move. -/
abbrev ArgumentPath := RelativeMapHomotopy (previous (change := change) input)
  (⟨fun p => p.parameter, fun _ _ => rfl⟩ : Map target.based D)

variable (arguments : ArgumentPath (change := change) (target := target) input)
  (aligned : (arguments.atEnd false).value = input.thenMap base.basedMap)

private def movingBase : Map A (paths (paths target.based)) :=
  (pathMap _ arguments).thenMap (applyPaths ⟨target.contraction, target.contraction_natural⟩)

private def movingFill (side : Bool) : Map A (paths after.total) :=
  if side then (arguments.atEnd true).value.thenMap ⟨after.filler, after.filler_natural⟩
  else input.thenMap (firstFill comparison)

private theorem moving_cap (side : Bool) {d : Nat} (point : A.At d) :
    (endpoint after.total false).apply ((movingFill comparison input arguments side).apply point) =
      (comparison.method.atEnd side).value.apply (input.apply point).parameter := by
  cases side with
  | false => exact endpoint_cap comparison false (input.apply point)
  | true =>
    let selected := (arguments.atEnd true).value.apply point
    exact (after.kan.cchmFilling.lower (after.box selected) (Extent.empty_allowed d)).trans
      ((congrArg after.method.apply ((arguments.atEnd true).over point)).trans
        (congrArg (fun m => m.apply (input.apply point).parameter) comparison.chosen).symm)

include aligned in
private theorem moving_base (side : Bool) {d : Nat} (point : A.At d) :
    after.over.apply ((movingFill comparison input arguments side).apply point) =
      (paths target.based).restrict ((movingBase input arguments).apply point) (CubeSub.close side) := by
  have face := target.contraction_natural (arguments.line point) (CubeSub.close side)
  cases side with
  | false =>
    have read : (arguments.atEnd false).value.apply point = base.basedMap.apply (input.apply point) :=
      congrArg (fun (m : Map A target.based) => m.apply point) aligned
    exact (endpoint_base comparison false (input.apply point)).trans
      ((congrArg target.contraction read.symm).trans face.symm)
  | true => exact (after.filler_at ((arguments.atEnd true).value.apply point)).trans face.symm

private def movingRequestLine {d : Nat} (point : A.At d) : (Request (after := after)).At (d+1) :=
  ⟨(comparison.method.line (input.apply point).parameter, (movingBase input arguments).apply point),
    (target.contraction_lower (arguments.line point)).trans
      ((congrArg target.reflValue (arguments.lineAt point)).trans
        ((target.reflexivity.natural ((previous (change := change) input).apply point) CubeSub.weaken).symm.trans
          (comparison.method.lineAt (input.apply point).parameter).symm))⟩

private theorem movingRequestLine_natural {d e : Nat} (point : A.At d) (sub : CubeSub d e) :
    (Request (after := after)).restrict (movingRequestLine comparison input arguments point) sub.lift =
      movingRequestLine comparison input arguments (A.restrict point sub) :=
  Subtype.ext (Prod.ext ((comparison.method.natural (input.apply point).parameter sub).trans
    (congrArg comparison.method.line (congrArg PointedFamily.Based.parameter (input.natural point sub))))
      ((movingBase input arguments).natural point sub))

private def movingRequest : Map A (relativeEnds (requestMap (after := after))) where
  apply point :=
    ⟨movingRequestLine comparison input arguments point, fun side => (movingFill comparison input arguments side).apply point,
      fun side => Subtype.ext (Prod.ext (moving_cap comparison input arguments side point)
        (moving_base comparison input arguments aligned side point))⟩
  natural point sub := RelativeEnds.ext _ (movingRequestLine_natural comparison input arguments point sub)
    (funext fun side => (movingFill comparison input arguments side).natural point sub)

/-- Both chosen whole fillers lift the request whose actual cap is
    the method comparison and whose contraction follows the entire
    prescribed moving target proof. -/
def movingSquare : Map A (paths (paths after.total)) :=
  (movingRequest comparison input arguments aligned).thenMap (allowed (after := after)).contractedFibres.centre

theorem movingSquare_exact :
    (movingSquare comparison input arguments aligned).thenMap (relativeEndsMap (requestMap (after := after))) =
      movingRequest comparison input arguments aligned :=
  Map.equal_of_apply_eq fun point =>
    (allowed (after := after)).contractedFibres.sectionAt ((movingRequest comparison input arguments aligned).apply point)

theorem movingSquare_end (side : Bool) :
    (movingSquare comparison input arguments aligned).thenMap (endpoint (paths after.total) side) =
      movingFill comparison input arguments side :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun req => req.point side) (congrArg (fun m => m.apply point) (movingSquare_exact comparison input arguments aligned))

theorem movingSquare_cap :
    (movingSquare comparison input arguments aligned).thenMap (applyPaths (endpoint after.total false)) =
      ⟨fun point => comparison.method.line (input.apply point).parameter, fun p sub =>
        (comparison.method.natural (input.apply p).parameter sub).trans
          (congrArg comparison.method.line (congrArg PointedFamily.Based.parameter (input.natural p sub)))⟩ :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun req => req.named.val.1) (congrArg (fun m => m.apply point) (movingSquare_exact comparison input arguments aligned))

/-- Upper evaluation yields a path of J results over the prescribed
    whole argument path, without assuming the argument is stationary. -/
def movingJ : Map A (paths after.total) :=
  (movingSquare comparison input arguments aligned).thenMap (applyPaths (endpoint after.total true))

theorem movingJ_projects :
    (movingJ comparison input arguments aligned).thenMap (applyPaths after.over) = pathMap _ arguments := by
  apply Map.equal_of_apply_eq
  intro d point
  let filled := (movingSquare comparison input arguments aligned).apply point
  have tracks : after.over.apply filled = target.contraction (arguments.line point) :=
    congrArg (fun q => q.named.val.2) (congrArg (fun m => m.apply point) (movingSquare_exact comparison input arguments aligned))
  exact (after.over.natural filled (CubeSub.close true)).symm.trans
    ((congrArg (fun q => target.based.restrict q (CubeSub.close true)) tracks).trans
      (target.contraction_upper (arguments.line point)))

theorem movingJ_end (side : Bool) :
    (movingJ comparison input arguments aligned).thenMap (endpoint after.total side) =
      if side then (arguments.atEnd true).value.thenMap after.eliminateMap
      else input.thenMap (before.eliminateMap.thenMap comparison.values.value) := by
  apply Map.equal_of_apply_eq
  intro d point
  have read := congrArg (fun m => m.apply point) (movingSquare_end comparison input arguments aligned side)
  refine ((endpoint after.total true).natural ((movingSquare comparison input arguments aligned).apply point)
    (CubeSub.close side)).trans ((congrArg (endpoint after.total true).apply read).trans ?_)
  cases side with
  | false =>
    exact (comparison.values.value.natural (before.filler (input.apply point)) (CubeSub.close true)).trans
      (congrArg comparison.values.value.apply
        (before.kan.cchmFilling.upper (before.box (input.apply point)) (Extent.empty_allowed d)))
  | true => exact after.kan.cchmFilling.upper (after.box ((arguments.atEnd true).value.apply point)) (Extent.empty_allowed d)

end Moving

end
end NatCubical.Glue.Sections.SignatureNativeBasedJMethodPathTransport
