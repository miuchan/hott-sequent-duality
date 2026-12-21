import CubicalBasedPathInduction
import CubicalSignatureBrownMappingPaths

namespace NatCubical.Glue.Sections.BasedIdentity.UnderlyingMotiveMap

open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths relativeLower relativeLowerUniform constant)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {C D : Presheaf.{u}} {source : PointedFamily.{u,u} C} {target : PointedFamily.{u,u} D}
  {change : Map C D} {base : PointedMap source target change}
  {before : Motive.{u,u,u} source} {after : Motive.{u,u,u} target}

/-- A map preserves the based input geometry and the reflexivity method,
    with no requirement on the chosen Kan operations. -/
structure Comparison (base : PointedMap source target change) (before : Motive.{u,u,u} source)
    (after : Motive.{u,u,u} target) where
  values : FamilyMap before.over after.over base.basedMap
  method : ∀ {d} (point : C.At d),
    values.value.apply (before.method.apply point) = after.method.apply (change.apply point)

variable (comparison : Comparison base before after)

private def fillerMap (M : Motive.{u,u,u} target) : Map target.based (paths M.total) :=
  ⟨M.filler, M.filler_natural⟩

/-- Read the whole image of the source fill on its actual based arguments. -/
def transportedFill : Map source.based (paths after.total) where
  apply input := comparison.values.value.apply (before.filler input)
  natural input sub := (comparison.values.value.natural (before.filler input) sub.lift).trans
    (congrArg comparison.values.value.apply (before.filler_natural input sub))

theorem transportedFill_cap {d : Nat} (input : source.Based d) :
    (endpoint after.total false).apply ((transportedFill comparison).apply input) =
      after.method.apply (change.apply input.parameter) :=
  (comparison.values.value.natural (before.filler input) (CubeSub.close false)).trans
    ((congrArg comparison.values.value.apply (before.kan.cchmFilling.lower (before.box input) (Extent.empty_allowed d))).trans
      (comparison.method input.parameter))

theorem transportedFill_base {d : Nat} (input : source.Based d) :
    after.over.apply ((transportedFill comparison).apply input) =
      target.contraction (base.basedMap.apply input) :=
  (comparison.values.over (before.filler input)).trans
    ((congrArg base.basedMap.apply (before.filler_at input)).trans (base.contraction input))

abbrev request := (transportedFill comparison).thenMap (relativeLower after.over)

private def selectedRequest {d : Nat} (input : source.Based d) :
    ((endpoint target.based false).pullback after.over).At d :=
  let box := after.box (base.basedMap.apply input)
  ⟨(box.cap, box.parameter), box.capAt.symm⟩

private theorem request_exact {d : Nat} (input : source.Based d) :
    (request comparison).apply input = selectedRequest (base := base) (after := after) input :=
  Subtype.ext (Prod.ext (transportedFill_cap comparison input) (transportedFill_base comparison input))

private abbrev contract := (relativeLowerUniform after.over after.kan).contractedFibres

private theorem centre_exact {d : Nat} (input : source.Based d) :
    (contract (after := after)).centre.apply ((request comparison).apply input) =
      after.filler (base.basedMap.apply input) := by
  rw [request_exact comparison input]
  unfold Motive.filler
  refine after.kan.cchmFilling.fill_equal ?_ (Extent.empty_allowed d) (Extent.empty_allowed d)
  apply Box.ext_components
  · rfl
  · rfl
  · rfl
  · intro e sub _ seen
    exact (Extent.empty_elim seen).elim

/-- The inner axis is the original contraction, and the outer axis
    compares the two complete lifts of its very same lower request. -/
def square : Map source.based (paths (paths after.total)) where
  apply input := (contract (after := after)).line ((transportedFill comparison).apply input)
  natural input sub := ((contract (after := after)).natural ((transportedFill comparison).apply input) sub).trans
    (congrArg (fun member => (contract (after := after)).line member) ((transportedFill comparison).natural input sub))

theorem square_false :
    (square comparison).thenMap (endpoint (paths after.total) false) = base.basedMap.thenMap (fillerMap after) :=
  Map.equal_of_apply_eq fun input =>
    ((contract (after := after)).lower ((transportedFill comparison).apply input)).trans (centre_exact comparison input)

theorem square_true :
    (square comparison).thenMap (endpoint (paths after.total) true) = transportedFill comparison :=
  Map.equal_of_apply_eq fun input => (contract (after := after)).upper ((transportedFill comparison).apply input)

/-- Exact equality of the entire relative request, including its lower
    method and its base line to the target's checked argument. -/
theorem square_request :
    (square comparison).thenMap (applyPaths (relativeLower after.over)) =
      (request comparison).thenMap (constant ((endpoint target.based false).pullback after.over)) :=
  Map.equal_of_apply_eq fun input => (contract (after := after)).overLine ((transportedFill comparison).apply input)

theorem square_cap {d : Nat} (input : source.Based d) :
    (endpoint after.total false).apply ((square comparison).apply input) =
      after.total.restrict (after.method.apply (change.apply input.parameter)) CubeSub.weaken :=
  (congrArg (fun item : ((endpoint target.based false).pullback after.over).At (d+1) => item.val.1)
    ((contract (after := after)).overLine ((transportedFill comparison).apply input))).trans
      (congrArg (fun point => after.total.restrict point CubeSub.weaken) (transportedFill_cap comparison input))

theorem square_base {d : Nat} (input : source.Based d) :
    after.over.apply ((square comparison).apply input) =
      target.based.restrict (target.contraction (base.basedMap.apply input)) CubeSub.weaken.lift :=
  (congrArg (fun item : ((endpoint target.based false).pullback after.over).At (d+1) => item.val.2)
    ((contract (after := after)).overLine ((transportedFill comparison).apply input))).trans
      (congrArg (fun line => target.based.restrict line CubeSub.weaken.lift) (transportedFill_base comparison input))

/-- Evaluation at the upper end of the contraction compares the two
    actual J values in the same target output fibre. -/
def jLine : Map source.based (paths after.total) :=
  (square comparison).thenMap (applyPaths (endpoint after.total true))

theorem jLine_false :
    (jLine comparison).thenMap (endpoint after.total false) = base.basedMap.thenMap after.eliminateMap := by
  apply Map.equal_of_apply_eq
  intro d input
  have lower := congrArg (fun (move : Map source.based (paths after.total)) => move.apply input) (square_false comparison)
  exact ((endpoint after.total true).natural ((square comparison).apply input) (CubeSub.close false)).trans
    ((congrArg (endpoint after.total true).apply lower).trans
      (after.kan.cchmFilling.upper (after.box (base.basedMap.apply input)) (Extent.empty_allowed d)))

theorem jLine_true :
    (jLine comparison).thenMap (endpoint after.total true) = before.eliminateMap.thenMap comparison.values.value := by
  apply Map.equal_of_apply_eq
  intro d input
  have upper := congrArg (fun (move : Map source.based (paths after.total)) => move.apply input) (square_true comparison)
  exact ((endpoint after.total true).natural ((square comparison).apply input) (CubeSub.close true)).trans
    ((congrArg (endpoint after.total true).apply upper).trans
      ((comparison.values.value.natural (before.filler input) (CubeSub.close true)).trans
        (congrArg comparison.values.value.apply (before.kan.cchmFilling.upper (before.box input) (Extent.empty_allowed d)))))

theorem jLine_over :
    (jLine comparison).thenMap (applyPaths after.over) = base.basedMap.thenMap (constant target.based) := by
  apply Map.equal_of_apply_eq
  intro d input
  change after.over.apply (after.total.restrict ((square comparison).apply input) (CubeSub.close true)) =
    target.based.restrict (base.basedMap.apply input) CubeSub.weaken
  exact (after.over.natural ((square comparison).apply input) (CubeSub.close true)).symm.trans
    ((congrArg (fun value => target.based.restrict value (CubeSub.close true)) (square_base comparison input)).trans
      ((Box.end_restrict (target.contraction (base.basedMap.apply input)) CubeSub.weaken true).symm.trans
        (congrArg (fun value => target.based.restrict value CubeSub.weaken) (target.contraction_upper (base.basedMap.apply input)))))

private def reverse (A : Presheaf.{u}) : Map (paths A) (paths A) where
  apply {d} line := A.restrict line (reverseLineSub d)
  natural line sub := restrict_reverseLine_lift A line sub

private def betaMap {Q : Presheaf.{u}} {S : PointedFamily.{u,u} Q} (M : Motive.{u,u,u} S) :
    Map Q (paths M.total) :=
  ⟨M.beta, M.beta_natural⟩

/-- At reflexivity reverse the original fill axis to compare the two
    complete specified propositional computation lines. -/
def betaSquare : Map C (paths (paths after.total)) :=
  (source.reflexivity.thenMap (square comparison)).thenMap (applyPaths (reverse after.total))

theorem betaSquare_false :
    (betaSquare comparison).thenMap (endpoint (paths after.total) false) = change.thenMap (betaMap after) := by
  apply Map.equal_of_apply_eq
  intro d point
  let item := (square comparison).apply (source.reflValue point)
  change (endpoint (paths after.total) false).apply ((reverse after.total).apply item) =
    after.beta (change.apply point)
  have read := congrArg (fun (map : Map source.based (paths after.total)) => map.apply (source.reflValue point))
    (square_false comparison)
  exact ((reverse after.total).natural item (CubeSub.close false)).trans
    ((congrArg (reverse after.total).apply read).trans
      (congrArg (fun input => (reverse after.total).apply (after.filler input)) (base.refl point)))

theorem betaSquare_true :
    (betaSquare comparison).thenMap (endpoint (paths after.total) true) =
      (betaMap before).thenMap (applyPaths comparison.values.value) := by
  apply Map.equal_of_apply_eq
  intro d point
  let item := (square comparison).apply (source.reflValue point)
  change (endpoint (paths after.total) true).apply ((reverse after.total).apply item) =
    comparison.values.value.apply (before.beta point)
  have read := congrArg (fun (map : Map source.based (paths after.total)) => map.apply (source.reflValue point))
    (square_true comparison)
  exact ((reverse after.total).natural item (CubeSub.close true)).trans
    ((congrArg (reverse after.total).apply read).trans
      (comparison.values.value.natural (before.filler (source.reflValue point)) (reverseLineSub d)))

/-- The method face of the comparison is constant in the new axis. -/
theorem betaSquare_method :
    (betaSquare comparison).thenMap (applyPaths (endpoint after.total true)) =
      (change.thenMap after.method).thenMap (constant after.total) :=
  Map.equal_of_apply_eq fun point =>
    (restrict_reverseLine_close after.total ((square comparison).apply (source.reflValue point)) true).trans
      (square_cap comparison (source.reflValue point))

/-- The lower face is exactly the natural comparison of the two computed J values. -/
theorem betaSquare_lower :
    (betaSquare comparison).thenMap (applyPaths (endpoint after.total false)) =
      source.reflexivity.thenMap (jLine comparison) :=
  Map.equal_of_apply_eq fun point =>
    restrict_reverseLine_close after.total ((square comparison).apply (source.reflValue point)) false

theorem betaSquare_over :
    (betaSquare comparison).thenMap (applyPaths (applyPaths after.over)) =
      ((change.thenMap target.reflexivity).thenMap (constant target.based)).thenMap (constant (paths target.based)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let original := (square comparison).apply (source.reflValue point)
  let input := target.reflValue (change.apply point)
  change after.over.apply (after.total.restrict original (reverseLineSub (d+1))) =
    target.based.restrict (target.based.restrict input CubeSub.weaken) CubeSub.weaken.lift
  have same : after.over.apply original =
      target.based.restrict (target.based.restrict input CubeSub.weaken) CubeSub.weaken.lift :=
    (square_base comparison (source.reflValue point)).trans
      (congrArg (fun line => target.based.restrict line CubeSub.weaken.lift)
        ((congrArg target.contraction (base.refl point)).trans (target.contraction_refl (change.apply point))))
  have degenerate : after.over.apply original =
      target.based.restrict (target.based.restrict input CubeSub.weaken) CubeSub.weaken :=
    same.trans (restrict_weaken_lift target.based input CubeSub.weaken)
  exact (after.over.natural original (reverseLineSub (d+1))).symm.trans
    ((congrArg (fun line => target.based.restrict line (reverseLineSub (d+1))) degenerate).trans
      ((target.based.compose (target.based.restrict input CubeSub.weaken) CubeSub.weaken (reverseLineSub (d+1))).trans
        ((congrArg (target.based.restrict (target.based.restrict input CubeSub.weaken)) (reverseLine_weaken (d+1))).trans
          (restrict_weaken_lift target.based input CubeSub.weaken).symm)))

end
end NatCubical.Glue.Sections.BasedIdentity.UnderlyingMotiveMap
