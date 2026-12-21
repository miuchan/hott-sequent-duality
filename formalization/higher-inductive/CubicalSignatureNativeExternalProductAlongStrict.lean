import CubicalSignatureNativeExternalProductAlong

namespace NatCubical.Glue.Sections.SignatureNativeExternalProductAlong

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixExternalBindings (atModel)
open SignatureNativePrefixEndpointTotals (total projection)
open SignatureNativePrefixExternalEndpointArguments.Native (lower upper cartesian readOpened readOpened_natural upper_reads)
open SignatureNativePrefixExternalEndpointArguments.Native
  (lowerMotions lowerMotions_external readOpenedMorphism bodyMotions exterior timeAt probeArgument
    probeArgument_base probeArgument_slot moveProbe)
open SignatureNativePrefixExternalEndpointArguments (probe_decompose)
open SignatureNativePrefixExternalPiMotions.Native (piMotions_reads rawMotion moveSection)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions_reads)
open SignatureNativePrefixPiEndpoints (compact_reads)
open SignatureNativeSupportedBasedCodeMotive (Site)
open SignatureNativeSupportedCodeJResolution (Body)
open SignatureNativeSupportedExternalMotive (opened prior frame)
open SignatureNativeCommonArgumentSpine (checkMorphism)
open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
    {A : Shape P.paths} {domain : Fibrant.{u+1,u} scope.base} {source : RawTerm}
    (site : Site P scope) (body : Body host (opened site domain) source)
    (function : Morphism A (total (product site body) (motion site body)))
    (argument : Morphism A (opened site domain).input)
    (over : argument.thenMap (prior site domain) = function.thenMap (projection (product site body) (motion site body)))

private abbrev lowerDisplay (X : P.models.Obj) := (lower (frame site) domain).family X
private abbrev upperDisplay (X : P.models.Obj) := (upper (frame site) domain body.endpoint).family X
private abbrev encodeAt (X : P.models.Obj) := SmallDisplayedProducts.encodeMap
  (lowerDisplay (domain := domain) site X).family (upperDisplay site body X).family
private abbrev loweredAt (X : P.models.Obj) := (argument.map X).thenMap (atModel site.parameter domain X).forward
private abbrev keptValue (X : P.models.Obj) := ((body.endpoint.family X).family.reindexFamilyMap
  (readOpened (frame site) domain X)).value

include over in
private theorem compatibleAt (X : P.models.Obj) {d : Nat} (point : (A.space X).At d) :
    ((loweredAt site argument X).apply point).1 = ((encodeAt site body X).apply ((function.map X).apply point)).1 :=
  congrArg (fun (map : Morphism A site.input) => (map.map X).apply point) over

private theorem lowered_natural {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (loweredAt site argument X).thenMap (((lower (frame site) domain).change f).value) =
      (A.change f).thenMap (loweredAt site argument Y) := by
  apply Map.equal_of_apply_eq
  intro d point
  let first := atModel site.parameter domain X
  let next := atModel site.parameter domain Y
  let supplied := (argument.map X).apply point
  let lowered := first.forward.apply supplied
  let image := (((lower (frame site) domain).change f).value).apply lowered
  have back : next.backward.apply image = (argument.map Y).apply ((A.change f).apply point) :=
    (congrArg (fun map => map.apply lowered) (readOpened_natural (frame site) domain f).symm).trans
    ((congrArg (((opened site domain).input.change f).apply) (first.backward_forward supplied)).trans
      (congrArg (fun map => map.apply point) (argument.natural f)))
  exact (next.forward_backward image).symm.trans (congrArg next.forward.apply back)

/-- Evaluating at the transported argument commutes with actual model
    changes, by Cartesian uniqueness of the argument in the Π arrow. -/
theorem evaluateAt_natural {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (evaluateAt site body function argument over X).thenMap ((total body.endpoint body.motion).change f) =
      (A.change f).thenMap (evaluateAt site body function argument over Y) := by
  apply Map.equal_of_apply_eq
  intro d point
  let next := (A.change f).apply point
  let input := (loweredAt site argument X).apply point
  let native := (function.map X).apply point
  let table := (encodeAt site body X).apply native
  let domainMap := (lower (frame site) domain).change f
  let bodyMap := (upper (frame site) domain body.endpoint).change f
  let pull := cartesian (frame site) domain f
  let moved := (DependentProduct.productMap domainMap bodyMap pull).value.apply table
  let named := compatibleAt site body function argument over X point
  have targetAt : (lowerDisplay (domain := domain) site Y).family.projection.apply (domainMap.value.apply input) = moved.1 :=
    (domainMap.over input).trans (congrArg (site.input.change f).apply named)
  let original := DependentProduct.evaluate table input named
  let newTable := (encodeAt site body Y).apply ((function.map Y).apply next)
  have newTables : moved = newTable :=
    (congrArg (fun map => map.apply native) (compact_reads domainMap bodyMap pull).symm).trans
      (congrArg (encodeAt site body Y).apply (congrArg (fun map => map.apply point) (function.natural f)))
  have newArguments : domainMap.value.apply input = (loweredAt site argument Y).apply next :=
    congrArg (fun map => map.apply point) (lowered_natural site argument f)
  have reads : DependentProduct.evaluate moved (domainMap.value.apply input) targetAt = bodyMap.value.apply original :=
    DependentProduct.mappedSection_apply domainMap bodyMap pull table.2 CubeSub.identity input
      (named.trans ((site.input.space X).identity table.1).symm)
      (targetAt.trans ((site.input.space Y).identity moved.1).symm)
  exact (congrArg (fun map => map.apply original) (upper_reads (frame site) domain body.endpoint f).symm).trans
    (congrArg (keptValue site body Y).apply
      (reads.symm.trans (DependentProduct.evaluate_eq newTables newArguments targetAt
        (compatibleAt site body function argument over Y next))))

private theorem lowered_preserves {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (loweredAt site argument (P.paths f).apex).thenMap ((lowerMotions (frame site) domain).value f) =
      (A.motion f).thenMap (applyPaths (loweredAt site argument Y)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let first := atModel site.parameter domain (P.paths f).apex
  let next := atModel site.parameter domain Y
  let supplied := (argument.map (P.paths f).apex).apply point
  let lowered := first.forward.apply supplied
  let moving := ((lowerMotions (frame site) domain).value f).apply lowered
  have back : next.backward.apply moving = (argument.map Y).apply ((A.motion f).apply point) :=
    (congrArg (fun map => map.apply lowered) ((readOpenedMorphism (frame site) domain).preserves f).symm).trans
      ((congrArg (((opened site domain).input.motion f).apply) (first.backward_forward supplied)).trans
        (congrArg (fun map => map.apply point) (argument.preserves f)))
  exact (next.forward_backward moving).symm.trans (congrArg next.forward.apply back)

private theorem keptValue_preserves {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    ((bodyMotions (frame site) domain body.endpoint body.motion).value f).thenMap (applyPaths (keptValue site body Y)) =
      (keptValue site body (P.paths f).apex).thenMap (body.motion.value f) :=
  reindexMotions_reads body.endpoint (readOpenedMorphism (frame site) domain) body.motion f

private abbrev follows {X Y : P.models.Obj} (f : P.models.Hom X Y) := ((lowerMotions (frame site) domain).value f)

private theorem running_named {X Y : P.models.Obj} (f : P.models.Hom X Y) {d : Nat}
    {index : (site.input.space (P.paths f).apex).At d}
    (input : (lowerDisplay (domain := domain) site (P.paths f).apex).family.total.At d)
    (named : input.1 = index) :
    ((follows site (domain := domain) f).apply input).1 = (site.input.motion f).apply index :=
  (congrArg (fun map => map.apply input) ((lowerMotions (frame site) domain).projects f)).trans
    (congrArg (site.input.motion f).apply named)

private theorem running_probe {X Y : P.models.Obj} (f : P.models.Hom X Y) {d : Nat}
    (table : (DependentProduct.displayed (lowerDisplay (domain := domain) site (P.paths f).apex).family.projection
      (upperDisplay site body (P.paths f).apex).family.projection).total.At d)
    (input : (lowerDisplay (domain := domain) site (P.paths f).apex).family.total.At d) (named : input.1 = table.1) :
    DependentProduct.evaluate ((rawMotion (frame site) domain body.endpoint body.motion f).apply table)
      ((follows site (domain := domain) f).apply input) (running_named site f input named) =
    ((bodyMotions (frame site) domain body.endpoint body.motion).value f).apply
      (DependentProduct.evaluate table input named) := by
  let lo := (lowerDisplay (domain := domain) site (P.paths f).apex).family
  let up := (upperDisplay site body Y).family.total
  let before := site.input.space (P.paths f).apex
  let after := site.input.space Y
  let probe : CubeSub (d+1) (d+1) := CubeSub.identity
  let running := (follows site (domain := domain) f).apply input
  let exteriorAt : running.1 = after.restrict ((site.input.motion f).apply table.1) probe :=
    (running_named site f input named).trans (after.identity _).symm
  let sourceArgument := probeArgument (frame site) domain f table.1 probe running exteriorAt
  have exterior_eq : exterior probe = CubeSub.weaken := cube_right_identity _
  have lifted : sourceArgument = lo.total.restrict input CubeSub.weaken := by
    let slot := (domain.family.reindexFamilyMap (site.parameter.map (P.paths f).apex)).value
    apply (domain.family.reindexLift (site.parameter.map (P.paths f).apex)).ext
    · exact (probeArgument_base (frame site) domain f table.1 probe running exteriorAt).trans
        ((congrArg (before.restrict table.1) exterior_eq).trans
          ((congrArg (fun value => before.restrict value CubeSub.weaken) named.symm).trans
            (lo.projection.natural input CubeSub.weaken).symm))
    · exact (probeArgument_slot (frame site) domain f table.1 probe running exteriorAt).trans
        ((congrArg (fun map => map.apply input) (lowerMotions_external (frame site) domain f)).trans
          (slot.natural input CubeSub.weaken))
  let original := DependentProduct.evaluate table input named
  let trajectory := (bodyMotions (frame site) domain body.endpoint body.motion).value f
  have sameSub : exterior probe = CubeSub.identity.thenDo CubeSub.weaken := exterior_eq.trans (cube_left_identity _).symm
  have equivalent : CubeEquivalent (exterior probe) (CubeSub.identity.thenDo CubeSub.weaken) := by
    rw [sameSub]
    exact fun _ _ => rfl
  have atRestriction : (lo.total.restrict input CubeSub.weaken).1 = before.restrict table.1 (CubeSub.identity.thenDo CubeSub.weaken) :=
    (lo.projection.natural input CubeSub.weaken).symm.trans
      ((congrArg (fun value => before.restrict value CubeSub.weaken) named).trans
        (congrArg (before.restrict table.1) (cube_left_identity _).symm))
  have atProbe : (lo.total.restrict input CubeSub.weaken).1 = before.restrict table.1 (exterior probe) :=
    atRestriction.trans (congrArg (before.restrict table.1) sameSub.symm)
  have reads : table.2.apply (exterior probe) sourceArgument (probeArgument_base (frame site) domain f table.1 probe running exteriorAt) =
      (upperDisplay site body (P.paths f).apex).family.total.restrict original CubeSub.weaken :=
    (table.2.apply_arg_eq _ lifted _ atProbe).trans
      ((table.2.congruent equivalent (lo.total.restrict input CubeSub.weaken) atProbe atRestriction).trans
        (table.2.natural CubeSub.identity input (named.trans (before.identity _).symm) CubeSub.weaken atRestriction).symm)
  have time : (CubeSub.weaken : CubeSub d (d+1)).lift.thenDo (timeAt probe) = CubeSub.identity := by
    exact (congrArg (fun sub => sub.lift.thenDo (timeAt probe)) exterior_eq.symm).trans (probe_decompose probe)
  change up.restrict (trajectory.apply (table.2.apply (exterior probe) sourceArgument _)) (timeAt probe) = trajectory.apply original
  exact (congrArg (fun v => up.restrict (trajectory.apply v) (timeAt probe)) reads).trans
    ((congrArg (fun v => up.restrict v (timeAt probe)) (trajectory.natural original CubeSub.weaken).symm).trans
      ((up.compose _ _ _).trans ((congrArg (up.restrict (trajectory.apply original)) time).trans (up.identity _))))

/-- Compact evaluation preserves the full path at a moving argument.
    The running probe picks the exact earlier section value at the same
    external slot, then evaluates the original body's whole motion. -/
theorem evaluateAt_preserves {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (evaluateAt site body function argument over (P.paths f).apex).thenMap ((total body.endpoint body.motion).motion f) =
      (A.motion f).thenMap (applyPaths (evaluateAt site body function argument over Y)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let next := (A.motion f).apply point
  let input := (loweredAt site argument (P.paths f).apex).apply point
  let native := (function.map (P.paths f).apex).apply point
  let table := (encodeAt site body (P.paths f).apex).apply native
  let moved := (rawMotion (frame site) domain body.endpoint body.motion f).apply table
  let running := (follows site (domain := domain) f).apply input
  let named := compatibleAt site body function argument over (P.paths f).apex point
  let original := DependentProduct.evaluate table input named
  let newTable := (encodeAt site body Y).apply ((function.map Y).apply next)
  have newTables : moved = newTable :=
    (congrArg (fun map => map.apply native) (piMotions_reads (frame site) domain body.endpoint body.motion f).symm).trans
      (congrArg (encodeAt site body Y).apply (congrArg (fun map => map.apply point) (function.preserves f)))
  have newArguments : running = (loweredAt site argument Y).apply next :=
    congrArg (fun map => map.apply point) (lowered_preserves site argument f)
  exact (congrArg (fun map => map.apply original) (keptValue_preserves site body f).symm).trans
    (congrArg (keptValue site body Y).apply
      ((running_probe site body f table input named).symm.trans
        (DependentProduct.evaluate_eq newTables newArguments (running_named site f input named)
          (compatibleAt site body function argument over Y next))))

/-- Compact evaluation gives a strict native graph over the supplied
    argument on the whole common arity. -/
def strictGraph : Graph site body argument :=
  ⟨⟨evaluateAt site body function argument over, evaluateAt_natural site body function argument over,
    evaluateAt_preserves site body function argument over⟩,
    Morphism.ext (funext (evaluateAt_over site body function argument over))⟩

theorem readGraph_success :
    readGraph site body function argument over = some (strictGraph site body function argument over) := by
  have checked : checkMorphism (evaluateAt site body function argument over) =
      some (strictGraph site body function argument over).val := by
    unfold checkMorphism
    exact dite_eq_left ⟨evaluateAt_natural site body function argument over, evaluateAt_preserves site body function argument over⟩
  rw [readGraph, Option.attach_eq_some _ ⟨_, checked⟩, Option.map_some]

end
end NatCubical.Glue.Sections.SignatureNativeExternalProductAlong
