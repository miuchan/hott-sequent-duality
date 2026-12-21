import CubicalSignatureNativeSupportedInfinitaryMember

namespace NatCubical.Glue.Sections.SignatureNativeExternalProductAlong

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixExternalBindings (atModel)
open SignatureNativePrefixEndpointTotals (total projection)
open SignatureNativePrefixExternalEndpointArguments.Native (lower readOpened)
open SignatureNativePrefixExternalPiMotions.Native (Compact piMotions)
open SignatureNativeSupportedBasedCodeMotive (Site)
open SignatureNativeSupportedCodeJResolution (Body)
open SignatureNativeSupportedExternalMotive (opened prior frame)
open SignatureNativeCommonArgumentSpine (checkMorphism checkMorphism_map)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
    {A : Shape P.paths} {domain : Fibrant.{u+1,u} scope.base} {source : RawTerm}
    (site : Site P scope) (body : Body host (opened site domain) source)

abbrev product := Compact (frame site) domain body.endpoint
abbrev motion := piMotions (frame site) domain body.endpoint body.motion

variable (function : Morphism A (total (product site body) (motion site body)))
    (argument : Morphism A (opened site domain).input)
    (over : argument.thenMap (prior site domain) = function.thenMap (projection (product site body) (motion site body)))

private abbrev lowerFamily (X : P.models.Obj) := ((lower (frame site) domain).family X).family
private abbrev upperFamily (X : P.models.Obj) := (body.endpoint.family X).reindex (readOpened (frame site) domain X)
private abbrev lowered (X : P.models.Obj) := (argument.map X).thenMap (atModel site.parameter domain X).forward
private abbrev encoded (X : P.models.Obj) :=
  (function.map X).thenMap (SmallDisplayedProducts.encodeMap (lowerFamily site X) (upperFamily site body X).family)

include over in
private theorem name (X : P.models.Obj) {d : Nat} (point : (A.space X).At d) :
    ((lowered site argument X).apply point).1 = ((encoded site body function X).apply point).1 :=
  congrArg (fun (map : Morphism A site.input) => (map.map X).apply point) over

/-- Evaluate a transported compact function at the named argument on
    their actual common arity. Both may vary over an earlier resolution. -/
def evaluateAt (X : P.models.Obj) : Map (A.space X) ((total body.endpoint body.motion).space X) := by
  let f := encoded site body function X
  let a := lowered site argument X
  let compatible {d : Nat} (point : (A.space X).At d) := name site body function argument over X point
  let evaluated : Map (A.space X) (upperFamily site body X).family.total :=
    { apply point := DependentProduct.evaluate (f.apply point) (a.apply point) (compatible point)
      natural point sub := by
        let lower := lowerFamily (domain := domain) site X
        let base := lower.projection
        have restricted : base.apply (lower.total.restrict (a.apply point) sub) =
            (site.input.space X).restrict (f.apply point).1 sub :=
          (base.natural (a.apply point) sub).symm.trans
            (congrArg (fun index => (site.input.space X).restrict index sub) (compatible point))
        exact (DependentProduct.evaluate_natural (f.apply point) (a.apply point) (compatible point) sub restricted).trans
          (DependentProduct.evaluate_eq (f.natural point sub) (a.natural point sub) restricted _) }
  exact evaluated.thenMap ((body.endpoint.family X).family.reindexFamilyMap (readOpened (frame site) domain X)).value

theorem evaluateAt_over (X : P.models.Obj) :
    (evaluateAt site body function argument over X).thenMap ((projection body.endpoint body.motion).map X) =
      argument.map X := by
  apply Map.equal_of_apply_eq
  intro d point
  let a := lowered site argument X
  let f := encoded site body function X
  let display := atModel site.parameter domain X
  let selected := DependentProduct.evaluate (f.apply point) (a.apply point) (name site body function argument over X point)
  exact (((body.endpoint.family X).family.reindexFamilyMap (readOpened (frame site) domain X)).over selected).trans
    ((congrArg display.backward.apply (DependentProduct.evaluate_at (f.apply point) (a.apply point)
      (name site body function argument over X point))).trans (display.backward_forward ((argument.map X).apply point)))

abbrev Graph := {value : Morphism A (total body.endpoint body.motion) //
  value.thenMap (projection body.endpoint body.motion) = argument}

/-- The evaluated body is usable on the whole arity when the exact
    evaluation preserves the model arrows and their entire motions. -/
def readGraph : Option (Graph site body argument) :=
  (checkMorphism (evaluateAt site body function argument over)).attach.map fun evaluated =>
    ⟨evaluated.val, by
      apply Morphism.ext
      funext X
      exact (congrArg (fun (maps : ∀ X, Map (A.space X) ((total body.endpoint body.motion).space X)) =>
        (maps X).thenMap ((projection body.endpoint body.motion).map X)) (checkMorphism_map evaluated.property)).trans
        (evaluateAt_over site body function argument over X)⟩

theorem readGraph_maps {result : Graph site body argument}
    (found : readGraph site body function argument over = some result) :
    result.val.map = evaluateAt site body function argument over := by
  unfold readGraph at found
  obtain ⟨evaluated, _, accepted⟩ := Option.map_eq_some_iff.mp found
  cases accepted
  exact checkMorphism_map evaluated.property

end
end NatCubical.Glue.Sections.SignatureNativeExternalProductAlong
