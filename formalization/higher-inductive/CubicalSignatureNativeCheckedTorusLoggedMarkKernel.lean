import CubicalSignatureNativeCheckedTorusShapeKanBridge

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedMarkKernel

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixRelativeMapSpaces (snd)
open SignatureNativeCheckedTorusShapeKanBridge (nameArrow nameArrow_marked rawMatch)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  (target : Model (attachment arity cell))
  {Raw Old : Context.{u}} (p : Map Raw Old) (oldProj : Map Old (arity.space target.old))
  (chart : Iso Old target.total) (keep : chart.forward.thenMap target.project = oldProj)

abbrev projection := p.thenMap oldProj
private abbrev idChange := arity.change (P.models.id target.old)

/-- Read the original total projection in the target chart with its
    actual earlier identity arrow. -/
def covering : FamilyMap (projection arity cell target p oldProj) target.project (idChange arity cell target) where
  value := p.thenMap chart.forward
  over q := (congrArg (fun map => map.apply (p.apply q)) keep).trans
    (congrArg (fun map => map.apply (oldProj.apply (p.apply q))) (arity.change_id target.old)).symm

def projected : FamilyMap (projection arity cell target p oldProj) oldProj (Map.identityMap _) where
  value := p
  over _ := rfl

def decoded : FamilyMap oldProj target.project (Map.identityMap _) where
  value := chart.forward
  over point := congrArg (fun map => map.apply point) keep

/-- Conjugating a chosen-preserving projection to the target chart
    preserves its chosen operations over the actual prefix identity. -/
theorem covering_keeps
    (rawKan : Kan Cofibrations.original (projection arity cell target p oldProj))
    (oldKan : Kan Cofibrations.original oldProj)
    (keepsProjection : (projected arity cell target p oldProj).Preserves rawKan oldKan)
    (keepsChart : (decoded arity cell target oldProj chart keep).Preserves oldKan target.family.kan) :
    (covering arity cell target p oldProj chart keep).Preserves rawKan target.family.kan := by
  let composed := (projected arity cell target p oldProj).thenFamily (decoded arity cell target oldProj chart keep)
  intro d box allowed
  have reads : composed.mapBox box = (covering arity cell target p oldProj chart keep).mapBox box :=
    Box.ext_components (congrArg (fun map => map.apply box.parameter) (arity.change_id target.old)).symm
      rfl rfl (fun _ _ _ => rfl)
  exact (FamilyMap.Preserves.thenFamily keepsProjection keepsChart box allowed).trans
    (target.family.kan.compose_equal reads allowed allowed)

/-- The identity-base matching target is isomorphic to the original raw
    target, so a uniform original projection keeps its actual mark. -/
def matching (uniform : UniformFillers (over := p) Cofibrations.original) :
    UniformFillers (over := rawMatch arity cell target.old (projection arity cell target p oldProj) (target := target)
      (P.models.id target.old) (covering arity cell target p oldProj chart keep)) Cofibrations.original := by
  let change := idChange arity cell target
  let forget : Map (change.pullback target.project) Old :=
    (change.pullbackProjection target.project).thenMap chart.backward
  let attach : Map Old (change.pullback target.project) :=
    ⟨fun x => ⟨(chart.forward.apply x, oldProj.apply x),
        (congrArg (fun map => map.apply (oldProj.apply x)) (arity.change_id target.old)).trans
          (congrArg (fun map => map.apply x) keep).symm⟩,
      fun x sub => Subtype.ext (Prod.ext (chart.forward.natural x sub) (oldProj.natural x sub))⟩
  have inverseProject {d : Nat} (x : target.total.At d) : oldProj.apply (chart.backward.apply x) = target.project.apply x :=
    (congrArg (fun f => f.apply (chart.backward.apply x)) keep).symm.trans
      (congrArg target.project.apply (chart.forward_backward x))
  exact UniformFillers.retract (larger := p)
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := forget
      backBase := attach
      intoSquare x := (chart.backward_forward (p.apply x)).symm
      backSquare _ := rfl
      domainCancel _ := rfl
      baseCancel x := Subtype.ext (Prod.ext (chart.forward_backward x.val.1)
        ((inverseProject x.val.1).trans
          (x.property.symm.trans (congrArg (fun f => f.apply x.val.2) (arity.change_id target.old))))) }
    uniform

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedMarkKernel
