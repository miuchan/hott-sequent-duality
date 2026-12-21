import CubicalSignatureNativeUniverseCotensorSuccessor

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Marked)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeUniverseCotensors (cotensor constantFamily element element_congruent element_constant cotensor_value_ext)
open SignatureNativeUniverseCotensorSuccessor (closeUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

private theorem closed_eval (dim : Dimension 0) (valuation : CCHMGeometry.Literal → Bool) :
    dim.erase.eval valuation = dim.erase.eval (fun _ => false) := by
  induction dim with
  | bottom | top => rfl
  | literal axis sign => exact axis.elim0
  | meet left right first next => simp only [Dimension.erase, CCHMGeometry.Formula.eval, first, next]
  | join left right first next => simp only [Dimension.erase, CCHMGeometry.Formula.eval, first, next]

private abbrev sign {n : Nat} (vertex : CubeSub (n+1) 0) := (vertex 0).erase.eval (fun _ => false)
private abbrev rest {n : Nat} (vertex : CubeSub (n+1) 0) : CubeSub n 0 := fun axis => vertex axis.succ

private theorem vertex_split {n : Nat} (vertex : CubeSub (n+1) 0) :
    CubeEquivalent ((CubeSub.close (sign vertex)).thenDo (rest vertex)) vertex := by
  intro axis valuation
  refine Fin.cases ?_ (fun _ => rfl) axis
  have chosen (side : Bool) : (((CubeSub.close side).thenDo (rest vertex)) 0).erase.eval valuation = side := by
    cases side <;> rfl
  exact (chosen (sign vertex)).trans (closed_eval (vertex 0) valuation).symm

variable {B : Context.{u}} (family : Fibrant.{u+1,u} B)

theorem evaluateFamily_congruent {rank : Nat} {first next : CubeSub rank 0} (same : CubeEquivalent first next) :
    (evaluateFamily family first).value = (evaluateFamily family next).value :=
  Map.equal_of_apply_eq fun point => element_congruent family rank point (same.after Fin.elim0)

theorem evaluateFamily_after {rank degree : Nat} (sub : CubeSub rank degree) (vertex : CubeSub degree 0) :
    (restrictFamily family sub).value.thenMap (evaluateFamily family vertex).value =
      (evaluateFamily family (sub.thenDo vertex)).value := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (element_restrict family sub point (vertex.thenDo Fin.elim0)).trans
    (congrArg (element family rank point) (cube_compose sub vertex Fin.elim0).symm)

private theorem evaluate_zero_inverse (vertex : CubeSub 0 0) :
    (evaluateFamily family vertex).value.thenMap (constantFamily family 0).value = Map.identityMap _ := by
  apply cotensor_value_ext family 0
  intro d point ticks
  exact (element_constant family 0 ((evaluateFamily family vertex).value.apply point) ticks).trans
    (congrArg (element family 0 point) (funext fun empty => empty.elim0))

private def zeroUniform (vertex : CubeSub 0 0) :
    UniformFillers (over := (evaluateFamily family vertex).value) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap family.family.total)
    { intoDomain := (evaluateFamily family vertex).value
      backDomain := (constantFamily family 0).value
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point := congrArg (fun map => map.apply point) (evaluate_constant family vertex)
      domainCancel point := congrArg (fun map => map.apply point) (evaluate_zero_inverse family vertex)
      baseCancel _ := rfl }
    (UniformFillers.identity _ Cofibrations.original)

/-- Every actual vertex evaluation of the finite cotensor has uniform
    lifts against original faces. Repeatedly close one signed axis, leaving
    the other parameter coordinates free at that step. -/
def evaluateFamily_uniform : ∀ {rank : Nat} (vertex : CubeSub rank 0),
    UniformFillers (over := (evaluateFamily family vertex).value) Cofibrations.original
  | 0, vertex => zeroUniform family vertex
  | rank+1, vertex =>
    let first := closeUniform family rank (sign vertex)
    let next := evaluateFamily_uniform (rest vertex)
    let same := (evaluateFamily_after family (CubeSub.close (sign vertex)) (rest vertex)).trans
      (evaluateFamily_congruent family (vertex_split vertex))
    same ▸ first.compose next

section Attachment

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
  (attached : Attachment arity) (X : Model attached) {rank : Nat} (vertex : CubeSub rank 0)

private abbrev evaluated := (evaluate attached X vertex).display

private def targetName : Map X.total (matchingTarget (evaluated attached X vertex)) where
  apply point := ⟨(point, X.project.apply point),
    congrArg (fun map => map.apply (X.project.apply point)) (arity.change_id X.old)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (X.project.natural point sub))

private abbrev targetRead : Map (matchingTarget (evaluated attached X vertex)) X.total :=
  (arity.change (P.models.id X.old)).pullbackProjection X.project

/-- The matching object of the named evaluation remembers exactly the
    same target member and its arity, through the old identity arrow. -/
def evaluate_uniform :
    UniformFillers (over := matchingMap (evaluated attached X vertex)) Cofibrations.original :=
  UniformFillers.retract (larger := (evaluateFamily X.family vertex).value)
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := targetRead attached X vertex
      backBase := targetName attached X vertex
      intoSquare _ := rfl
      backSquare point := Subtype.ext (Prod.ext rfl ((evaluateFamily X.family vertex).over point).symm)
      domainCancel _ := rfl
      baseCancel point := Subtype.ext (Prod.ext rfl
        (point.property.symm.trans (congrArg (fun map => map.apply point.val.2) (arity.change_id X.old)))) }
    (evaluateFamily_uniform X.family vertex)

/-- Every vertex evaluation is marked by the actual inherited native
    matching lift. -/
theorem evaluate_marked :
    Marked attached (evaluate attached X vertex) :=
  ⟨P.identityMarked X.old, ⟨evaluate_uniform attached X vertex⟩⟩

end Attachment
end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor
