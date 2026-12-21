import CubicalSignatureKaposiKovacsDisplayedPositive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPositive

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open BoundSides (CubeSub)

universe u

variable {Γ Δ Ξ : Context.{u}} {domain : Fibrant.{u+1,u} Γ}
  {codomain : Formed domain.family.total} {function : Term Δ (Formed.product domain codomain).total}
  (data : ContextualData function) (fn : data.FunctionSection (Map.identityMap Δ))

private noncomputable abbrev prefixMap :=
  data.argument.projection.thenMap (PositiveData.ordinary function).family.projection

private noncomputable def genericArgument : data.DomainSection (prefixMap data) where
  ordinary := data.argument.projection
  over := rfl
  witness := Map.identityMap _
  witnessOf := rfl

/-- Evaluate the supplied displayed function on the generic displayed
argument, keeping the full ordinary and displayed coordinates. -/
noncomputable def onArgument : Map data.argument.total data.evaluated.total :=
  data.apply (fn.substitute data (prefixMap data)) (genericArgument data)

theorem onArgument_at : (onArgument data fn).thenMap data.evaluated.projection = Map.identityMap _ :=
  data.apply_at _ _

theorem onArgument_ordinary :
    (onArgument data fn).thenMap data.ordinaryResult =
      data.argument.projection.thenMap (PositiveData.underlyingApplication function).name :=
  data.application_reads _ _

variable (argument : PathLine Ξ data.argument.projection)

/-- Changing the displayed argument along a path transports the
displayed application along the corresponding underlying result line. -/
noncomputable def applicationLine : PathLine Ξ data.ordinaryResult where
  line point := (PositiveData.underlyingApplication function).name.apply (argument.line point)
  natural point sub := ((PositiveData.underlyingApplication function).name.natural (argument.line point) sub.lift).trans
    (congrArg (PositiveData.underlyingApplication function).name.apply (argument.natural point sub))
  endpoint side := (argument.endpoint side).thenMap (onArgument data fn)
  endpoint_at side point :=
    (congrArg (fun name => name.apply ((argument.endpoint side).apply point)) (onArgument_ordinary data fn)).trans
      ((congrArg (PositiveData.underlyingApplication function).name.apply (argument.endpoint_at side point)).trans
        ((PositiveData.underlyingApplication function).name.natural (argument.line point) (CubeSub.close side)).symm)

noncomputable def applyArgumentPath : Map argument.displayed.total (applicationLine data fn argument).displayed.total where
  apply proof := ⟨proof.1, {
    value := (onArgument data fn).apply proof.2.value
    atLine := (congrArg (fun name => name.apply proof.2.value) (onArgument_ordinary data fn)).trans
      (congrArg (PositiveData.underlyingApplication function).name.apply proof.2.atLine)
    endpoint side := ((onArgument data fn).natural proof.2.value (CubeSub.close side)).trans
      (congrArg (onArgument data fn).apply (proof.2.endpoint side)) }⟩
  natural proof sub := Sigma.ext rfl
    (PathLine.Member.heq_value rfl ((onArgument data fn).natural proof.2.value sub.lift))

theorem apply_argument_endpoint {d : Nat} (proof : argument.displayed.total.At d) (side : Bool) :
    data.evaluated.total.restrict (((applyArgumentPath data fn argument).apply proof).2.value) (CubeSub.close side) =
      (onArgument data fn).apply ((argument.endpoint side).apply proof.1) :=
  ((applyArgumentPath data fn argument).apply proof).2.endpoint side

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPositive
