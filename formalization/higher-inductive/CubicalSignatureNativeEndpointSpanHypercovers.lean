import CubicalSignatureNativeFixedCodeLineTransport

namespace NatCubical.Glue.Sections.SignatureNativeEndpointSpanHypercovers

open SignatureIdentityCompiler (Context)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove spans)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback HypercoverSystem)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A}

abbrev marks {X Y : EndpointSpan ends} (move : SpanMove ends X Y) : Prop := Marked move.value

section Pullback

variable {X Y T : EndpointSpan ends} (a : SpanMove ends X T) (b : SpanMove ends Y T)
  (witness : UniformFillers (over := b.value.value) Cofibrations.original)

private abbrev native := SignatureNativeUniverseRoofs.chosenPullback a.value b.value witness
private abbrev C := SignatureNativeUniverseRoofs.category A

private theorem native_left_marked : Marked (native a b witness).left :=
  ⟨SignatureNativeUniverseRoofs.pullbackUniform a.value b.value witness⟩

private def apex : EndpointSpan ends where
  apex := (native a b witness).apex
  leg side := (native a b witness).left.thenFamily (X.leg side)
  cover side := Marked.thenMap (native_left_marked a b witness) (X.cover side)

private def left : SpanMove ends (apex a b witness) X := ⟨(native a b witness).left, fun _ => rfl⟩

private def right : SpanMove ends (apex a b witness) Y := ⟨(native a b witness).right, fun side => by
  let N := native a b witness
  change (C (A := A)).thenDo N.right (Y.leg side) = (C (A := A)).thenDo N.left (X.leg side)
  exact (congrArg ((C (A := A)).thenDo N.right) (b.commutes side).symm).trans
    (((C (A := A)).assoc _ _ _).symm.trans
      ((congrArg (fun move => (C (A := A)).thenDo move (T.leg side)) N.square.symm).trans
        (((C (A := A)).assoc _ _ _).trans (congrArg ((C (A := A)).thenDo N.left) (a.commutes side)))))⟩

private def lift {P : EndpointSpan ends} (p : SpanMove ends P X) (q : SpanMove ends P Y)
    (agree : (spans ends).thenDo p a = (spans ends).thenDo q b) : SpanMove ends P (apex a b witness) :=
  let N := native a b witness
  let lift := N.lift p.value q.value (congrArg SpanMove.value agree)
  ⟨lift, fun side => ((C (A := A)).assoc lift N.left (X.leg side)).symm.trans
    ((congrArg (fun arrow => (C (A := A)).thenDo arrow (X.leg side))
      (N.lift_left p.value q.value (congrArg SpanMove.value agree))).trans (p.commutes side))⟩

/-- The pullback of a marked span refinement retains the two actual
    endpoint arrows and the original marks on the new span. -/
def pullback : Pullback (D := spans ends) a b where
  apex := apex a b witness
  left := left a b witness
  right := right a b witness
  square := SpanMove.ext ends (native a b witness).square
  lift := lift a b witness
  lift_left p q same := SpanMove.ext ends
    ((native a b witness).lift_left p.value q.value (congrArg SpanMove.value same))
  lift_right p q same := SpanMove.ext ends
    ((native a b witness).lift_right p.value q.value (congrArg SpanMove.value same))
  unique p q same move left_eq right_eq := SpanMove.ext ends
    ((native a b witness).unique p.value q.value (congrArg SpanMove.value same) move.value
      (congrArg SpanMove.value left_eq) (congrArg SpanMove.value right_eq))

theorem pullback_marked : marks (pullback a b witness).left := native_left_marked a b witness

end Pullback

/-- The category of two-legged spans at fixed endpoints has the actual
    native apex covers as a hypercover system. -/
def hypercovers (ends : Bool → Model A) : HypercoverSystem (D := spans ends) marks where
  identities X := Marked.identity X.apex
  composition := Marked.thenMap
  isomorphisms inverse := inverse.elim fun inv => Marked.ofInverse
    ⟨inv.inv.value, congrArg SpanMove.value inv.forward_inv, congrArg SpanMove.value inv.inv_forward⟩
  baseChange a b covered :=
    let witness := Classical.choice covered
    ⟨pullback a b witness, pullback_marked a b witness⟩

end
end NatCubical.Glue.Sections.SignatureNativeEndpointSpanHypercovers
