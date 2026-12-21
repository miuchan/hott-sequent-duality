import CubicalSignatureNativeSignedCartesianRealignment

namespace NatCubical.Glue.Sections.SignatureNativeFixedCodeLineHypercovers

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeFixedCodeLineTransport (Line Move category)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Pullback HypercoverSystem)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A}

abbrev marks {X Y : Line ends} (move : Move ends X Y) : Prop := Marked move.whole

section Pullback

variable {X Y T : Line ends} (a : Move ends X T) (b : Move ends Y T)
  (witness : UniformFillers (over := b.whole.value) Cofibrations.original)

open SignatureNativeUniverseRoofs (chosenPullback pack unpack pack_unpack unpack_pack)

private abbrev native := chosenPullback a.whole b.whole witness

private def nativeSign (side : Bool) : Map (ends side).family.total (b.whole.value.pullback a.whole.value) where
  apply point := ⟨((X.include side).value.apply point, (Y.include side).value.apply point),
    (congrArg (fun map => map.apply point) (b.signed side)).trans
      (congrArg (fun map => map.apply point) (a.signed side)).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((X.include side).value.natural point sub) ((Y.include side).value.natural point sub))

private def insert (side : Bool) : SignatureNativeSignedCartesianRealignment.EndMap (ends := ends) (native a b witness).apex side :=
  ⟨(nativeSign a b side).thenMap (unpack a.whole b.whole), (X.include side).over⟩

private theorem insert_left (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (native a b witness).left.value.apply ((insert a b witness side).value.apply point) = (X.include side).value.apply point :=
  congrArg (fun named => named.val.1) (pack_unpack a.whole b.whole ((nativeSign a b side).apply point))

private theorem insert_right (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (native a b witness).right.value.apply ((insert a b witness side).value.apply point) = (Y.include side).value.apply point :=
  congrArg (fun named => named.val.2) (pack_unpack a.whole b.whole ((nativeSign a b side).apply point))

private theorem native_ext {d : Nat} {j k : (native a b witness).apex.family.total.At d}
    (left : (native a b witness).left.value.apply j = (native a b witness).left.value.apply k)
    (right : (native a b witness).right.value.apply j = (native a b witness).right.value.apply k) : j = k :=
  (unpack_pack a.whole b.whole j).symm.trans
    ((congrArg (unpack a.whole b.whole).apply (Subtype.ext (Prod.ext left right))).trans
      (unpack_pack a.whole b.whole k))

private abbrev endLift (Z : Line ends) (side : Bool) : (Z.include side).Lift :=
  Z.whole.family.realizedLift (endpointMap A side) (congrArg Fibrant.family (Z.atEnd side))

private def insertLift (side : Bool) : (insert a b witness side).Lift where
  lift parameter value over := (endLift X side).lift parameter ((native a b witness).left.value.apply value) over
  lift_parameter parameter value over :=
    (endLift X side).lift_parameter parameter ((native a b witness).left.value.apply value) over
  lift_value parameter value over := by
    let N := native a b witness
    let xl := (endLift X side).lift parameter (N.left.value.apply value) over
    have yrOver := (N.right.over value).trans over
    let yr := (endLift Y side).lift parameter (N.right.value.apply value) yrOver
    have xlValue := (endLift X side).lift_value parameter (N.left.value.apply value) over
    have yrValue := (endLift Y side).lift_value parameter (N.right.value.apply value) yrOver
    have agree : xl = yr := by
      apply T.include_injective side
      exact (congrArg (fun map => map.apply xl) (a.signed side)).symm.trans
        ((congrArg a.whole.value.apply xlValue).trans
          ((congrArg (fun map => map.value.apply value) N.square).trans
            ((congrArg b.whole.value.apply yrValue.symm).trans (congrArg (fun map => map.apply yr) (b.signed side)))))
    apply native_ext a b witness
    · exact (insert_left a b witness side xl).trans xlValue
    · exact (insert_right a b witness side xl).trans ((congrArg (Y.include side).value.apply agree).trans yrValue)
  ext _ same := X.include_injective side
    ((insert_left a b witness side _).symm.trans
      ((congrArg (native a b witness).left.value.apply same).trans (insert_left a b witness side _)))

open SignatureNativeSignedCartesianRealignment (line chart include_reads)

private abbrev apex := line (native a b witness).apex (insert a b witness) (insertLift a b witness)
private abbrev iso := chart (native a b witness).apex (insert a b witness) (insertLift a b witness)

private def read : Arrow (apex a b witness).whole (native a b witness).apex :=
  ⟨(iso a b witness).forward, fun _ => rfl⟩

private def name : Arrow (native a b witness).apex (apex a b witness).whole :=
  ⟨(iso a b witness).backward, fun _ => rfl⟩

private theorem read_signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (read a b witness).value.apply (((apex a b witness).include side).value.apply point) =
      (insert a b witness side).value.apply point :=
  include_reads (native a b witness).apex (insert a b witness) (insertLift a b witness) side point

private def left : Move ends (apex a b witness) X where
  whole := (read a b witness).thenFamily (native a b witness).left
  signed side := Map.equal_of_apply_eq fun point =>
    (congrArg (native a b witness).left.value.apply (read_signed a b witness side point)).trans
      (insert_left a b witness side point)

private def right : Move ends (apex a b witness) Y where
  whole := (read a b witness).thenFamily (native a b witness).right
  signed side := Map.equal_of_apply_eq fun point =>
    (congrArg (native a b witness).right.value.apply (read_signed a b witness side point)).trans
      (insert_right a b witness side point)

private abbrev agree {P : Line ends} {p : Move ends P X} {q : Move ends P Y}
    (square : (category ends).thenDo p a = (category ends).thenDo q b) := congrArg Move.whole square

private def moveToApex {P : Line ends} (p : Move ends P X) (q : Move ends P Y)
    (square : (category ends).thenDo p a = (category ends).thenDo q b) : Move ends P (apex a b witness) where
  whole := ((native a b witness).lift p.whole q.whole (agree a b square)).thenFamily (name a b witness)
  signed side := Map.equal_of_apply_eq fun point => by
    let N := native a b witness
    let m := N.lift p.whole q.whole (agree a b square)
    let old := (P.include side).value.apply point
    have reads : m.value.apply old = (insert a b witness side).value.apply point := by
      apply native_ext a b witness
      · exact (congrArg (fun map => map.value.apply old) (N.lift_left p.whole q.whole (agree a b square))).trans
          ((congrArg (fun map => map.apply point) (p.signed side)).trans (insert_left a b witness side point).symm)
      · exact (congrArg (fun map => map.value.apply old) (N.lift_right p.whole q.whole (agree a b square))).trans
          ((congrArg (fun map => map.apply point) (q.signed side)).trans (insert_right a b witness side point).symm)
    exact (congrArg (name a b witness).value.apply (reads.trans (read_signed a b witness side point).symm)).trans
      ((iso a b witness).backward_forward _)

/-- The native pullback of two strict signed moves, with its endpoints
    identified by Cartesian lifts and their original chosen Kan operations. -/
def pullback : Pullback (D := category ends) a b where
  apex := apex a b witness
  left := left a b witness
  right := right a b witness
  square := Move.ext ends (FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.value.apply ((read a b witness).value.apply point)) (native a b witness).square)
  lift := moveToApex a b witness
  lift_left p q square := Move.ext ends (FamilyMap.equal_of_value_eq fun point =>
    (congrArg (native a b witness).left.value.apply ((iso a b witness).forward_backward _)).trans
      (congrArg (fun map => map.value.apply point) ((native a b witness).lift_left p.whole q.whole (agree a b square))))
  lift_right p q square := Move.ext ends (FamilyMap.equal_of_value_eq fun point =>
    (congrArg (native a b witness).right.value.apply ((iso a b witness).forward_backward _)).trans
      (congrArg (fun map => map.value.apply point) ((native a b witness).lift_right p.whole q.whole (agree a b square))))
  unique p q square m left_eq right_eq := Move.ext ends (FamilyMap.equal_of_value_eq fun point => by
    let N := native a b witness
    have reads := N.unique p.whole q.whole (agree a b square) (m.whole.thenFamily (read a b witness))
      (congrArg Move.whole left_eq) (congrArg Move.whole right_eq)
    exact ((iso a b witness).backward_forward (m.whole.value.apply point)).symm.trans
      (congrArg (fun map : Arrow _ N.apex => (name a b witness).value.apply (map.value.apply point)) reads))

theorem pullback_marked : marks (pullback a b witness).left :=
  Marked.thenMap (Marked.ofInverse (arrow := read a b witness)
    ⟨name a b witness, FamilyMap.equal_of_value_eq (iso a b witness).backward_forward,
      FamilyMap.equal_of_value_eq (iso a b witness).forward_backward⟩)
    ⟨SignatureNativeUniverseRoofs.pullbackUniform a.whole b.whole witness⟩

end Pullback

/-- Marked base change is internal to the original fixed signed lines. -/
def hypercovers (ends : Bool → Model A) : HypercoverSystem (D := category ends) marks where
  identities X := Marked.identity X.whole
  composition := Marked.thenMap
  isomorphisms inverse := inverse.elim fun inv => Marked.ofInverse
    ⟨inv.inv.whole, congrArg Move.whole inv.forward_inv, congrArg Move.whole inv.inv_forward⟩
  baseChange a b covered :=
    let witness := Classical.choice covered
    ⟨pullback a b witness, pullback_marked a b witness⟩

end
end NatCubical.Glue.Sections.SignatureNativeFixedCodeLineHypercovers
