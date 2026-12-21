import CubicalSignatureNativePrefixRelativeMapSpaces
import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.SignatureNativeRelativeRestrictionHomotopy

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRelativeMapSpaces (Space SliceMap atZero fromZero restrict)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (ContractedFibres)

universe u

variable {A S R E : Context.{u}} (overS : Map S A) (overE : Map E A) (overR : Map R A)

private def clock (rank : Nat) : (representable 1).At (rank+1) :=
  Quot.mk _ (fun _ => .literal 0 true)

private def edge (cube : (Space overR overE).At 1) : RelativeMapHomotopy overR overE where
  line {d} value := cube.val.apply (R.restrict value CubeSub.weaken, clock d)
  lineAt value :=
    (congrArg (fun map => map.apply (R.restrict value CubeSub.weaken, clock _)) cube.property).trans
      (overR.natural value CubeSub.weaken).symm
  natural value sub := (cube.val.natural _ sub.lift).trans
    (congrArg cube.val.apply (Prod.ext (restrict_weaken_lift R value sub) rfl))

private theorem edge_end (cube : (Space overR overE).At 1) (side : Bool) :
    ((edge overE overR cube).atEnd side).value =
      (atZero overR overE ((Space overR overE).restrict cube (CubeSub.close side))).val := by
  apply Map.equal_of_apply_eq
  intro d point
  change E.restrict (cube.val.apply (R.restrict point CubeSub.weaken, clock d)) (CubeSub.close side) = _
  refine (cube.val.natural _ _).trans (congrArg cube.val.apply ?_)
  apply Prod.ext (restrict_weaken_close R point side)
  change Quot.mk CubeEquivalent (CubeSub.thenDo ((fun _ => .literal 0 true) : CubeSub 1 (d+1)) (CubeSub.close side)) =
    Quot.mk CubeEquivalent ((CubeSub.close side : CubeSub 1 0).thenDo (Fin.elim0 : CubeSub 0 d))
  apply congrArg (Quot.mk _)
  funext axis
  refine Fin.cases ?_ (fun impossible => nomatch impossible) axis
  cases side <;> rfl

variable {overS overE overR} (inclusion : Map S R) (commutes : inclusion.thenMap overR = overS)
  (contract : ContractedFibres (restrict overS overE overR inclusion commutes))

/-- Evaluate the vertical line from the centre to a strict slice map at the
    actual fresh dimension of each generalized source value. -/
def toMember (map : SliceMap overR overE) : RelativeMapHomotopy overR overE :=
  edge overE overR (contract.line (fromZero overR overE map))

theorem toMember_upper (map : SliceMap overR overE) :
    ((toMember inclusion commutes contract map).atEnd true).value = map.val :=
  (edge_end overE overR _ true).trans
    (congrArg (fun cube => (atZero overR overE cube).val) (contract.upper (fromZero overR overE map)))

private theorem toMember_lower (map : SliceMap overR overE) :
    ((toMember inclusion commutes contract map).atEnd false).value =
      (atZero overR overE (contract.centre.apply
        ((restrict overS overE overR inclusion commutes).apply (fromZero overR overE map)))).val :=
  (edge_end overE overR _ false).trans
    (congrArg (fun cube => (atZero overR overE cube).val) (contract.lower (fromZero overR overE map)))

theorem toMember_same_lower {first next : SliceMap overR overE}
    (same : inclusion.thenMap first.val = inclusion.thenMap next.val) :
    ((toMember inclusion commutes contract first).atEnd false).value =
      ((toMember inclusion commutes contract next).atEnd false).value := by
  rw [toMember_lower, toMember_lower]
  apply congrArg (fun cube => (atZero overR overE (contract.centre.apply cube)).val)
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun map => map.apply point.1) same

/-- The entire line fixes the restriction. In particular it is stationary
    on every generalized member in the actual image of the inclusion. -/
theorem toMember_stationary (map : SliceMap overR overE) {d : Nat} (point : S.At d) :
    (toMember inclusion commutes contract map).line (inclusion.apply point) =
      E.restrict (map.val.apply (inclusion.apply point)) CubeSub.weaken := by
  let cube := contract.line (fromZero overR overE map)
  have fixed := congrArg (fun value : (Space overS overE).At 1 =>
    value.val.apply (S.restrict point CubeSub.weaken, clock d))
    (contract.overLine (fromZero overR overE map))
  exact (congrArg (fun value => cube.val.apply (value, clock d)) (inclusion.natural point CubeSub.weaken)).trans
    (fixed.trans ((congrArg map.val.apply (inclusion.natural point CubeSub.weaken).symm).trans
      (map.val.natural (inclusion.apply point) CubeSub.weaken).symm))

end NatCubical.Glue.Sections.SignatureNativeRelativeRestrictionHomotopy
