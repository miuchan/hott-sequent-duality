import CubicalSignatureNativeVaryingReedySpans
import CubicalSignatureNativeSignedCartesianRealignment
import CubicalSignatureNativeCodeLineTableMatching

namespace NatCubical.Glue.Sections.SignatureNativeVaryingCartesianLine

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativeCodeLineFixedFibre (install installedInclude)
open SignatureNativeCodeLinePullbacks (endpointMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeCodeLineTableMatching (matchingIso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X : P.models.Obj} (Y : Model ends) (f : P.models.Hom X Y.old)
  (fibres : ∀ side, ((ends side).change f).Lift)

private abbrev clockChange := (cylinder S).change f
private abbrev raw := Y.native.family.reindex (clockChange Y f)
private abbrev readRaw := Y.native.family.family.reindexFamilyMap (clockChange Y f)
private abbrev liftRaw := Y.native.family.family.reindexLift (clockChange Y f)

private abbrev endFirst (side : Bool) := ((ends side).family X).family.projection
private abbrev endNext (side : Bool) := (Y.includeEnd side).value
private abbrev endChange (side : Bool) := ((ends side).change f)

private def nameEnd (side : Bool) :=
  (endChange Y f side).value.thenMap (endNext Y side)

private theorem nameEnd_over (side : Bool) {d : Nat} (point : ((ends side).family X).family.total.At d) :
    Y.native.projection.apply ((nameEnd Y f side).apply point) =
      (clockChange Y f).apply ((endpointMap (S.space X) side).apply point.1) :=
  ((Y.includeEnd side).over ((endChange Y f side).value.apply point)).trans
    ((congrArg ((signed S side).map Y.old).apply ((endChange Y f side).over point)).trans
      (congrArg (fun map => map.apply point.1) ((signed S side).natural f)).symm)

private def insert (side : Bool) :
    FamilyMap (endFirst (ends := ends) (X := X) side) (raw Y f).family.projection (endpointMap (S.space X) side) :=
  ⟨liftMap (liftRaw Y f) ((endFirst (ends := ends) (X := X) side).thenMap (endpointMap (S.space X) side))
      (nameEnd Y f side) (nameEnd_over Y f side),
    fun point => (liftRaw Y f).lift_parameter _ _ (nameEnd_over Y f side point)⟩

private theorem insert_reads (side : Bool) {d : Nat} (point : ((ends side).family X).family.total.At d) :
    (readRaw Y f).value.apply ((insert Y f side).value.apply point) = (nameEnd Y f side).apply point :=
  (liftRaw Y f).lift_value _ _ (nameEnd_over Y f side point)

private theorem endpoint_fit (side : Bool) {d : Nat} (parameter : (S.space X).At d)
    (point : (raw Y f).family.total.At d) (over : point.1 = (endpointMap (S.space X) side).apply parameter) :
    Y.native.projection.apply ((readRaw Y f).value.apply point) =
      ((signed S side).map Y.old).apply ((S.change f).apply parameter) :=
  ((readRaw Y f).over point).trans ((congrArg (clockChange Y f).apply over).trans
    (congrArg (fun map => map.apply parameter) ((signed S side).natural f)))

private def retained (side : Bool) {d : Nat} (parameter : (S.space X).At d)
    (point : (raw Y f).family.total.At d) (over : point.1 = (endpointMap (S.space X) side).apply parameter) :=
  (Y.includeEnd_lift side).lift ((S.change f).apply parameter) ((readRaw Y f).value.apply point)
    (endpoint_fit Y f side parameter point over)

private theorem endChange_injective (side : Bool) {d : Nat} {a b : ((ends side).family X).family.total.At d}
    (parameter : a.1 = b.1) (same : (insert Y f side).value.apply a = (insert Y f side).value.apply b) :
    (endChange Y f side).value.apply a = (endChange Y f side).value.apply b := by
  apply (Y.includeEnd_lift side).ext
  · exact ((endChange Y f side).over a).trans ((congrArg (S.change f).apply parameter).trans ((endChange Y f side).over b).symm)
  · exact (insert_reads Y f side a).symm.trans
      ((congrArg (readRaw Y f).value.apply same).trans (insert_reads Y f side b))

/-- The original endpoint families have actual Cartesian signed maps
    into the raw whole-cylinder pullback. Only the two input lifts are
    used, with no assumptions about preservation of chosen Kan fillers. -/
def signedLift (side : Bool) : (insert Y f side).Lift where
  lift parameter point over :=
    (fibres side).lift parameter (retained Y f side parameter point over)
      ((Y.includeEnd_lift side).lift_parameter _ _ (endpoint_fit Y f side parameter point over))
  lift_parameter _ _ _ := (fibres side).lift_parameter _ _ _
  lift_value parameter point over := by
    let fit := endpoint_fit Y f side parameter point over
    let endValue := retained Y f side parameter point over
    let named := (fibres side).lift parameter endValue ((Y.includeEnd_lift side).lift_parameter _ _ fit)
    apply (liftRaw Y f).ext
    · exact ((insert Y f side).over named).trans
        ((congrArg (endpointMap (S.space X) side).apply ((fibres side).lift_parameter _ _ _)).trans over.symm)
    · exact (insert_reads Y f side named).trans
        ((congrArg (endNext Y side).apply ((fibres side).lift_value _ _ _)).trans
          ((Y.includeEnd_lift side).lift_value _ _ fit))
  ext parameter same := (fibres side).ext parameter (endChange_injective Y f side parameter same)

private abbrev fixed := SignatureNativeSignedCartesianRealignment.line (raw Y f) (insert Y f) (signedLift Y f fibres)
private abbrev chart := SignatureNativeSignedCartesianRealignment.chart (raw Y f) (insert Y f) (signedLift Y f fibres)

/-- Realign the two named signs of the actual external pullback and
    retain their original chosen endpoint Kan operations exactly. -/
def object : Model ends := install ends X (fixed Y f fibres)

private theorem chart_over {d : Nat} (point : (object Y f fibres).native.total.At d) :
    ((chart Y f fibres).forward.apply point).1 = point.1 := rfl

/-- The actual relative arrow from the realigned line to its original
    target uses the raw pullback chart on all cubes. -/
def projection : Arrow (object Y f fibres) Y where
  native := ⟨f, ⟨(chart Y f fibres).forward.thenMap (readRaw Y f).value,
    fun point => ((readRaw Y f).over ((chart Y f fibres).forward.apply point)).trans
      (congrArg (clockChange Y f).apply (chart_over Y f fibres point))⟩⟩
  atEnd side := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map : Map ((ends side).family X).family.total (object Y f fibres).native.total =>
      (readRaw Y f).value.apply ((chart Y f fibres).forward.apply (map.apply point)))
      (installedInclude ends X (fixed Y f fibres) side)).trans
      ((congrArg (readRaw Y f).value.apply
        (SignatureNativeSignedCartesianRealignment.include_reads (raw Y f) (insert Y f) (signedLift Y f fibres) side point)).trans
        (insert_reads Y f side point))

/-- The original line projection is Cartesian on the literal full
    family after sign realignment. -/
def wholeLift : (projection Y f fibres).native.value.Lift where
  lift parameter point fits := (chart Y f fibres).backward.apply ((liftRaw Y f).lift parameter point fits)
  lift_parameter parameter point fits := by
    let raw := (liftRaw Y f).lift parameter point fits
    let into := (chart Y f fibres).backward.apply raw
    exact ((chart_over Y f fibres into).symm.trans (congrArg Sigma.fst ((chart Y f fibres).forward_backward raw))).trans
      ((liftRaw Y f).lift_parameter parameter point fits)
  lift_value parameter point fits :=
    (congrArg (readRaw Y f).value.apply ((chart Y f fibres).forward_backward _)).trans
      ((liftRaw Y f).lift_value parameter point fits)
  ext {d} {a b} same value := by
    have raw : (chart Y f fibres).forward.apply a = (chart Y f fibres).forward.apply b := (liftRaw Y f).ext
      ((chart_over Y f fibres a).trans (same.trans (chart_over Y f fibres b).symm)) value
    exact ((chart Y f fibres).backward_forward a).symm.trans
      ((congrArg (chart Y f fibres).backward.apply raw).trans ((chart Y f fibres).backward_forward b))

/-- An earlier mark lifts to an original code-line mark: the relative
    matching map of the chosen Cartesian arrow is an isomorphism. -/
theorem projection_marked (mark : P.Marked f) :
    SignatureNativeMixedCodeLineExtension.Marked P ends (projection Y f fibres) := by
  let e := matchingIso (projection Y f fibres).native.value (wholeLift Y f fibres)
  exact ⟨mark, ⟨UniformFillers.retract (larger := Map.identityMap _) {
    intoDomain := e.forward
    backDomain := e.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := e.forward_backward
    domainCancel := e.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity _ Cofibrations.original)⟩⟩

section Factor

variable {Z : Model ends} (g : Arrow Z Y) (k : P.models.Hom Z.old X)
  (over : g.native.old = P.models.thenDo k f)

include over in
private theorem factor_fits {d : Nat} (point : Z.native.total.At d) :
    Y.native.projection.apply (g.native.value.value.apply point) =
      (clockChange Y f).apply (((cylinder S).change k).apply point.1) :=
  (g.native.value.over point).trans ((congrArg (fun f => ((cylinder S).change f).apply point.1) over).trans
    (congrArg (fun map => map.apply point.1) ((cylinder S).change_comp k f)))

private def factorValue : FamilyMap Z.native.projection (object Y f fibres).native.projection ((cylinder S).change k) :=
  ⟨liftMap (wholeLift Y f fibres) (Z.native.projection.thenMap ((cylinder S).change k))
      g.native.value.value (factor_fits Y f g k over),
    fun point => (wholeLift Y f fibres).lift_parameter _ _ (factor_fits Y f g k over point)⟩

private theorem factor_reads {d : Nat} (point : Z.native.total.At d) :
    (projection Y f fibres).native.value.value.apply ((factorValue Y f fibres g k over).value.apply point) =
      g.native.value.value.apply point :=
  (wholeLift Y f fibres).lift_value _ _ (factor_fits Y f g k over point)

include over in
private theorem factor_signed (side : Bool) {d : Nat} (point : ((ends side).family Z.old).family.total.At d) :
    (factorValue Y f fibres g k over).value.apply ((Z.includeEnd side).value.apply point) =
      ((object Y f fibres).includeEnd side).value.apply (((ends side).change k).value.apply point) := by
  let named := ((ends side).change k).value.apply point
  let sideIn := (Z.includeEnd side).value.apply point
  apply (wholeLift Y f fibres).ext
  · exact ((factorValue Y f fibres g k over).over sideIn).trans
      ((congrArg ((cylinder S).change k).apply ((Z.includeEnd side).over point)).trans
        ((congrArg (fun map => map.apply point.1) ((signed S side).natural k)).trans
          ((congrArg ((signed S side).map X).apply (((ends side).change k).over point)).symm.trans
            (((object Y f fibres).includeEnd side).over named).symm)))
  · exact (factor_reads Y f fibres g k over sideIn).trans
      ((congrArg (fun map => map.apply point) (g.atEnd side)).trans
        ((congrArg (fun earlier => (Y.includeEnd side).value.apply (((ends side).change earlier).value.apply point)) over).trans
          ((congrArg (fun map => (Y.includeEnd side).value.apply (map.apply point)) ((ends side).map_comp k f)).trans
            (congrArg (fun map => map.apply named) ((projection Y f fibres).atEnd side)).symm)))

/-- Cartesian lifting in the actual code-line category, including both
    signed boundary equations and an arbitrary leading earlier arrow. -/
def factor : Arrow Z (object Y f fibres) where
  native := ⟨k, factorValue Y f fibres g k over⟩
  atEnd side := Map.equal_of_apply_eq fun point => factor_signed Y f fibres g k over side point

theorem factor_commutes : (factor Y f fibres g k over).thenMap (projection Y f fibres) = g :=
  Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext over.symm
    (Map.equal_of_apply_eq fun point => factor_reads Y f fibres g k over point))

theorem factor_unique (candidate : Arrow Z (object Y f fibres))
    (overCandidate : candidate.native.old = k) (factors : candidate.thenMap (projection Y f fibres) = g) :
    candidate = factor Y f fibres g k over := by
  refine Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext overCandidate (Map.equal_of_apply_eq fun point => ?_))
  apply (wholeLift Y f fibres).ext
  · exact (candidate.native.value.over point).trans
      ((congrArg (fun move => ((cylinder S).change move).apply point.1) overCandidate).trans
        ((factorValue Y f fibres g k over).over point).symm)
  · exact (congrArg (fun move => (Arrow.native move).value.value.apply point) factors).trans
      (factor_reads Y f fibres g k over point).symm

end Factor

end
end NatCubical.Glue.Sections.SignatureNativeVaryingCartesianLine
