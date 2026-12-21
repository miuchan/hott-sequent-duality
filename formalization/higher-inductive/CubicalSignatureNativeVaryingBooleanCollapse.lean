import CubicalSignatureNativeDiscreteLineClockCollapse

namespace NatCubical.Glue.Sections.SignatureNativeVaryingBooleanCollapse

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTwoPointsFree (labels)
open SignatureNativeDiscreteTransportComponent (ends)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativeCodeLineClockSpan
  (intervalDrop clockContraction clock_end_false upperProjection upperProjection_marked upperProjection_read)
open SignatureNativeLinePathSpans (trajectory atEnd_value)
open SignatureNativeSignedRestriction (lineLift)
open SignatureNativeDiscreteLineClockCollapse (Lower collapse collapse_reads)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {A B : Context.{u}} {X : Line (ends A)} {Y : Line (ends B)}

private abbrev drop (A : Context.{u}) := (labels A).family.reindexFamilyMap (intervalDrop A)

private structure Trace (X : Line (ends A)) {d : Nat} (upper : X.whole.family.total.At d) where
  base : (Cylinder A).At d
  whole : X.whole.family.total.At (d+1)
  atBase : whole.1 = (clockContraction A).line base
  lower : (labels A).family.total.At d
  atLower : X.whole.family.total.restrict whole (CubeSub.close false) = (X.include false).value.apply lower
  atUpper : X.whole.family.total.restrict whole (CubeSub.close true) = upper

private def trace (X : Line (ends A)) {d : Nat} (upper : X.whole.family.total.At d) : Trace X upper := by
  let lifts := (Classical.choice (upperProjection_marked X.whole)).contractedFibres
  let p := lifts.centre.apply upper
  let tube := (trajectory (clockContraction A) X.whole).apply p
  let lower := X.whole.family.total.restrict tube (CubeSub.close false)
  have base : lower.1 = (endpointMap A false).apply p.1.1 :=
    congrArg (fun m => m.apply p.1) (clock_end_false A)
  let value := (lineLift X false).lift p.1.1 lower base
  exact ⟨p.1, tube, rfl, value, ((lineLift X false).lift_value p.1.1 lower base).symm,
    ((atEnd_value (clockContraction A) X.whole true p).symm.trans (upperProjection_read X.whole p).symm).trans
      (lifts.sectionAt upper)⟩

private theorem clock_change (f : Map A B) {d : Nat} (p : (Cylinder A).At d) :
    (cylinderMap f).apply ((clockContraction A).line p) =
      (clockContraction B).line ((cylinderMap f).apply p) :=
  Prod.ext (f.natural p.1 CubeSub.weaken).symm rfl

variable (f : Map A B) (lower : FamilyMap (labels A).family.projection (labels B).family.projection f)

/-- An arbitrary actual map of Boolean labels acts on the constant
displays over the entire cylinder, including under changing parameters. -/
def lowerAction : FamilyMap (Lower A).family.projection (Lower B).family.projection (cylinderMap f) where
  value := liftMap ((labels B).family.reindexLift (intervalDrop B))
    ((Lower A).family.projection.thenMap (cylinderMap f))
    ((drop A).value.thenMap lower.value) (fun p => lower.over ((drop A).value.apply p))
  over p := ((labels B).family.reindexLift (intervalDrop B)).lift_parameter _ _ (lower.over ((drop A).value.apply p))

theorem lowerAction_reads {d : Nat} (p : (Lower A).family.total.At d) :
    (drop B).value.apply ((lowerAction f lower).value.apply p) =
      lower.value.apply ((drop A).value.apply p) :=
  ((labels B).family.reindexLift (intervalDrop B)).lift_value _ _ (lower.over ((drop A).value.apply p))

variable (move : FamilyMap X.whole.family.projection Y.whole.family.projection (cylinderMap f))
  (sign : (X.include false).value.thenMap move.value = lower.value.thenMap (Y.include false).value)

include sign in
/-- The literal radial collapse commutes with arbitrary varying-base
comparisons of original signed lines as soon as their original lower
signed square commutes. The lower arrow need not be marked or invertible. -/
theorem collapse_natural :
    move.thenFamily (collapse Y) = (collapse X).thenFamily (lowerAction f lower) := by
  apply FamilyMap.equal_of_value_eq
  intro d p
  let t := trace X p
  have before := collapse_reads X t.base t.whole t.atBase t.lower p t.atLower t.atUpper
  have base := (move.over t.whole).trans
    ((congrArg (cylinderMap f).apply t.atBase).trans (clock_change f t.base))
  have atLower : Y.whole.family.total.restrict (move.value.apply t.whole) (CubeSub.close false) =
      (Y.include false).value.apply (lower.value.apply t.lower) :=
    (move.value.natural t.whole (CubeSub.close false)).trans
      ((congrArg move.value.apply t.atLower).trans (congrArg (fun m => m.apply t.lower) sign))
  have atUpper : Y.whole.family.total.restrict (move.value.apply t.whole) (CubeSub.close true) = move.value.apply p :=
    (move.value.natural t.whole (CubeSub.close true)).trans (congrArg move.value.apply t.atUpper)
  have after := collapse_reads Y ((cylinderMap f).apply t.base) (move.value.apply t.whole) base
    (lower.value.apply t.lower) (move.value.apply p) atLower atUpper
  exact ((labels B).family.reindexLift (intervalDrop B)).ext
    (((move.thenFamily (collapse Y)).over p).trans (((collapse X).thenFamily (lowerAction f lower)).over p).symm)
    (after.trans
      (((lowerAction_reads f lower ((collapse X).value.apply p)).trans (congrArg lower.value.apply before)).symm))

end
end NatCubical.Glue.Sections.SignatureNativeVaryingBooleanCollapse
