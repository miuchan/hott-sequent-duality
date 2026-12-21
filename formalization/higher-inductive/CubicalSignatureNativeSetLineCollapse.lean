import CubicalSignatureNativeSetTransportProfiles
import CubicalSignatureKaposiKovacsDisplayedUniverse

namespace NatCubical.Glue.Sections.SignatureNativeSetLineCollapse

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeSetTransportProfiles (discrete ends)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeFixedCodeLineTransport (Line Move transportSpan include_trajectory)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeCodeLineClockSpan
  (intervalDrop clockContraction lowerProjection upperProjection lowerProjection_read upperProjection_read)
open SignatureNativeLinePathSpans (name trajectory trajectory_name atEnd_value)
open SignatureNativeCodeLineTransportSpans (clock)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {A : Context.{u}} {D : Bool → Type u}

abbrev Lower (A : Context.{u}) (D : Bool → Type u) := (discrete A (D false)).reindex (intervalDrop A)

private def rename {K : Context.{u}} {X Y : Model K} (same : X = Y) : Arrow X Y :=
  same ▸ FamilyMap.identityFamily X.family.projection

private theorem rename_marked {K : Context.{u}} {X Y : Model K} (same : X = Y) : Marked (rename same) := by
  cases same
  exact Marked.identity X

private theorem rename_cancel {K : Context.{u}} {X Y : Model K} (same : X = Y)
    {d : Nat} (p : X.family.total.At d) :
    (rename same.symm).value.apply ((rename same).value.apply p) = p := by
  cases same
  rfl

private theorem rename_reindex {K B : Context.{u}} (base : Map B K) {X Y : Model K} (same : X = Y)
    {d : Nat} (p : (X.reindex base).family.total.At d) :
    (Y.family.reindexFamilyMap base).value.apply
      ((rename (congrArg (fun model : Model K => model.reindex base) same)).value.apply p) =
    (rename same).value.apply ((X.family.reindexFamilyMap base).value.apply p) := by
  cases same
  rfl

private theorem renamed_include {K B : Context.{u}} (base : Map B K) (X : Model K) {Y : Model B}
    (same : X.reindex base = Y) {d : Nat} (p : Y.family.total.At d) :
    (X.family.realizedMap base (congrArg Fibrant.family same)).value.apply p =
      (X.family.reindexFamilyMap base).value.apply ((rename same.symm).value.apply p) := by
  cases same
  rfl

variable (X : Line (ends A D))

private abbrev middle := SignatureNativeCodeLineClockSpan.model X.whole

private def lowerName : Arrow (SignatureNativeCodeLineClockSpan.lowerType X.whole) (Lower A D) :=
  rename (congrArg (fun family : Model A => family.reindex (intervalDrop A)) (X.atEnd false))

/-- The actual moving radial clock reads the lower discrete label of
each original whole path over a point of the entire cylinder. -/
def lowerRead : Arrow (middle X) (Lower A D) :=
  (lowerProjection X.whole).thenFamily (lowerName X)

theorem lowerRead_marked : Marked (lowerRead X) :=
  Marked.thenMap (SignatureNativeCodeLineClockSpan.lowerProjection_marked X.whole) (rename_marked _)

private abbrev upperFill := Classical.choice (SignatureNativeCodeLineClockSpan.upperProjection_marked X.whole)
private abbrev centre := (upperFill X).contractedFibres.centre

/-- Any two whole lifts with the same current value have the same
lower label, because the upper projection contracts each actual
marked fibre and the lower display is discrete. -/
theorem read_factor {d : Nat} (p : (middle X).family.total.At d) :
    (lowerRead X).value.apply ((centre X).apply ((upperProjection X.whole).value.apply p)) =
      (lowerRead X).value.apply p := by
  let upper := (upperFill X).contractedFibres
  let lower := (lowerRead X).value
  let motion := upper.line p
  let bit := fun cube : (Lower A D).family.total.At d => cube.2
  have keep (side : Bool) : (lower.apply ((middle X).family.total.restrict motion (CubeSub.close side))).2 =
      (lower.apply motion).2 :=
    (congrArg bit (lower.natural motion (CubeSub.close side))).symm
  have sameBase : (lower.apply ((centre X).apply ((upperProjection X.whole).value.apply p))).1 =
      (lower.apply p).1 :=
    ((lowerRead X).over _).trans
      (((upperProjection X.whole).over _).symm.trans
        ((congrArg Sigma.fst (upper.sectionAt ((upperProjection X.whole).value.apply p))).trans
          (((upperProjection X.whole).over p).trans ((lowerRead X).over p).symm)))
  exact Sigma.ext sameBase (heq_of_eq
    (((congrArg (fun q => (lower.apply q).2) (upper.lower p)).symm.trans (keep false)).trans
      ((keep true).symm.trans (congrArg (fun q => (lower.apply q).2) (upper.upper p)))))

/-- The actual whole family collapses to its lower discrete label
over the full cylinder, with a uniform lift for every original face. -/
def collapse : Arrow X.whole (Lower A D) where
  value := (centre X).thenMap (lowerRead X).value
  over p :=
    ((lowerRead X).over _).trans
      (((upperProjection X.whole).over _).symm.trans (congrArg Sigma.fst ((upperFill X).contractedFibres.sectionAt p)))

def collapseUniform : UniformFillers (over := (collapse X).value) Cofibrations.original :=
  UniformFillers.retract {
    intoDomain := centre X
    backDomain := (upperProjection X.whole).value
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := read_factor X
    domainCancel := (upperFill X).contractedFibres.sectionAt
    baseCancel := fun _ => rfl } (Classical.choice (lowerRead_marked X))

private abbrev forget := ((discrete A (D false)).family.reindexFamilyMap (intervalDrop A)).value

private theorem lower_reads {d : Nat} (p : (middle X).family.total.At d) :
    (X.include false).value.apply ((forget (A := A) (D := D)).apply ((lowerRead X).value.apply p)) =
      X.whole.family.total.restrict ((trajectory (clockContraction A) X.whole).apply p) (CubeSub.close false) := by
  let q := (lowerProjection X.whole).value.apply p
  let prior := X.whole.reindex (endpointMap A false)
  let zero := endpointMap A false
  let base := intervalDrop A
  have reading := rename_reindex base (X.atEnd false) q
  have lifts :
      (X.whole.family.reindexFamilyMap zero).value.apply ((prior.family.reindexFamilyMap base).value.apply q) =
        X.whole.family.total.restrict ((trajectory (clockContraction A) X.whole).apply p) (CubeSub.close false) :=
    (lowerProjection_read X.whole p).trans
      (atEnd_value (clockContraction A) X.whole false p)
  exact (renamed_include zero X.whole (X.atEnd false) _).trans
    ((congrArg (fun point => (X.whole.family.reindexFamilyMap zero).value.apply
       ((rename (X.atEnd false).symm).value.apply point)) reading).trans
      ((congrArg (X.whole.family.reindexFamilyMap zero).value.apply (rename_cancel (X.atEnd false) _)).trans lifts))

private theorem upper_reads {d : Nat} (p : (middle X).family.total.At d) :
    (upperProjection X.whole).value.apply p =
      X.whole.family.total.restrict ((trajectory (clockContraction A) X.whole).apply p) (CubeSub.close true) :=
  (upperProjection_read X.whole p).trans (atEnd_value (clockContraction A) X.whole true p)

/-- Any whole lift of the moving clock computes the same lower label.
The endpoint equations compare the actual restrictions in the
original signed line. -/
theorem collapse_reads {d : Nat} (base : (Cylinder A).At d) (whole : X.whole.family.total.At (d+1))
    (over : whole.1 = (clockContraction A).line base)
    (lower : (discrete A (D false)).family.total.At d) (upper : X.whole.family.total.At d)
    (readLower : X.whole.family.total.restrict whole (CubeSub.close false) = (X.include false).value.apply lower)
    (readUpper : X.whole.family.total.restrict whole (CubeSub.close true) = upper) :
    (forget (A := A) (D := D)).apply ((collapse X).value.apply upper) = lower := by
  let p := name (clockContraction A) X.whole base whole over
  have read := trajectory_name (clockContraction A) X.whole base whole over
  have current := (upper_reads X p).trans
    ((congrArg (fun value => X.whole.family.total.restrict value (CubeSub.close true)) read).trans readUpper)
  have low := (lower_reads X p).trans
    ((congrArg (fun value => X.whole.family.total.restrict value (CubeSub.close false)) read).trans readLower)
  apply X.include_injective false
  exact (congrArg (fun value => (X.include false).value.apply ((forget (A := A) (D := D)).apply ((collapse X).value.apply value)))
      current.symm).trans
    ((congrArg (fun value => (X.include false).value.apply ((forget (A := A) (D := D)).apply value)) (read_factor X p)).trans low)

theorem collapse_lower {d : Nat} (point : (discrete A (D false)).family.total.At d) :
    (forget (A := A) (D := D)).apply ((collapse X).value.apply ((X.include false).value.apply point)) = point := by
  let value := (X.include false).value.apply point
  let base := (endpointMap A false).apply point.1
  let whole := X.whole.family.total.restrict value CubeSub.weaken
  have over : whole.1 = (clockContraction A).line base :=
    (congrArg (fun p => (Cylinder A).restrict p CubeSub.weaken) ((X.include false).over point)).trans
      (SignatureNativeCodeLineClockSpan.line_at_lower A point.1).symm
  exact collapse_reads X base whole over point value
    (restrict_weaken_close X.whole.family.total value false)
    (restrict_weaken_close X.whole.family.total value true)

theorem collapse_upper {d : Nat} (point : (discrete A (D true)).family.total.At d) :
    (forget (A := A) (D := D)).apply ((collapse X).value.apply ((X.include true).value.apply point)) =
      (SignatureNativeSetTransportProfiles.read (transportSpan (ends A D) X) true).value.apply point := by
  let span := transportSpan (ends A D) X
  let lift := (Classical.choice (span.cover true)).contractedFibres
  let sample := lift.centre.apply point
  let named := trajectory (clock A) X.whole
  have base : sample.1 = point.1 :=
    ((span.leg true).over sample).symm.trans (congrArg Sigma.fst (lift.sectionAt point))
  have over : (named.apply sample).1 = (clockContraction A).line ((endpointMap A true).apply point.1) :=
    (congrArg (clock A).line base).trans (SignatureNativeCodeLineClockSpan.line_at_upper A point.1).symm
  exact collapse_reads X ((endpointMap A true).apply point.1) (named.apply sample) over
    ((span.leg false).value.apply sample) ((X.include true).value.apply point)
      (include_trajectory (ends A D) X false sample).symm
      ((include_trajectory (ends A D) X true sample).symm.trans
        (congrArg (X.include true).value.apply (lift.sectionAt point)))

section Varying

variable {B : Context.{u}} {E : Bool → Type u} (base : Map A B)
  (lower : FamilyMap (discrete A (D false)).family.projection (discrete B (E false)).family.projection base)

/-- The actual arbitrary lower map acts on the full constant
cylinders of the discrete displays. -/
def lowerAction : FamilyMap (Lower A D).family.projection (Lower B E).family.projection (cylinderMap base) where
  value := liftMap ((discrete B (E false)).family.reindexLift (intervalDrop B))
    ((Lower A D).family.projection.thenMap (cylinderMap base))
    ((forget (A := A) (D := D)).thenMap lower.value) (fun p => lower.over ((forget (A := A) (D := D)).apply p))
  over p := ((discrete B (E false)).family.reindexLift (intervalDrop B)).lift_parameter _ _
    (lower.over ((forget (A := A) (D := D)).apply p))

theorem lowerAction_reads {d : Nat} (p : (Lower A D).family.total.At d) :
    (forget (A := B) (D := E)).apply ((lowerAction base lower).value.apply p) =
      lower.value.apply ((forget (A := A) (D := D)).apply p) :=
  ((discrete B (E false)).family.reindexLift (intervalDrop B)).lift_value _ _
    (lower.over ((forget (A := A) (D := D)).apply p))

variable {X} {Y : Line (ends B E)}
  (move : FamilyMap X.whole.family.projection Y.whole.family.projection (cylinderMap base))
  (sign : (X.include false).value.thenMap move.value = lower.value.thenMap (Y.include false).value)

include sign in
/-- The radial collapse is natural over arbitrary changes of base
and arbitrary functions of sets on the prescribed lower sign. -/
theorem collapse_natural :
    move.thenFamily (collapse Y) = (collapse X).thenFamily (lowerAction base lower) := by
  apply FamilyMap.equal_of_value_eq
  intro d p
  let sample := (centre X).apply p
  let tube := (trajectory (clockContraction A) X.whole).apply sample
  let value := (forget (A := A) (D := D)).apply ((collapse X).value.apply p)
  have lo : X.whole.family.total.restrict tube (CubeSub.close false) = (X.include false).value.apply value :=
    (lower_reads X sample).symm
  have hi : X.whole.family.total.restrict tube (CubeSub.close true) = p :=
    (upper_reads X sample).symm.trans ((upperFill X).contractedFibres.sectionAt p)
  have over : (move.value.apply tube).1 = (clockContraction B).line ((cylinderMap base).apply sample.1) :=
    (move.over tube).trans (Prod.ext (base.natural sample.1.1 CubeSub.weaken).symm rfl)
  have nextLo : Y.whole.family.total.restrict (move.value.apply tube) (CubeSub.close false) =
      (Y.include false).value.apply (lower.value.apply value) :=
    (move.value.natural tube (CubeSub.close false)).trans
      ((congrArg move.value.apply lo).trans (congrArg (fun m => m.apply value) sign))
  have nextHi : Y.whole.family.total.restrict (move.value.apply tube) (CubeSub.close true) = move.value.apply p :=
    (move.value.natural tube (CubeSub.close true)).trans (congrArg move.value.apply hi)
  exact ((discrete B (E false)).family.reindexLift (intervalDrop B)).ext
    (((move.thenFamily (collapse Y)).over p).trans (((collapse X).thenFamily (lowerAction base lower)).over p).symm)
    ((collapse_reads Y ((cylinderMap base).apply sample.1) (move.value.apply tube) over
        (lower.value.apply value) (move.value.apply p) nextLo nextHi).trans
      (lowerAction_reads base lower ((collapse X).value.apply p)).symm)

end Varying

end
end NatCubical.Glue.Sections.SignatureNativeSetLineCollapse
