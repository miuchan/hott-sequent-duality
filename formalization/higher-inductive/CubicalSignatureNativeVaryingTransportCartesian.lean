import CubicalSignatureNativeVaryingCartesianLine

namespace NatCubical.Glue.Sections.SignatureNativeVaryingTransportCartesian

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeVaryingCodeLineSpans (totalMap totalMap_trajectory clock_change)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativeLinePathSpans (trajectory name trajectory_name)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X Y : Model ends} (f : Arrow X Y) (baseLift : f.native.value.Lift)

private abbrev source := clock (S.space X.old)
private abbrev target := clock (S.space Y.old)
private abbrev out := trajectory (target (Y := Y)) Y.native.family
private abbrev input := trajectory (source (X := X)) X.native.family

private theorem reads_target {d : Nat} (parameter : (S.space X.old).At d)
    (point : ((transport ends).obj Y).span.middle.total.At d)
    (fit : point.1 = (S.change f.native.old).apply parameter) :
    Y.native.projection.apply ((out (Y := Y)).apply point) =
      ((SignatureNativePrefixCylinders.cylinder S).change f.native.old).apply ((source (X := X)).line parameter) :=
  (congrArg (target (Y := Y)).line fit).trans (clock_change (S.change f.native.old) parameter).symm

private def line {d : Nat} (parameter : (S.space X.old).At d)
    (point : ((transport ends).obj Y).span.middle.total.At d)
    (fit : point.1 = (S.change f.native.old).apply parameter) :=
  baseLift.lift ((source (X := X)).line parameter) ((out (Y := Y)).apply point) (reads_target f parameter point fit)

private def liftPoint {d : Nat} (parameter : (S.space X.old).At d)
    (point : ((transport ends).obj Y).span.middle.total.At d)
    (fit : point.1 = (S.change f.native.old).apply parameter) :=
  name (source (X := X)) X.native.family parameter (line f baseLift parameter point fit)
    (baseLift.lift_parameter _ _ (reads_target f parameter point fit))

private theorem liftPoint_trajectory {d : Nat} (parameter : (S.space X.old).At d)
    (point : ((transport ends).obj Y).span.middle.total.At d)
    (fit : point.1 = (S.change f.native.old).apply parameter) :
    (input (X := X)).apply (liftPoint f baseLift parameter point fit) = line f baseLift parameter point fit :=
  trajectory_name _ _ _ _ _

/-- A Cartesian map of the original whole displayed line families
    induces a Cartesian map of the actual trajectory middle families.
    Lift the original target trajectory as a single cube one degree
    higher and then use its unchanged source arity as the name. -/
def middleLift : (totalMap f).value.Lift where
  lift := liftPoint f baseLift
  lift_parameter _ _ _ := rfl
  lift_value parameter point fit := by
    apply SignatureNativeLinePathSpans.ext (target (Y := Y)) Y.native.family fit.symm
    exact (totalMap_trajectory f (liftPoint f baseLift parameter point fit)).trans
      ((congrArg f.native.value.value.apply (liftPoint_trajectory f baseLift parameter point fit)).trans
        (baseLift.lift_value _ _ (reads_target f parameter point fit)))
  ext {d} {first later} same read := by
    apply SignatureNativeLinePathSpans.ext (source (X := X)) X.native.family same
    refine baseLift.ext (left := (input (X := X)).apply first) (right := (input (X := X)).apply later) (congrArg (source (X := X)).line same) ?_
    exact (totalMap_trajectory f first).symm.trans
      ((congrArg (out (Y := Y)).apply read).trans (totalMap_trajectory f later))

/-- In particular transport preserves the original Cartesian lifts of
    varying code lines built by realigning their chosen signs. -/
def projectionLift (f : P.models.Hom X.old Y.old) (endsLift : ∀ side, ((ends side).change f).Lift) :
    ((transport ends).map (SignatureNativeVaryingCartesianLine.projection Y f endsLift)).middle.value.Lift :=
  middleLift (SignatureNativeVaryingCartesianLine.projection Y f endsLift)
    (SignatureNativeVaryingCartesianLine.wholeLift Y f endsLift)

end
end NatCubical.Glue.Sections.SignatureNativeVaryingTransportCartesian
