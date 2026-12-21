import CubicalSignatureNativeFixedCodeLineTransport
import CubicalSignatureNativeSignedKanRealignment
import CubicalSignatureKaposiKovacsDisplayedUniverse

namespace NatCubical.Glue.Sections.SignatureNativeSignedCartesianRealignment

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeSignedDisplayRealignment (EndpointIso prescribedInclude prescribedInclude_exact wholeIso)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (basic : Model (Cylinder A))

abbrev EndMap (side : Bool) :=
  FamilyMap (ends side).family.projection basic.family.projection (endpointMap A side)

variable (insert : ∀ side, EndMap (ends := ends) basic side) (cartesian : ∀ side, (insert side).Lift)

private abbrev readEnd (side : Bool) := basic.family.reindexFamilyMap (endpointMap A side)
private abbrev readLift (side : Bool) := basic.family.reindexLift (endpointMap A side)

private def toEnd (side : Bool) :=
  liftMap (cartesian side) (basic.family.reindex (endpointMap A side)).projection
    (readEnd basic side).value (readEnd basic side).over

private def fromEnd (side : Bool) :=
  liftMap (readLift basic side) (ends side).family.projection (insert side).value (insert side).over

private theorem toEnd_base (side : Bool) {d : Nat}
    (point : (basic.family.reindex (endpointMap A side)).total.At d) :
    ((toEnd basic insert cartesian side).apply point).1 = point.1 :=
  (cartesian side).lift_parameter _ _ ((readEnd basic side).over point)

private theorem toEnd_reads (side : Bool) {d : Nat}
    (point : (basic.family.reindex (endpointMap A side)).total.At d) :
    (insert side).value.apply ((toEnd basic insert cartesian side).apply point) =
      (readEnd basic side).value.apply point :=
  (cartesian side).lift_value _ _ ((readEnd basic side).over point)

private theorem fromEnd_base (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    ((fromEnd basic insert side).apply point).1 = point.1 :=
  (readLift basic side).lift_parameter _ _ ((insert side).over point)

private theorem fromEnd_reads (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (readEnd basic side).value.apply ((fromEnd basic insert side).apply point) = (insert side).value.apply point :=
  (readLift basic side).lift_value _ _ ((insert side).over point)

/-- Two Cartesian lifts of the same signed face identify its total spaces. -/
def endpointIso (side : Bool) : EndpointIso basic.family (fun tag => (ends tag).family) side where
  iso := ⟨toEnd basic insert cartesian side, fromEnd basic insert side,
    fun point => (readLift basic side).ext
      ((fromEnd_base basic insert side _).trans (toEnd_base basic insert cartesian side point))
      ((fromEnd_reads basic insert side _).trans (toEnd_reads basic insert cartesian side point)),
    fun point => (cartesian side).ext
      ((toEnd_base basic insert cartesian side _).trans (fromEnd_base basic insert side point))
      ((toEnd_reads basic insert cartesian side _).trans (fromEnd_reads basic insert side point))⟩
  over := Map.equal_of_apply_eq (toEnd_base basic insert cartesian side)

/-- Realignment retains the entire underlying family up to a strict
    isomorphism and installs the original chosen Kan operations at the signs. -/
def line : Line ends where
  whole := SignatureNativePrefixCodeLineKanRealignment.fibrant basic ends (endpointIso basic insert cartesian)
  atEnd := SignatureNativePrefixCodeLineKanRealignment.atEnd basic ends (endpointIso basic insert cartesian)

abbrev chart : Iso (line basic insert cartesian).whole.family.total basic.family.total :=
  (wholeIso basic.family (fun side => (ends side).family) (endpointIso basic insert cartesian)).symm

theorem chart_over : (chart basic insert cartesian).forward.thenMap basic.family.projection =
    (line basic insert cartesian).whole.family.projection := rfl

private theorem inclusion_eq (side : Bool) : (line basic insert cartesian).include side =
    prescribedInclude basic.family (fun tag => (ends tag).family) (endpointIso basic insert cartesian) side := by
  have realized {T : Displayed.{u+1,u} (Cylinder A)} {E : Displayed.{u+1,u} A}
      (same : T.reindex (endpointMap A side) = E) :
      T.realizedMap (endpointMap A side) same =
        cast (congrArg (fun family => FamilyMap family.projection T.projection (endpointMap A side)) same)
          (T.reindexFamilyMap (endpointMap A side)) := by
    cases same
    rfl
  exact (realized (congrArg Fibrant.family ((line basic insert cartesian).atEnd side))).trans
    (prescribedInclude_exact basic.family (fun tag => (ends tag).family) (endpointIso basic insert cartesian) side).symm

/-- The realigned inclusion reads the supplied Cartesian inclusion exactly. -/
theorem include_reads (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (chart basic insert cartesian).forward.apply (((line basic insert cartesian).include side).value.apply point) =
      (insert side).value.apply point := by
  rw [inclusion_eq basic insert cartesian side]
  exact ((chart basic insert cartesian).forward_backward
    ((readEnd basic side).value.apply ((fromEnd basic insert side).apply point))).trans
    (fromEnd_reads basic insert side point)

end
end NatCubical.Glue.Sections.SignatureNativeSignedCartesianRealignment
