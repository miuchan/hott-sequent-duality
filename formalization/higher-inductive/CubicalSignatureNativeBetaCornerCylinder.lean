import CubicalSignatureNativeBasedJStrictNaturalityObstruction
import CubicalEquivalenceOperationHomotopy

namespace NatCubical.Glue.Sections.SignatureNativeBetaCornerCylinder

open BasedIdentity (PointedFamily Motive)
open BoundSides (CubeSub)
open RelativeMapHomotopy (intervalBase intervalEnd)

universe u v

noncomputable section

variable {C : Presheaf.{u}} {data : PointedFamily.{v,u} C} (motive : Motive.{v,u,u} data)

/-- The actual native computation is a whole fibrewise line between
    the selected J at reflexivity and the independently given method. -/
def betaPath : RelativeMapHomotopy data.reflexivity motive.over where
  line := motive.beta
  lineAt := motive.beta_at
  natural := motive.beta_natural

theorem betaPath_lower : ((betaPath motive).atEnd false).value = data.reflexivity.thenMap motive.eliminateMap :=
  Map.equal_of_apply_eq fun point => motive.beta_lower point

theorem betaPath_upper : ((betaPath motive).atEnd true).value = motive.method :=
  Map.equal_of_apply_eq fun point => motive.beta_upper point

private def parameters : Map (intervalBase C) (RelativeMapHomotopy.parameterPresheaf data.reflexivity motive.over) where
  apply point := ⟨point.1, motive.method.apply point.1, (motive.atMethod point.1).symm, point.2⟩
  natural point sub := RelativeMapHomotopy.Parameters.eq_fields rfl (motive.method.natural point.1 sub) rfl

/-- Retain the real interval coordinate at the corner. Evaluation at each
    sign reads the actual selected term rather than identifying the ends. -/
def cylinder : Map (intervalBase C) motive.total := (parameters motive).thenMap (betaPath motive).atTime

theorem cylinder_over (point : (intervalBase C).At d) :
    motive.over.apply ((cylinder motive).apply point) = data.reflexivity.apply point.1 :=
  ((betaPath motive).atTime_parameter ((parameters motive).apply point)).trans (motive.atMethod point.1)

theorem cylinder_lower : (intervalEnd C false).thenMap (cylinder motive) =
    data.reflexivity.thenMap motive.eliminateMap :=
  Map.equal_of_apply_eq fun point => ((betaPath motive).atTime_end point (motive.method.apply point)
    (motive.atMethod point).symm false).trans (motive.beta_lower point)

theorem cylinder_upper : (intervalEnd C true).thenMap (cylinder motive) = motive.method :=
  Map.equal_of_apply_eq fun point => ((betaPath motive).atTime_end point (motive.method.apply point)
    (motive.atMethod point).symm true).trans (motive.beta_upper point)

section Counterexample

open FreeCircleInterpretation (terminal)
open SignatureNativeBasedJStrictNaturalityObstruction (relabel relabel_method relabel_j_ne)

private abbrev native := SignatureNativeBasedJStrictNaturalityObstruction.motive

private abbrev trivial : PointedFamily terminal.{0} := ⟨terminal.{0}, Map.identityMap _, Map.identityMap _, fun _ => rfl⟩
private abbrev vertex : terminal.{0}.At 0 := PUnit.unit

/-- In the existing nonregular chosen Kan model the actual selected
    J at reflexivity differs from the actual method already at a vertex. -/
theorem selected_ne_method : native.eliminate (trivial.reflValue vertex) ≠ native.method.apply vertex := by
  intro same
  have fixed := congrArg (fun map => map.apply vertex) relabel_method
  exact relabel_j_ne (((congrArg relabel.value.apply same).trans fixed).trans same.symm)

/-- A strict common output cube cannot have both of these observed
    reads. The preceding cylinder still provides the true computation line. -/
theorem no_strict_common : ¬ ∃ value : native.total.At 0,
    value = native.eliminate (trivial.reflValue vertex) ∧ value = native.method.apply vertex := by
  rintro ⟨value, fromJ, fromMethod⟩
  exact selected_ne_method (fromJ.symm.trans fromMethod)

def namedCylinder : Map (intervalBase terminal.{0}) native.total := cylinder native

theorem namedCylinder_distinct : (intervalEnd terminal.{0} false).thenMap namedCylinder ≠
    (intervalEnd terminal.{0} true).thenMap namedCylinder := by
  intro same
  have ends := (cylinder_lower native).symm.trans (same.trans (cylinder_upper native))
  exact selected_ne_method (congrArg (fun map => map.apply vertex) ends)

end Counterexample
end
end NatCubical.Glue.Sections.SignatureNativeBetaCornerCylinder
