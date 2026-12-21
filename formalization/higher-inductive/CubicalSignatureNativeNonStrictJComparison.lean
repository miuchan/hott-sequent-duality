import CubicalSignatureNativeBasedJStrictNaturalityObstruction
import CubicalSignatureNativeBasedJAllFillers
import CubicalSignatureNativeRelativeSectionCubes

namespace NatCubical.Glue.Sections.SignatureNativeNonStrictJComparison

open SignatureIdentityCompiler (Context)
open BasedIdentity (PointedFamily PointedMap Motive)
open BasedIdentity.UnderlyingMotiveMap (Comparison)
open BasedIdentity.AllMotiveFillers (Fillers argument chosen chosen_argument move move_argument upper upper_over chosen_upper move_upper)
open SignatureNativeBasedJStrictNaturalityObstruction (motive relabel relabel_method relabel_j_ne)
open SignatureNativeRelativeSectionCubes (join join_end evaluate evaluate_end)
open FreeCircleInterpretation (terminal)

noncomputable section

private def identityPointed {A : Presheaf.{0}} (family : PointedFamily.{0,0} A) :
    PointedMap family family (Map.identityMap A) := ⟨FamilyMap.identityFamily family.over, fun _ => rfl⟩

private theorem based_identity {A : Presheaf.{0}} (family : PointedFamily.{0,0} A) :
    (identityPointed family).basedMap = Map.identityMap family.based :=
  Map.equal_of_apply_eq fun _ => PointedFamily.Based.equal rfl rfl

private def dataOf {A : Presheaf.{0}} {family : PointedFamily.{0,0} A} (_ : Motive.{0,0,0} family) := family
private abbrev data := dataOf motive
private abbrev base := identityPointed data

private def relabelAt : FamilyMap motive.over motive.over base.basedMap :=
  (based_identity data).symm ▸ relabel

private theorem relabelAt_reads : relabelAt.value = relabel.value := by
  have unchanged {A B : Presheaf.{0}} {p q : Map A B} {first next : Map B B} (same : first = next)
      (map : FamilyMap p q first) : (show FamilyMap p q next from same ▸ map).value = map.value := by
    cases same
    rfl
  exact unchanged (based_identity data).symm relabel

private def comparison : Comparison base motive motive where
  values := relabelAt
  method point := (congrArg (fun map => map.apply (motive.method.apply point)) relabelAt_reads).trans
    (congrArg (fun map => map.apply point) relabel_method)

private abbrev transported := (chosen motive).thenMap (move comparison)

private theorem transported_reads : transported.thenMap (argument motive) = Map.identityMap data.based :=
  (congrArg (chosen motive).thenMap (move_argument comparison)).trans
    ((congrArg (fun edge => edge.thenMap base.basedMap) (chosen_argument motive)).trans (based_identity data))

/-- Both choices in the actual counterexample are connected while their
    original based argument, cap and full contraction line remain fixed. -/
def wholeComparison : RelativeMapHomotopy (Map.identityMap data.based) (argument motive) :=
  join (BasedIdentity.AllMotiveFillers.uniform motive) _ transported (chosen motive) transported_reads (chosen_argument motive)

/-- The two unequal original `J` values of the involution comparison
    are the endpoints of an actual relative homotopy. -/
def comparisonOfJ : RelativeMapHomotopy (Map.identityMap data.based) motive.over :=
  evaluate (Map.identityMap data.based) wholeComparison (upper motive) (Map.identityMap data.based) (upper_over motive)

theorem comparisonOfJ_end (side : Bool) : (comparisonOfJ.atEnd side).value =
    if side then motive.eliminateMap else motive.eliminateMap.thenMap relabel.value := by
  refine (evaluate_end (Map.identityMap data.based) wholeComparison (upper motive) (Map.identityMap data.based)
    (upper_over motive) side).trans ?_
  have ends := join_end (BasedIdentity.AllMotiveFillers.uniform motive) (Map.identityMap data.based)
    transported (chosen motive) transported_reads (chosen_argument motive) side
  cases side with
  | false =>
    refine (congrArg (fun map => map.thenMap (upper motive)) ends).trans ?_
    exact (congrArg (chosen motive).thenMap (move_upper comparison)).trans
      ((congrArg (fun map => map.thenMap comparison.values.value) (chosen_upper motive)).trans
        (congrArg motive.eliminateMap.thenMap relabelAt_reads))
  | true => exact (congrArg (fun map => map.thenMap (upper motive)) ends).trans (chosen_upper motive)

theorem comparisonOfJ_nonconstant : (comparisonOfJ.atEnd false).value ≠ (comparisonOfJ.atEnd true).value := by
  intro same
  have equal : motive.eliminateMap.thenMap relabel.value = motive.eliminateMap :=
    (comparisonOfJ_end false).symm.trans (same.trans (comparisonOfJ_end true))
  exact relabel_j_ne (congrArg (fun map => map.apply (data.reflValue (d := 0) PUnit.unit)) equal)

end
end NatCubical.Glue.Sections.SignatureNativeNonStrictJComparison
