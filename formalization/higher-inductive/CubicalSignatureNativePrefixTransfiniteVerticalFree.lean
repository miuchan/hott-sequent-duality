import CubicalSignatureNativePrefixRecursiveBeforeColimit
import CubicalSignatureNativePrefixRawVerticalOperators

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower.Directed
open SignatureNativePrefixVerticalPathTower (signature withClocks ClockBoundary)
open SignatureNativePathInputRule (Clock)
open PrincipalMatching (DirectedStages OrdinalShape)

universe u

noncomputable section

variable {A : Context.{u}} {I : DirectedStages.{u}}
  (system : Diagram A I) (Q : Context.{u})

/-- A raw vertical path uses just one carrier cube and the exact fixed
    parameter. Its external clock needs no stage choice. -/
theorem clock_pointwise : (system.cocone.map (withClocks Q)).Pointwise where
  represented {d} point := by
    let total := point.1.val.2
    let parameter := point.1.val.1
    obtain ⟨n, before, reads⟩ := system.chain.represented total
    have over : (system.objects n).project.apply before = A.restrict parameter BoundSides.CubeSub.weaken :=
      (congrArg (fun move => move.apply before) (system.leg n).property).symm.trans
        ((congrArg system.colimit.project.apply reads).trans point.1.property)
    exact ⟨n, (⟨(parameter, before), over⟩, point.2),
      Prod.ext (Subtype.ext (Prod.ext rfl reads)) rfl⟩
  equalized {a b d} first next same := by
    have bases : first.1.val.1 = next.1.val.1 := congrArg (fun point => point.1.val.1) same
    have clocks : first.2 = next.2 := congrArg Prod.snd same
    have total : (system.chain.inclusion a).apply first.1.val.2 =
        (system.chain.inclusion b).apply next.1.val.2 :=
      congrArg (fun point => point.1.val.2) same
    obtain ⟨later, fromA, fromB, together⟩ :=
      (system.chain.inclusion_equal_iff first.1.val.2 next.1.val.2).1 total
    exact ⟨later, fromA, fromB, Prod.ext (Subtype.ext (Prod.ext bases together)) clocks⟩

variable {O : OrdinalShape.{u}} (initial : Object A) (seed : O.Index)
  (noLast : ∀ a, ∃ b, O.before a b)

/-- No independently chosen continuity input is needed for the actual
    first vertical path rule on the transfinite history. -/
def verticalComplete : (history (O := O) (signature A) initial seed).Complete :=
  completion (O := O) (signature A) initial seed noLast
    (clock_pointwise (history (O := O) (signature A) initial seed).before Clock)
    (clock_pointwise (history (O := O) (signature A) initial seed).before ClockBoundary)

/-- The transfinite construction's raw free operator on whole paths,
    with the two original endpoints held fixed. -/
def transfiniteOperator :
    SignatureNativePathInputExactness.Operator (verticalComplete initial seed noLast).algebra.carrier.project :=
  SignatureNativePrefixRawVerticalOperators.operator (verticalComplete initial seed noLast).algebra

variable {seed} (least : ∀ a, O.atOrBefore seed a)
  {target : Algebra (signature A)} (given : Move initial target.carrier)

theorem vertical_free :
    ∃ extension : Move (verticalComplete initial seed noLast).algebra.carrier target.carrier,
      Preserves (signature A) (verticalComplete initial seed noLast).algebra target extension ∧
      (unit least (verticalComplete initial seed noLast)).val.thenMap extension.val = given.val ∧
      ∀ other : Move (verticalComplete initial seed noLast).algebra.carrier target.carrier,
        Preserves (signature A) (verticalComplete initial seed noLast).algebra target other →
        (unit least (verticalComplete initial seed noLast)).val.thenMap other.val = given.val →
        other = extension :=
  let model := verticalComplete initial seed noLast
  ⟨extend least given model, extend_preserves least given model, extend_seed least given model,
    fun other keeps onSeed => extend_unique least given model other keeps onSeed⟩

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal
