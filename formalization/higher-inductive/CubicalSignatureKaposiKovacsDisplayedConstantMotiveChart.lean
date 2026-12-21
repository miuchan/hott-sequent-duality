import CubicalSignatureKaposiKovacsDisplayedDerivedJ
import CubicalSignatureKaposiKovacsDisplayedRecursiveArgumentGeometry

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedJ

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {codeSource pointSource methodSource : RawTerm} {index : Nat}
  (domain : CheckedCode host over codeSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)
  (result : CheckedCode host over (.variable index))
  (method : LiftedMember over result.code result.witness host methodSource)
  (reading : Native domain point result method)

private abbrev liftToDecoded :=
  ((ambient result.code).family.reindexLift over).thenLift (Russell.decoded.reindexLift result.code.name)

private abbrev parameter := jointParameter domain point result method reading
private abbrev ordinary := jointNativeMember domain point result method reading

/-- The joint context remembers the actual ordinary motive value as
an element of the result type in the displayed prefix. -/
def jointChart : Map (joint domain point result method reading) (relativeAmbient over result.code).family.total :=
  liftMap (liftToDecoded result) (parameter domain point result method reading) (ordinary domain point result method reading)
    (fun entry => congrArg (fun map => map.apply entry) (jointNativeMember_over domain point result method reading))

theorem joint_chart_at :
    (jointChart domain point result method reading).thenMap (relativeAmbient over result.code).family.projection =
      parameter domain point result method reading :=
  Map.equal_of_apply_eq fun entry => (liftToDecoded result).lift_parameter
    ((parameter domain point result method reading).apply entry)
    ((ordinary domain point result method reading).apply entry)
    (congrArg (fun map => map.apply entry) (jointNativeMember_over domain point result method reading))

theorem joint_chart_reads :
    (jointChart domain point result method reading).thenMap (readRelativeMember over result.code) =
      ordinary domain point result method reading :=
  Map.equal_of_apply_eq fun entry => (liftToDecoded result).lift_value
    ((parameter domain point result method reading).apply entry)
    ((ordinary domain point result method reading).apply entry)
    (congrArg (fun map => map.apply entry) (jointNativeMember_over domain point result method reading))

/-- The computation predicate is the strict pullback of the original
result predicate. This compares its carrier and chosen composition. -/
theorem joint_chart_family :
    (relativePredicate over result.code result.witness).reindex (jointChart domain point result method reading) =
      motivePredicate domain point result method reading := by
  let chart := jointChart domain point result method reading
  let prior := (relativeAmbient over result.code).family.projection
  let originals := readRelativeMember over result.code
  have exactCode :=
    (result.witness.apply_substitute chart prior originals (readRelativeMember_parameter over result.code)).symm.trans
      (predicate_agreement result.witness result.witness (chart.thenMap prior) (parameter domain point result method reading)
        (chart.thenMap originals) (ordinary domain point result method reading)
        (congrArg (PredicateAt.ofWitness result.witness) (joint_chart_at domain point result method reading))
        (joint_chart_reads domain point result method reading)
        (congrArg chart.thenMap (readRelativeMember_parameter over result.code))
        (jointNativeMember_over domain point result method reading))
  exact ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose _ chart).trans
    (congrArg Russell.decodeFibrant exactCode)

/-- The map of the chosen predicates on the joint context. -/
abbrev jointDisplayedChart :=
  (relativePredicate over result.code result.witness).family.realizedMap
    (jointChart domain point result method reading)
    (congrArg Fibrant.family (joint_chart_family domain point result method reading))

theorem joint_chart_method :
    (atReflexivity domain point result method reading).thenMap (jointChart domain point result method reading) =
      memberInPrefix over result.code method.member := by
  apply Map.equal_of_apply_eq
  intro d entry
  let reflected := (atReflexivity domain point result method reading).apply entry
  apply (liftToDecoded result).ext
  · exact (congrArg (fun map => map.apply reflected) (joint_chart_at domain point result method reading)).trans
      (memberInPrefix_parameter over result.code method.member entry).symm
  · exact (congrArg (fun map => map.apply reflected) (joint_chart_reads domain point result method reading)).trans
      (congrArg (fun map => map.apply entry) (motive_method_native_member domain point result method reading))

/-- At the upper signed face, the projected method is exactly the
lift of the checked source member. -/
theorem joint_displayed_chart_method :
    (methodWitness domain point result method reading).thenMap (jointDisplayedChart domain point result method reading).value =
      method.lift := by
  apply Map.equal_of_apply_eq
  intro d entry
  let value := (methodWitness domain point result method reading).apply entry
  let display := jointDisplayedChart domain point result method reading
  have selected := congrArg (fun map => map.apply entry) (methodWitness_projects domain point result method reading)
  have site := (display.over value).trans ((congrArg (jointChart domain point result method reading).apply selected).trans
    ((congrArg (fun map => map.apply entry) (joint_chart_method domain point result method reading)).trans
      (congrArg (fun map => map.apply entry) method.projects).symm))
  have payload := (relativePredicate over result.code result.witness).family.realizedMap_value
    (jointChart domain point result method reading)
    (congrArg Fibrant.family (joint_chart_family domain point result method reading)) value
  exact Sigma.ext site (payload.trans (methodWitness_payload domain point result method reading entry))

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedJ
