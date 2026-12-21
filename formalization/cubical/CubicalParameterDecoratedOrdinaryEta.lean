import CubicalParameterIdentityComparison
import CubicalParameterDecoratedOrdinary

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)

section FreshApplication

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {domain : Small context} {bodyType : Small domain.family.total}

private abbrev projection (domain : Small context) := domain.family.projection

private abbrev domainComparison (domain : Small context) :=
  Comparison.canonical domain (projection domain)

private abbrev bodyComparison (domain : Small context) (bodyType : Small domain.family.total) :=
  Comparison.canonical bodyType (domainComparison domain).map.value

private abbrev fresh (scope : Telescope context count) (domain : Small context) :
    Section (domain.reindex (projection domain)) :=
  variableSection (.term scope domain) (0 : Fin (count + 1))

private theorem fresh_projects (scope : Telescope context count) (domain : Small context)
    (site : domain.family.total.At d) :
    (domainComparison domain).map.value.apply ((fresh scope domain).member.apply site) = site :=
  (domainComparison domain).lift.lift_value site site rfl

private theorem fresh_map (scope : Telescope context count) (domain : Small context) :
    (fresh scope domain).member.thenMap (domainComparison domain).map.value =
      Map.identityMap domain.family.total :=
  Map.equal_of_apply_eq fun site => fresh_projects scope domain site

private abbrev localBody (domain : Small context) (bodyType : Small domain.family.total) :=
  bodyType.reindex (domainComparison domain).map.value

private abbrev selectedLocalBody (scope : Telescope context count)
    (domain : Small context) (bodyType : Small domain.family.total) :=
  (localBody domain bodyType).reindex (fresh scope domain).member

private def combinedBodyComparison (scope : Telescope context count)
    (domain : Small context) (bodyType : Small domain.family.total) :
    Comparison (selectedLocalBody scope domain bodyType) bodyType
      ((fresh scope domain).member.thenMap (domainComparison domain).map.value) :=
  let first := Comparison.canonical (localBody domain bodyType) (fresh scope domain).member
  let second := bodyComparison domain bodyType
  ⟨first.map.thenFamily second.map, first.lift.thenLift second.lift,
    FamilyMap.Preserves.thenFamily first.preserves second.preserves⟩

private def chosenBodyComparison (scope : Telescope context count)
    (domain : Small context) (bodyType : Small domain.family.total) :
    Comparison (selectedLocalBody scope domain bodyType) bodyType (Map.identityMap domain.family.total) :=
  fresh_map scope domain ▸ combinedBodyComparison scope domain bodyType

private theorem projection_transport {X Y : Presheaf.{0}} {A : Small X} {B : Small Y}
    {first next : Map X Y} (same : first = next) (cmp : Comparison A B first)
    (value : A.family.total.At d) :
    (same ▸ cmp : Comparison A B next).map.value.apply value = cmp.map.value.apply value := by
  subst next
  rfl

private theorem chosenBody_projects (scope : Telescope context count)
    (domain : Small context) (bodyType : Small domain.family.total)
    (value : (selectedLocalBody scope domain bodyType).family.total.At d) :
    (chosenBodyComparison scope domain bodyType).map.value.apply value =
      (bodyComparison domain bodyType).map.value.apply
        (((localBody domain bodyType).family.reindexFamilyMap (fresh scope domain).member).value.apply value) :=
  projection_transport (fresh_map scope domain) (combinedBodyComparison scope domain bodyType) value

private abbrev weakened {function : Section (domain.pi bodyType)}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (term : ParameterDecorated scope function) :=
  let cmp := (domainComparison domain).pi (bodyComparison domain bodyType)
  let expected := Derivation.pi (.pull head (projection domain)) (.pull tail (domainComparison domain).map.value)
  ParameterDecorated.convert expected (CutFreeJudgement.reverseIso cmp.iso)
    (term.pull (.term scope domain) (projection domain))

private theorem actualFreshApplication_projects (scope : Telescope context count)
    (function : Section (domain.pi bodyType)) :
    let domainCmp := domainComparison domain
    let bodyCmp := bodyComparison domain bodyType
    let localFn := CutFreeJudgement.localize (domainCmp.pi bodyCmp) function
    Section.Compares (chosenBodyComparison scope domain bodyType) (openBody function)
      (application localFn (fresh scope domain)) := by
  intro domainCmp bodyCmp localFn d site
  let argument := fresh scope domain
  rw [chosenBody_projects]
  have recovered := Section.recover_value (Comparison.canonical (localBody domain bodyType) argument.member)
    ((openBody localFn).along argument.member) site
  refine (congrArg bodyCmp.map.value.apply recovered).trans ?_
  let newFunction := localFn.member.apply site
  let newArgument := argument.member.apply site
  let oldFunction := function.member.apply ((projection domain).apply site)
  have fitNew : (domain.reindex (projection domain)).family.projection.apply newArgument = newFunction.1 :=
    (argument.indexed site).trans (localFn.indexed site).symm
  have fitOld : domain.family.projection.apply site = oldFunction.1 :=
    (function.indexed ((projection domain).apply site)).symm
  have actualNew : (openBody localFn).member.apply newArgument =
      DependentProduct.evaluate newFunction newArgument fitNew :=
    DependentProduct.evaluate_eq (congrArg localFn.member.apply (argument.indexed site)) rfl
      (localFn.indexed ((domain.reindex (projection domain)).family.projection.apply newArgument)).symm fitNew
  have actualOld : (openBody function).member.apply site =
      DependentProduct.evaluate oldFunction site fitOld :=
    DependentProduct.evaluate_eq rfl rfl
      (function.indexed (domain.family.projection.apply site)).symm fitOld
  let mapped := (domainCmp.pi bodyCmp).map.value.apply newFunction
  have actualFit : domain.family.projection.apply (domainCmp.map.value.apply newArgument) = mapped.1 :=
    (domainCmp.map.over _).trans (congrArg (projection domain).apply fitNew)
  have named := CutFreeJudgement.localize_compares (domainCmp.pi bodyCmp) function site
  exact (congrArg bodyCmp.map.value.apply actualNew).trans
    ((DependentProduct.productMap_evaluate domainCmp.map bodyCmp.map domainCmp.lift newFunction newArgument
      fitNew actualFit).trans
      ((DependentProduct.evaluate_eq named (fresh_projects scope domain site) actualFit fitOld).trans actualOld.symm))

/-- Open an actual dependent function by applying its weakened copy to
the newest contextual variable, then compare the selected fibre exactly
with the original codomain. -/
def applyToFresh {function : Section (domain.pi bodyType)}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (term : ParameterDecorated scope function) :
    ParameterDecorated (.term scope domain)
      (DependentPiSigma.convert (chosenBodyComparison scope domain bodyType).identityIso
        (application (CutFreeJudgement.localize ((domainComparison domain).pi (bodyComparison domain bodyType))
          function) (fresh scope domain))) :=
  .convert tail (chosenBodyComparison scope domain bodyType).identityIso
    (.apply (.pull tail (domainComparison domain).map.value) (weakened head tail term)
      (.variable (.term scope domain) (0 : Fin (count + 1))))

theorem applyToFresh_reading {function : Section (domain.pi bodyType)}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (term : ParameterDecorated scope function) :
    (applyToFresh head tail term).inferredMember = ⟨bodyType, openBody function, tail⟩ := by
  have same : DependentPiSigma.convert (chosenBodyComparison scope domain bodyType).identityIso
      (application (CutFreeJudgement.localize ((domainComparison domain).pi (bodyComparison domain bodyType))
        function) (fresh scope domain)) = openBody function := by
    apply section_eq_of_member
    apply Map.equal_of_apply_eq
    intro d site
    exact actualFreshApplication_projects scope function site
  exact congrArg (fun member => InferredMember.mk bodyType member tail) same

/-- Eta with a written lambda whose body is a genuine fresh-variable
application. Both the original member and the Pi formation are kept. -/
def piEta {function : Section (domain.pi bodyType)}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (term : ParameterDecorated scope function) (formed : term.read.formation = .pi head tail) :
    Replacement term :=
  Replacement.ofReading term (.lambda head (applyToFresh head tail term)) (by
    have openExact := applyToFresh_reading head tail term
    have bodyEqual := eq_of_heq ((InferredMember.mk.injEq ..).mp openExact).2.1
    change InferredMember.mk _ (DependentPiSigma.lambda _) (.pi head tail) =
      InferredMember.mk _ function term.read.formation
    rw [formed, bodyEqual]
    exact congrArg (fun member => InferredMember.mk _ member (.pi head tail))
      (section_eq_of_member (pi_eta function)))

end FreshApplication

/-- Eta for a dependent sum uses both actual projections of the input.
The second projection is in the fibre over the actual first section. -/
def sigmaEta {context : Presheaf.{0}} {scope : Telescope context count}
    {domain : Small context} {bodyType : Small domain.family.total} {member : Section (domain.sigma bodyType)}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (term : ParameterDecorated scope member) (formed : term.read.formation = .sigma head tail) :
    Replacement term :=
  Replacement.ofReading term (.pair tail (.first head term) (.second tail term)) (by
    change InferredMember.mk _ (pairTerm (sigmaFirst member) (sigmaSecond member)) (.sigma head tail) =
      InferredMember.mk _ member term.read.formation
    rw [formed]
    exact congrArg (fun value => InferredMember.mk _ value (.sigma head tail)) (section_eq_of_member (sigma_eta member)))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated
