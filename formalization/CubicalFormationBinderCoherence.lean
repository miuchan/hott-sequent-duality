import CubicalFormationComparisonCoherence
import CubicalPresheafPiBaseChangeCoherence

namespace NatCubical.Glue.Sections.FormationCompiler.Comparison

open ScheduledRussellProducts (Small)

/-- Cancel the earlier Cartesian family comparison after comparing
actual projected members and their common intermediate parameter. -/
theorem totalMap_unique {old middle new : Presheaf.{0}}
    {oldType : Small old} {middleType : Small middle} {newType : Small new}
    {outer : Map middle old} {change : Map new middle}
    (before : Comparison middleType oldType outer) (first next : Comparison newType middleType change)
    (same : first.map.value.thenMap before.map.value = next.map.value.thenMap before.map.value) :
    first.map.value = next.map.value := by
  apply Map.equal_of_apply_eq
  intro d value
  exact before.lift.ext ((first.map.over value).trans (next.map.over value).symm)
    (congrArg (fun total : Map newType.family.total oldType.family.total => total.apply value) same)

theorem equal_of_totalMap {old new : Presheaf.{0}} {oldType : Small old} {newType : Small new}
    {change : Map new old} {first next : Comparison newType oldType change}
    (same : first.map.value = next.map.value) : first = next := by
  have equal : first.map = next.map := FamilyMap.equal_of_value_eq fun value =>
    congrArg (fun total : Map newType.family.total oldType.family.total => total.apply value) same
  cases first with
  | mk firstMap firstLift firstPreserves =>
    cases next with
    | mk nextMap nextLift nextPreserves =>
      change firstMap = nextMap at equal
      subst nextMap
      cases firstLift.proofs_unique nextLift
      rfl

private theorem familyMap_heq {U V X Y : Presheaf.{0}}
    {source : Map U X} {target : Map V Y} {firstBase nextBase : Map X Y}
    (first : FamilyMap source target firstBase) (next : FamilyMap source target nextBase)
    (base : firstBase = nextBase) (members : first.value = next.value) : HEq first next := by
  subst nextBase
  exact heq_of_eq (FamilyMap.equal_of_value_eq fun point => congrArg (fun total : Map U V => total.apply point) members)

private theorem productMap_respects_inputs {U V A B X Y : Presheaf.{0}}
    {firstDomain : Map A X} {nextDomain : Map B Y} {firstBody : Map U A} {nextBody : Map V B}
    {change : Map X Y}
    (first next : FamilyMap firstDomain nextDomain change)
    (firstTail : FamilyMap firstBody nextBody first.value) (nextTail : FamilyMap firstBody nextBody next.value)
    (firstLift : first.Lift) (nextLift : next.Lift)
    (heads : first = next) (tails : HEq firstTail nextTail) :
    DependentProduct.productMap first firstTail firstLift = DependentProduct.productMap next nextTail nextLift := by
  subst next
  cases eq_of_heq tails
  rw [firstLift.proofs_unique nextLift]

section BinderSquares

variable {old middle new : Presheaf.{0}} {outer : Map middle old} {change : Map new middle}
variable {domain : Small old} {body : Small domain.family.total}
variable {earlierDomain : Small middle} {earlierBody : Small earlierDomain.family.total}
variable {laterDomain : Small new} {laterBody : Small laterDomain.family.total}
variable (headBefore : Comparison earlierDomain domain outer)
variable (tailBefore : Comparison earlierBody body headBefore.map.value)
variable (headAfter : Comparison laterDomain earlierDomain change)
variable (tailAfter : Comparison laterBody earlierBody headAfter.map.value)
variable (headDirect : Comparison laterDomain domain (change.thenMap outer))
variable (tailDirect : Comparison laterBody body headDirect.map.value)

/-- The product map square follows from the component incidence
maps over the actual domain and actual dependent codomain. -/
theorem pi_totalMap_then
    (heads : headAfter.map.value.thenMap headBefore.map.value = headDirect.map.value)
    (tails : tailAfter.map.value.thenMap tailBefore.map.value = tailDirect.map.value) :
    (headAfter.pi tailAfter).map.value.thenMap (headBefore.pi tailBefore).map.value =
      (headDirect.pi tailDirect).map.value := by
  let headComposite := headAfter.map.thenFamily headBefore.map
  let tailComposite := tailAfter.map.thenFamily tailBefore.map
  let liftComposite := headAfter.lift.thenLift headBefore.lift
  have headEq : headComposite = headDirect.map := FamilyMap.equal_of_value_eq fun value =>
    congrArg (fun total : Map laterDomain.family.total domain.family.total => total.apply value) heads
  have tailEq : HEq tailComposite tailDirect.map := familyMap_heq tailComposite tailDirect.map heads tails
  have functorial := DependentProduct.productMap_then headAfter.map tailAfter.map headBefore.map tailBefore.map
    headAfter.lift headBefore.lift liftComposite
  have direct := productMap_respects_inputs headComposite headDirect.map tailComposite tailDirect.map
    liftComposite headDirect.lift headEq tailEq
  exact congrArg FamilyMap.value (functorial.symm.trans direct)

/-- The total sum map sends the nested codomain member through the
actual codomain square, then packs its two dependent coordinates. -/
theorem sigma_totalMap_then
    (tails : tailAfter.map.value.thenMap tailBefore.map.value = tailDirect.map.value) :
    (headAfter.sigma tailAfter).map.value.thenMap (headBefore.sigma tailBefore).map.value =
      (headDirect.sigma tailDirect).map.value := by
  apply Map.equal_of_apply_eq
  intro d value
  let unpacked : laterBody.family.total.At d := ⟨⟨value.1, value.2.1⟩, value.2.2⟩
  let pack (point : body.family.total.At d) : (domain.sigma body).family.total.At d :=
    ⟨point.1.1, ⟨point.1.2, point.2⟩⟩
  exact congrArg pack (congrArg (fun total : Map laterBody.family.total body.family.total => total.apply unpacked) tails)

end BinderSquares

end NatCubical.Glue.Sections.FormationCompiler.Comparison

namespace NatCubical.Glue.Sections.FormationCompiler.Derivation

open ScheduledRussellProducts (Small)
open ReflectedTelescope.DependentPiSigma (Section application selectedBody pi_substitute_apply
  sigmaFirst sigmaSecond sigma_substitute_first sigma_substitute_second)

section RebuiltBinders

variable {old middle new : Presheaf.{0}} {domain : Small old} {body : Small domain.family.total}
variable (head : Derivation old domain) (tail : Derivation _ body)
variable (outer : Map middle old) (change : Map new middle)

/-- Assemble the two independently rebuilt dependent comparisons, or
rebuild the whole product. Both give the same native comparison. -/
theorem rebuildAlong_pi :
    (head.rebuildAlong outer change).pi (head.rebuildCodomainAlong tail outer change) =
      (.pi head tail : Derivation old (domain.pi body)).rebuildAlong outer change := by
  let form := Derivation.pi head tail
  let before := (form.rebuild outer).comparison
  let direct := (form.rebuild (change.thenMap outer)).comparison
  apply Comparison.equal_of_totalMap
  apply Comparison.totalMap_unique before
  have square : (head.rebuildAlong outer change |>.pi (head.rebuildCodomainAlong tail outer change)).map.value.thenMap
      before.map.value = direct.map.value := by
    exact Comparison.pi_totalMap_then (head.rebuild outer).comparison (head.rebuildCodomain tail outer).comparison
      (head.rebuildAlong outer change) (head.rebuildCodomainAlong tail outer change)
      (head.rebuild (change.thenMap outer)).comparison (head.rebuildCodomain tail (change.thenMap outer)).comparison
      (Comparison.compareAlong_totalMap (head.rebuild outer).comparison (head.rebuild (change.thenMap outer)).comparison)
      (head.rebuildCodomainAlong_totalMap tail outer change)
  exact square.trans (Comparison.compareAlong_totalMap before direct).symm

/-- The corresponding sum comparison is also literal, including the
map on the second coordinate over the actual rebuilt first member. -/
theorem rebuildAlong_sigma :
    (head.rebuildAlong outer change).sigma (head.rebuildCodomainAlong tail outer change) =
      (.sigma head tail : Derivation old (domain.sigma body)).rebuildAlong outer change := by
  let form := Derivation.sigma head tail
  let before := (form.rebuild outer).comparison
  let direct := (form.rebuild (change.thenMap outer)).comparison
  apply Comparison.equal_of_totalMap
  apply Comparison.totalMap_unique before
  have square : (head.rebuildAlong outer change |>.sigma (head.rebuildCodomainAlong tail outer change)).map.value.thenMap
      before.map.value = direct.map.value := by
    exact Comparison.sigma_totalMap_then (head.rebuild outer).comparison (head.rebuildCodomain tail outer).comparison
      (head.rebuildAlong outer change) (head.rebuildCodomainAlong tail outer change)
      (head.rebuild (change.thenMap outer)).comparison (head.rebuildCodomain tail (change.thenMap outer)).comparison
      (head.rebuildCodomainAlong_totalMap tail outer change)
  exact square.trans (Comparison.compareAlong_totalMap before direct).symm

theorem rebuildAlong_pi_sections (member : Section (domain.pi body)) :
    Section.Compares ((head.rebuildAlong outer change).pi (head.rebuildCodomainAlong tail outer change))
      (member.rebuilt (.pi head tail) outer) (member.rebuilt (.pi head tail) (change.thenMap outer)) := by
  rw [rebuildAlong_pi]
  exact (Derivation.pi head tail).rebuildAlong_sections outer change member

theorem rebuildAlong_sigma_sections (member : Section (domain.sigma body)) :
    Section.Compares ((head.rebuildAlong outer change).sigma (head.rebuildCodomainAlong tail outer change))
      (member.rebuilt (.sigma head tail) outer) (member.rebuilt (.sigma head tail) (change.thenMap outer)) := by
  rw [rebuildAlong_sigma]
  exact (Derivation.sigma head tail).rebuildAlong_sections outer change member

/-- Apply the compared product sections to the actual rebuilt
argument. Its value selects the codomain fibre on each side. -/
theorem rebuildAlong_pi_application (function : Section (domain.pi body)) (argument : Section domain) :
    let earlierFn := function.rebuilt (.pi head tail) outer
    let laterFn := function.rebuilt (.pi head tail) (change.thenMap outer)
    let earlierArg := argument.rebuilt head outer
    let laterArg := argument.rebuilt head (change.thenMap outer)
    let selection := selectedBody (head.rebuildAlong outer change) (head.rebuildCodomainAlong tail outer change)
      earlierArg laterArg (head.rebuildAlong_sections outer change argument)
    Section.Compares selection (application earlierFn earlierArg) (application laterFn laterArg) :=
  pi_substitute_apply (head.rebuildAlong outer change) (head.rebuildCodomainAlong tail outer change)
    (function.rebuilt (.pi head tail) outer) (function.rebuilt (.pi head tail) (change.thenMap outer))
    (argument.rebuilt head outer) (argument.rebuilt head (change.thenMap outer))
    (head.rebuildAlong_pi_sections tail outer change function) (head.rebuildAlong_sections outer change argument)

theorem rebuildAlong_sigma_first (pair : Section (domain.sigma body)) :
    Section.Compares (head.rebuildAlong outer change) (sigmaFirst (pair.rebuilt (.sigma head tail) outer))
      (sigmaFirst (pair.rebuilt (.sigma head tail) (change.thenMap outer))) :=
  sigma_substitute_first (head.rebuildAlong outer change) (head.rebuildCodomainAlong tail outer change)
    (pair.rebuilt (.sigma head tail) outer) (pair.rebuilt (.sigma head tail) (change.thenMap outer))
    (head.rebuildAlong_sigma_sections tail outer change pair)

/-- The second projection compares in the fibre over the actual
first projection, with its dependent index furnished by the rule. -/
theorem rebuildAlong_sigma_second (pair : Section (domain.sigma body)) :
    let earlier := pair.rebuilt (.sigma head tail) outer
    let later := pair.rebuilt (.sigma head tail) (change.thenMap outer)
    let selection := selectedBody (head.rebuildAlong outer change) (head.rebuildCodomainAlong tail outer change)
      (sigmaFirst earlier) (sigmaFirst later) (head.rebuildAlong_sigma_first tail outer change pair)
    Section.Compares selection (sigmaSecond earlier) (sigmaSecond later) :=
  sigma_substitute_second (head.rebuildAlong outer change) (head.rebuildCodomainAlong tail outer change)
    (pair.rebuilt (.sigma head tail) outer) (pair.rebuilt (.sigma head tail) (change.thenMap outer))
    (head.rebuildAlong_sigma_sections tail outer change pair)

end RebuiltBinders

end NatCubical.Glue.Sections.FormationCompiler.Derivation
