import CubicalRawPathAbstractionSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.SigmaPairSubstitution

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open MixedSubstitution (Code)
open PathAbstractionSubstitution (operandRequirement pullSelected)

variable {context next : Presheaf.{0}} {scope : Telescope context count}
variable {domain : Small context} {codomain : Small domain.family.total}
variable {baseRegistry registry : Conversions}

private abbrev rebuiltDomain (head : Derivation context domain) (change : Map next context) := head.rebuild change

private abbrev rebuiltCodomain (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (change : Map next context) := tail.rebuild (rebuiltDomain head change).comparison.map.value

/-- Push the mixed cut into both written pair operands. The new codomain is built
over the actual reindexed domain. -/
def pushed (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (target : Telescope next targetCount) {change : Map next context} (written : Code next scope change)
    (first second : Raw scope) : Raw target :=
  .pair (rebuiltDomain head change).tree (rebuiltCodomain head tail change).tree
    (.substitute target written first) (.substitute target written second)

/-- Successful written checking supplies a selected first member and an actual checked
second member at the dependent formation selected by the first. -/
structure Inputs (registry : Conversions) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (first second : Raw scope) where
  firstRead : SelectedArgument registry head first
  secondRead : SelectedArgument registry (.pull tail firstRead.checked.member.member) second

namespace Inputs

variable {head : Derivation context domain} {tail : Derivation domain.family.total codomain}
variable {first second : Raw scope}

def result (inputs : Inputs baseRegistry head tail first second) : Typed scope :=
  Typed.pair tail inputs.firstRead.checked inputs.secondRead.checked

theorem elaborates (inputs : Inputs baseRegistry head tail first second) :
    Elaborates baseRegistry (.pair head tail first second) inputs.result :=
  .pair head tail inputs.firstRead.read inputs.secondRead.read inputs.firstRead.chosen inputs.secondRead.chosen

theorem of_elaboration {value : Typed scope} (accepted : Elaborates baseRegistry (.pair head tail first second) value) :
    ∃ inputs : Inputs baseRegistry head tail first second, inputs.result = value := by
  cases accepted with
  | pair _ _ firstRead secondRead firstFits secondFits => exact ⟨⟨⟨_, _, firstRead, firstFits⟩, ⟨_, _, secondRead, secondFits⟩⟩, rfl⟩

abbrev localFirst (inputs : Inputs baseRegistry head tail first second) (change : Map next context) :=
  inputs.firstRead.checked.member.rebuilt head change

theorem localFirst_compares (inputs : Inputs baseRegistry head tail first second) (change : Map next context) :
    Section.Compares (rebuiltDomain head change).comparison inputs.firstRead.checked.member (inputs.localFirst change) :=
  Section.recover_compares (rebuiltDomain head change).comparison inputs.firstRead.checked.member

/-- Use the selected target first section to instantiate the rebuilt dependent codomain. -/
def secondFormation (inputs : Inputs baseRegistry head tail first second) (change : Map next context) :=
  Derivation.pull (rebuiltCodomain head tail change).tree (inputs.localFirst change).member

def secondComparison (inputs : Inputs baseRegistry head tail first second) (change : Map next context) :=
  selectedBody (rebuiltDomain head change).comparison (rebuiltCodomain head tail change).comparison
    inputs.firstRead.checked.member (inputs.localFirst change) (inputs.localFirst_compares change)

abbrev localSecond (inputs : Inputs baseRegistry head tail first second) (change : Map next context) :=
  Section.recover (inputs.secondComparison change) (inputs.secondRead.checked.member.along change)

def localPairFormation (head : Derivation context domain) (tail : Derivation domain.family.total codomain) (change : Map next context) :=
  Derivation.sigma (rebuiltDomain head change).tree (rebuiltCodomain head tail change).tree

theorem localPairFormation_rebuild (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (change : Map next context) : localPairFormation head tail change = ((Derivation.sigma head tail).rebuild change).tree := rfl

def comparison (head : Derivation context domain) (tail : Derivation domain.family.total codomain) (change : Map next context) :=
  (rebuiltDomain head change).comparison.sigma (rebuiltCodomain head tail change).comparison

theorem comparison_reads (inputs : Inputs baseRegistry head tail first second) (change : Map next context) :
    Section.Compares (comparison head tail change) inputs.result.checked.member
      (pairTerm (inputs.localFirst change) (inputs.localSecond change)) :=
  sigma_substitute_pair (rebuiltDomain head change).comparison (rebuiltCodomain head tail change).comparison
    inputs.firstRead.checked.member (inputs.localFirst change) inputs.secondRead.checked.member (inputs.localSecond change)
    (inputs.localFirst_compares change) (Section.recover_compares (inputs.secondComparison change) inputs.secondRead.checked.member)

inductive OperandSlot where
  | first
  | second

inductive QuerySlot where
  | operand (position : OperandSlot)
  | restore

def operandRequests (inputs : Inputs baseRegistry head tail first second) (change : Map next context) :
    OperandSlot → ConversionRequirement
  | .first => operandRequirement inputs.firstRead (rebuiltDomain head change).comparison (rebuiltDomain head change).tree
  | .second => operandRequirement inputs.secondRead (inputs.secondComparison change) (inputs.secondFormation change)

def requests (inputs : Inputs baseRegistry head tail first second) (change : Map next context) : QuerySlot → ConversionRequirement
  | .operand position => inputs.operandRequests change position
  | .restore => ⟨⟨next, _, inputs.result.type.reindex change,
      localPairFormation head tail change, .pull inputs.result.checked.derivation.formation change⟩, (comparison head tail change).iso⟩

/-- Recheck the written first operand and form the second lookup at the fibre selected
by its exact checked member. No separately rechecked operands are required. -/
theorem recheck_pushed (inputs : Inputs baseRegistry head tail first second) (target : Telescope next targetCount)
    {change : Map next context} (written : Code next scope change) (keeps : baseRegistry.Extends registry)
    (firstOffer : registry.readKey (inputs.operandRequests change .first).key = some (inputs.operandRequests change .first).answer)
    (secondOffer : registry.readKey (inputs.operandRequests change .second).key = some (inputs.operandRequests change .second).answer) :
    ∃ checked : TypedAt target ((rebuiltDomain head change).value.sigma (rebuiltCodomain head tail change).value),
      Elaborates registry (pushed head tail target written first second) ⟨_, checked⟩ ∧
      checked.derivation.formation = localPairFormation head tail change ∧
      Section.Compares (comparison head tail change) inputs.result.checked.member checked.member := by
  let headHere := (rebuiltDomain head change).tree
  let tailHere := (rebuiltCodomain head tail change).tree
  let firstChecked := pullSelected inputs.firstRead target written (rebuiltDomain head change).comparison headHere keeps firstOffer
  let secondChecked := pullSelected inputs.secondRead target written (inputs.secondComparison change) (inputs.secondFormation change)
    keeps secondOffer
  have firstFormation : firstChecked.checked.derivation.formation = headHere := by
    obtain ⟨_, _, shape⟩ := (firstChecked.inferred.coerceTo_exact registry headHere firstChecked.checked).mp firstChecked.chosen
    exact congrArg (fun checked : TypedAt target (rebuiltDomain head change).value => checked.derivation.formation) shape
  exact ⟨_, .pair headHere tailHere firstChecked.read secondChecked.read firstChecked.chosen secondChecked.chosen,
    congrArg (fun formed => Derivation.sigma formed tailHere) firstFormation, inputs.comparison_reads change⟩

/-- With the actual restoration offer, the outer cut and the newly checked written
pair have the same full observed member and formation. -/
theorem recheck_routes (inputs : Inputs baseRegistry head tail first second) (target : Telescope next targetCount)
    {change : Map next context} (written : Code next scope change) (keeps : baseRegistry.Extends registry)
    (offers : ConversionRequirement.Satisfied (inputs.requests change) registry) :
    ∃ outside inside, Elaborates registry (.substitute target written (.pair head tail first second)) outside ∧
      Elaborates registry (.ascribe (.pull inputs.result.checked.derivation.formation change)
        (pushed head tail target written first second)) inside ∧ outside.inferredMember = inside.inferredMember := by
  obtain ⟨checked, read, formed, compared⟩ := inputs.recheck_pushed target written keeps
    (offers (.operand .first)) (offers (.operand .second))
  let moved : Typed target := ⟨_, checked⟩
  let iso := (comparison head tail change).iso
  let original := Derivation.pull inputs.result.checked.derivation.formation change
  let selected : TypedAt target (inputs.result.type.reindex change) :=
    ⟨convert iso checked.member, .convert original iso checked.derivation⟩
  have selectedOffer : registry.query checked.derivation.formation original = some iso := by
    rw [formed]
    exact offers .restore
  have restored : moved.coerceTo registry original = some selected :=
    (moved.coerceTo_exact registry original selected).mpr ⟨iso, selectedOffer, rfl⟩
  refine ⟨_, _, .substitute target written (inputs.elaborates.extendConversionRegistry keeps), .ascribe original read restored, ?_⟩
  exact congrArg (fun value => InferredMember.mk _ value original) (CutFreeJudgement.convert_to_pull _ compared).symm

/-- Install the finite collection of transported offers while keeping every successful
old answer. The actual raw checker compares the two substituted terms. -/
theorem install_replay (inputs : Inputs baseRegistry head tail first second) (target : Telescope next targetCount)
    {change : Map next context} (written : Code next scope change)
    (coherent : ConversionRequirement.Coherent (inputs.requests change))
    (prior : ConversionRequirement.OldAnswersAgree (inputs.requests change) baseRegistry) :
    let registry := ConversionRequirement.install (inputs.requests change) baseRegistry
    ∃ outside inside, (.substitute target written (.pair head tail first second) : Raw target).infer registry = some outside ∧
      (Raw.ascribe (.pull inputs.result.checked.derivation.formation change)
        (pushed head tail target written first second)).infer registry = some inside ∧ outside.inferredMember = inside.inferredMember := by
  have keeps := ConversionRequirement.install_extends_of_agree _ baseRegistry coherent prior
  have offers := ConversionRequirement.install_satisfies _ baseRegistry coherent
  obtain ⟨outside, inside, outsideRead, insideRead, same⟩ := inputs.recheck_routes target written keeps offers
  exact ⟨outside, inside, (Raw.infer_iff _ _ _).mpr outsideRead, (Raw.infer_iff _ _ _).mpr insideRead, same⟩

end Inputs

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.SigmaPairSubstitution
