import CubicalRawPathAbstractionSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.PiApplicationSubstitution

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

/-- Push the mixed cut into the actual written function and argument. The two written
formation fields are rebuilt over the new domain. -/
def pushed (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (target : Telescope next targetCount) {change : Map next context} (written : Code next scope change)
    (function argument : Raw scope) : Raw target :=
  .apply (rebuiltDomain head change).tree (rebuiltCodomain head tail change).tree
    (.substitute target written function) (.substitute target written argument)

/-- The actual function and argument selected by a successful written application. -/
structure Inputs (registry : Conversions) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (function argument : Raw scope) where
  functionRead : SelectedArgument registry (.pi head tail) function
  argumentRead : SelectedArgument registry head argument

namespace Inputs

variable {head : Derivation context domain} {tail : Derivation domain.family.total codomain}
variable {function argument : Raw scope}

def result (inputs : Inputs baseRegistry head tail function argument) : Typed scope :=
  Typed.apply tail inputs.functionRead.checked inputs.argumentRead.checked

theorem elaborates (inputs : Inputs baseRegistry head tail function argument) :
    Elaborates baseRegistry (.apply head tail function argument) inputs.result :=
  .apply head tail inputs.functionRead.read inputs.argumentRead.read inputs.functionRead.chosen inputs.argumentRead.chosen

theorem of_elaboration {value : Typed scope} (accepted : Elaborates baseRegistry (.apply head tail function argument) value) :
    ∃ inputs : Inputs baseRegistry head tail function argument, inputs.result = value := by
  cases accepted with
  | apply _ _ fnRead argRead fnFits argFits => exact ⟨⟨⟨_, _, fnRead, fnFits⟩, ⟨_, _, argRead, argFits⟩⟩, rfl⟩

abbrev localFunction (inputs : Inputs baseRegistry head tail function argument) (change : Map next context) :=
  inputs.functionRead.checked.member.rebuilt (.pi head tail) change

abbrev localArgument (inputs : Inputs baseRegistry head tail function argument) (change : Map next context) :=
  inputs.argumentRead.checked.member.rebuilt head change

theorem localArgument_compares (inputs : Inputs baseRegistry head tail function argument) (change : Map next context) :
    Section.Compares (rebuiltDomain head change).comparison inputs.argumentRead.checked.member (inputs.localArgument change) :=
  Section.recover_compares (rebuiltDomain head change).comparison inputs.argumentRead.checked.member

/-- The raw application selects the result formation using the actual checked moved argument. -/
def localFormation (inputs : Inputs baseRegistry head tail function argument) (change : Map next context) :=
  Derivation.pull (rebuiltCodomain head tail change).tree (inputs.localArgument change).member

def comparison (inputs : Inputs baseRegistry head tail function argument) (change : Map next context) :=
  selectedBody (rebuiltDomain head change).comparison (rebuiltCodomain head tail change).comparison
    inputs.argumentRead.checked.member (inputs.localArgument change) (inputs.localArgument_compares change)

theorem comparison_reads (inputs : Inputs baseRegistry head tail function argument) (change : Map next context) :
    Section.Compares (inputs.comparison change) inputs.result.checked.member
      (application (inputs.localFunction change) (inputs.localArgument change)) :=
  pi_substitute_apply (rebuiltDomain head change).comparison (rebuiltCodomain head tail change).comparison
    inputs.functionRead.checked.member (inputs.localFunction change) inputs.argumentRead.checked.member (inputs.localArgument change)
    (Section.recover_compares ((Derivation.pi head tail).rebuild change).comparison inputs.functionRead.checked.member)
    (inputs.localArgument_compares change)

inductive OperandSlot where
  | function
  | argument

inductive QuerySlot where
  | operand (position : OperandSlot)
  | restore

def operandRequests (inputs : Inputs baseRegistry head tail function argument) (change : Map next context) :
    OperandSlot → ConversionRequirement
  | .function => inputs.functionRead.transportRequirement change
  | .argument => inputs.argumentRead.transportRequirement change

def requests (inputs : Inputs baseRegistry head tail function argument) (change : Map next context) : QuerySlot → ConversionRequirement
  | .operand position => inputs.operandRequests change position
  | .restore => ⟨⟨next, _, inputs.result.type.reindex change, inputs.localFormation change,
      .pull inputs.result.checked.derivation.formation change⟩, (inputs.comparison change).iso⟩

/-- Recheck the actual function and argument cuts from the two transported lookup offers.
The result has the literal instantiated rebuilt codomain. -/
theorem recheck_pushed (inputs : Inputs baseRegistry head tail function argument) (target : Telescope next targetCount)
    {change : Map next context} (written : Code next scope change) (keeps : baseRegistry.Extends registry)
    (fnOffer : registry.readKey (inputs.operandRequests change .function).key = some (inputs.operandRequests change .function).answer)
    (argOffer : registry.readKey (inputs.operandRequests change .argument).key = some (inputs.operandRequests change .argument).answer) :
    ∃ checked : TypedAt target ((rebuiltCodomain head tail change).value.reindex (inputs.localArgument change).member),
      Elaborates registry (pushed head tail target written function argument) ⟨_, checked⟩ ∧
      checked.derivation.formation = inputs.localFormation change ∧
      Section.Compares (inputs.comparison change) inputs.result.checked.member checked.member := by
  let headHere := (rebuiltDomain head change).tree
  let tailHere := (rebuiltCodomain head tail change).tree
  let fn := pullSelected inputs.functionRead target written ((Derivation.pi head tail).rebuild change).comparison
    (.pi headHere tailHere) keeps fnOffer
  let arg := pullSelected inputs.argumentRead target written (rebuiltDomain head change).comparison headHere keeps argOffer
  exact ⟨_, .apply headHere tailHere fn.read arg.read fn.chosen arg.chosen, rfl, inputs.comparison_reads change⟩

/-- Both written substitution routes independently recheck at the exact outer-cut
formation using the comparison for the selected dependent result. -/
theorem recheck_routes (inputs : Inputs baseRegistry head tail function argument) (target : Telescope next targetCount)
    {change : Map next context} (written : Code next scope change) (keeps : baseRegistry.Extends registry)
    (offers : ConversionRequirement.Satisfied (inputs.requests change) registry) :
    ∃ outside inside, Elaborates registry (.substitute target written (.apply head tail function argument)) outside ∧
      Elaborates registry (.ascribe (.pull inputs.result.checked.derivation.formation change)
        (pushed head tail target written function argument)) inside ∧ outside.inferredMember = inside.inferredMember := by
  obtain ⟨checked, read, formed, compared⟩ := inputs.recheck_pushed target written keeps
    (offers (.operand .function)) (offers (.operand .argument))
  let moved : Typed target := ⟨_, checked⟩
  let iso := (inputs.comparison change).iso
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

private theorem functionKey_ne_argument (inputs : Inputs baseRegistry head tail function argument) (change : Map next context) :
    (inputs.operandRequests change .function).key ≠ (inputs.operandRequests change .argument).key := by
  intro equal
  have size := congrArg (fun key : ConversionKey => key.target.size) equal
  change (rebuiltDomain head change).tree.size + (rebuiltCodomain head tail change).tree.size + 1 =
    (rebuiltDomain head change).tree.size at size
  omega

private theorem operandKey_ne_restore (inputs : Inputs baseRegistry head tail function argument) (change : Map next context)
    (slot : OperandSlot) : (inputs.operandRequests change slot).key ≠ (inputs.requests change .restore).key := by
  have leaves : (inputs.operandRequests change slot).key.target.leafPulls := by
    cases slot with
    | function => exact ((Derivation.pi head tail).rebuild change).leaves
    | argument => exact (rebuiltDomain head change).leaves
  intro equal
  have noLeaves := Eq.mp (congrArg (fun key : ConversionKey => key.target.leafPulls) equal) leaves
  change False at noLeaves
  exact noLeaves

/-- The function and argument targets have different formation sizes. The restoration
target has adjacent explicit pulls, and the two rebuilt operand targets have leaf pulls. -/
theorem requests_coherent (inputs : Inputs baseRegistry head tail function argument) (change : Map next context) :
    ConversionRequirement.Coherent (inputs.requests change) := by
  intro first last equal
  cases first with
  | operand first =>
    cases last with
    | operand last =>
      cases first <;> cases last
      · rfl
      · exact (inputs.functionKey_ne_argument change equal).elim
      · exact (inputs.functionKey_ne_argument change equal.symm).elim
      · rfl
    | restore => exact (inputs.operandKey_ne_restore change first equal).elim
  | restore =>
    cases last with
    | operand last => exact (inputs.operandKey_ne_restore change last equal.symm).elim
    | restore => rfl

theorem admits_conservatively_iff (inputs : Inputs baseRegistry head tail function argument) (change : Map next context) :
    (∃ registry, baseRegistry.Extends registry ∧ ConversionRequirement.Satisfied (inputs.requests change) registry ∧
      ConversionRequirement.Retains (inputs.requests change) baseRegistry registry) ↔
      ConversionRequirement.OldAnswersAgree (inputs.requests change) baseRegistry :=
  ConversionRequirement.conservative_installation_iff _ baseRegistry (inputs.requests_coherent change)

/-- The real installer supplies the three exact offers and preserves existing successful
lookups. The operational raw checker then reads both written forms at the same result. -/
theorem install_replay (inputs : Inputs baseRegistry head tail function argument) (target : Telescope next targetCount)
    {change : Map next context} (written : Code next scope change)
    (prior : ConversionRequirement.OldAnswersAgree (inputs.requests change) baseRegistry) :
    let registry := ConversionRequirement.install (inputs.requests change) baseRegistry
    ∃ outside inside,
      (.substitute target written (.apply head tail function argument) : Raw target).infer registry = some outside ∧
      (Raw.ascribe (.pull inputs.result.checked.derivation.formation change)
        (pushed head tail target written function argument)).infer registry = some inside ∧
      outside.inferredMember = inside.inferredMember := by
  have coherent := inputs.requests_coherent change
  have keeps := ConversionRequirement.install_extends_of_agree _ baseRegistry coherent prior
  have offers := ConversionRequirement.install_satisfies _ baseRegistry coherent
  obtain ⟨outside, inside, outsideRead, insideRead, same⟩ := inputs.recheck_routes target written keeps offers
  exact ⟨outside, inside, (Raw.infer_iff _ _ _).mpr outsideRead, (Raw.infer_iff _ _ _).mpr insideRead, same⟩

end Inputs

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.PiApplicationSubstitution
