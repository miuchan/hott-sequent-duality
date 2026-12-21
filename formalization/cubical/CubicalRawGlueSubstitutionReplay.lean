import CubicalRawGlueMixedBeta
import CubicalRawSigmaEtaRegistry

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open MixedSubstitution (Code)

namespace SelectedArgument

variable {context next : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
variable {base registry : Conversions} {form : Derivation context type} {term : Raw scope}
variable (picked : SelectedArgument base form term)

private theorem hasOffer : (base.query picked.inferred.checked.derivation.formation form).isSome := by
  obtain ⟨iso, offered, _⟩ := (picked.inferred.coerceTo_exact base form picked.checked).mp picked.chosen
  rw [offered]
  rfl

/-- Recover the isomorphism actually selected during successful raw checking. -/
def offeredIso : FibrantIso picked.inferred.type type :=
  (base.query picked.inferred.checked.derivation.formation form).get picked.hasOffer

theorem chosen_member : picked.checked.member = convert picked.offeredIso picked.inferred.checked.member := by
  obtain ⟨iso, offered, exactRead⟩ := (picked.inferred.coerceTo_exact base form picked.checked).mp picked.chosen
  have same : picked.offeredIso = iso := Option.some.inj ((Option.some_get picked.hasOffer).trans offered)
  exact (congrArg TypedAt.member exactRead).trans (congrArg (fun comparison => convert comparison picked.inferred.checked.member) same.symm)

/-- Pull the actual original coercion, then use the inverse canonical rebuilt comparison. -/
def transportIso (change : Map next context) : FibrantIso (picked.inferred.type.reindex change) (form.rebuild change).value :=
  (picked.offeredIso.reindex change).thenIso (Raw.rebuiltOperandIso form change)

def transportRequirement (change : Map next context) : ConversionRequirement :=
  ⟨⟨next, picked.inferred.type.reindex change, (form.rebuild change).value,
    .pull picked.inferred.checked.derivation.formation change, (form.rebuild change).tree⟩, picked.transportIso change⟩

/-- The transported offer is checked by the actual raw substitution and conversion rules. -/
def transport (target : Telescope next nextCount) {change : Map next context} (written : Code next scope change)
    (retains : base.Extends registry)
    (offers : registry.readKey (picked.transportRequirement change).key = some (picked.transportIso change)) :
    SelectedArgument registry (form.rebuild change).tree (.substitute target written term) :=
  let old := Typed.substitute target written picked.inferred
  let expected := (form.rebuild change).tree
  let iso := picked.transportIso change
  let actual : TypedAt target (form.rebuild change).value :=
    ⟨convert iso old.checked.member, .convert expected iso old.checked.derivation⟩
  ⟨old, actual, .substitute target written (picked.read.extendConversionRegistry retains),
    (old.coerceTo_exact registry expected actual).mpr ⟨iso, offers, rfl⟩⟩

theorem transport_member (target : Telescope next nextCount) {change : Map next context} (written : Code next scope change)
    (retains : base.Extends registry)
    (offers : registry.readKey (picked.transportRequirement change).key = some (picked.transportIso change)) :
    (picked.transport target written retains offers).checked.member = picked.checked.member.rebuilt form change := by
  change convert (Raw.rebuiltOperandIso form change)
    (convert (picked.offeredIso.reindex change) (picked.inferred.checked.member.pull change)) = _
  rw [CutFreeJudgement.convert_pull, ← picked.chosen_member]
  exact Raw.rebuiltOperandIso_reads form picked.checked.member change

end SelectedArgument

namespace Raw.GlueSubstitutionReplay

variable {context next : Presheaf.{0}} {scope : Telescope context count} {formed : DependentGlue.Formation context}
variable {baseRegistry registry : Conversions}

/-- The constructed Glue formation retains the actual reconstructed base, whole face,
forward map, and the Kan-preserving transported fibre extension. -/
def rebuilt (formed : DependentGlue.Formation context) (change : Map next context) : DependentGlue.Formation next :=
  let base := formed.base.rebuild change
  let part := formed.part.rebuild (formed.input.face.contextMap change)
  ⟨Comparison.glueInput formed.input change base.comparison part.comparison, base.tree, part.tree,
    Comparison.glueExtension formed.input change base.comparison part.comparison formed.extension⟩

theorem rebuilt_formation (formed : DependentGlue.Formation context) (change : Map next context) :
    (rebuilt formed change).tree = (formed.tree.rebuild change).tree := by
  cases formed
  rfl

def comparison (formed : DependentGlue.Formation context) (change : Map next context) :
    Comparison (rebuilt formed change).type formed.type change :=
  Comparison.glue formed.input change (formed.base.rebuild change).comparison
    (formed.part.rebuild (formed.input.face.contextMap change)).comparison formed.extension

/-- Push a written mixed substitution into both operands of the original constructor.
The second cut goes through the actual pulled face telescope. -/
def pushed (formed : DependentGlue.Formation context) (target : Telescope next nextCount)
    {change : Map next context} (written : Code next scope change)
    (boundary : DependentGlue.BoundaryCheck (rebuilt formed change).input)
    (base : Raw scope) (part : Raw (.face scope formed.input.face)) : Raw target :=
  .glue (rebuilt formed change) boundary (.substitute target written base)
    (.substitute (.face target (formed.input.face.pull change))
      (Code.factor (.face scope formed.input.face) (formed.input.face.contextMap change)) part)

/-- Recover the actual two premise readings of one successful written Glue introduction. -/
structure Inputs (registry : Conversions) (formed : DependentGlue.Formation context)
    (agreement : DependentGlue.BoundaryCheck formed.input) (base : Raw scope) (part : Raw (.face scope formed.input.face)) where
  baseRead : SelectedArgument registry formed.base base
  partRead : SelectedArgument registry formed.part part
  checked : agreement.test baseRead.checked.member partRead.checked.member = true

namespace Inputs

variable {agreement : DependentGlue.BoundaryCheck formed.input}
variable {base : Raw scope} {part : Raw (.face scope formed.input.face)}

def result (inputs : Inputs baseRegistry formed agreement base part) : Typed scope :=
  Typed.glueValue formed inputs.baseRead.checked inputs.partRead.checked ((agreement.exact _ _).mp inputs.checked)

theorem elaborates (inputs : Inputs baseRegistry formed agreement base part) :
    Elaborates baseRegistry (.glue formed agreement base part) inputs.result :=
  .glue formed agreement inputs.baseRead.read inputs.partRead.read inputs.baseRead.chosen inputs.partRead.chosen inputs.checked

theorem of_elaboration {typed : Typed scope} (accepted : Elaborates baseRegistry (.glue formed agreement base part) typed) :
    ∃ inputs : Inputs baseRegistry formed agreement base part, inputs.result = typed := by
  cases accepted with
  | glue _ _ baseRead partRead baseFits partFits boundary =>
    exact ⟨⟨⟨_, _, baseRead, baseFits⟩, ⟨_, _, partRead, partFits⟩, boundary⟩, rfl⟩

/-- Independently check the new base operand and the whole pulled face operand. Their
conversion results already match the old operands, so no new boundary premise is needed. -/
theorem recheck_pushed (inputs : Inputs baseRegistry formed agreement base part) (target : Telescope next nextCount)
    {change : Map next context} (written : Code next scope change)
    (boundary : DependentGlue.BoundaryCheck (rebuilt formed change).input) (retains : baseRegistry.Extends registry)
    (baseOffer : registry.readKey (inputs.baseRead.transportRequirement change).key = some (inputs.baseRead.transportIso change))
    (partOffer : registry.readKey (inputs.partRead.transportRequirement (formed.input.face.contextMap change)).key =
      some (inputs.partRead.transportIso (formed.input.face.contextMap change))) :
    ∃ checked : TypedAt target (rebuilt formed change).type,
      Elaborates registry (pushed formed target written boundary base part) ⟨(rebuilt formed change).type, checked⟩ ∧
      checked.derivation.formation = (rebuilt formed change).tree ∧
      Section.Compares (comparison formed change) inputs.result.checked.member checked.member := by
  let moved := rebuilt formed change
  let faceMap := formed.input.face.contextMap change
  let partScope := Telescope.face target (formed.input.face.pull change)
  let partCode := Code.factor (.face scope formed.input.face) faceMap
  let baseChecked := inputs.baseRead.transport target written retains baseOffer
  let partChecked := inputs.partRead.transport partScope partCode retains partOffer
  let originalFit := (agreement.exact _ _).mp inputs.checked
  let baseComparison := (formed.base.rebuild change).comparison
  let partComparison := (formed.part.rebuild faceMap).comparison
  have baseAgrees : Section.Compares baseComparison inputs.baseRead.checked.member baseChecked.checked.member := by
    rw [inputs.baseRead.transport_member target written retains baseOffer]
    exact Section.recover_compares baseComparison inputs.baseRead.checked.member
  have partAgrees : Section.Compares partComparison inputs.partRead.checked.member partChecked.checked.member := by
    rw [inputs.partRead.transport_member partScope partCode retains partOffer]
    exact Section.recover_compares partComparison inputs.partRead.checked.member
  have fit := DependentGlue.compatible_substitute baseComparison partComparison inputs.baseRead.checked.member
    inputs.partRead.checked.member baseChecked.checked.member partChecked.checked.member originalFit baseAgrees partAgrees
  let checked := (boundary.exact _ _).mpr fit
  exact ⟨_, .glue moved boundary baseChecked.read partChecked.read baseChecked.chosen partChecked.chosen checked,
    rfl, DependentGlue.introduce_substitute baseComparison partComparison formed.extension inputs.baseRead.checked.member
      inputs.partRead.checked.member baseChecked.checked.member partChecked.checked.member originalFit baseAgrees partAgrees⟩

end Inputs

def restoration (formed : DependentGlue.Formation context) (change : Map next context) : ConversionRequirement :=
  ⟨⟨next, (rebuilt formed change).type, formed.type.reindex change, (rebuilt formed change).tree, .pull formed.tree change⟩,
    (comparison formed change).iso⟩

namespace Inputs

variable {agreement : DependentGlue.BoundaryCheck formed.input}
variable {base : Raw scope} {part : Raw (.face scope formed.input.face)}

/-- Compare the two raw substitution routes at the literal pulled formation. The transport
of the rebuilt term is selected by its exact Cartesian Kan comparison. -/
theorem recheck_routes (inputs : Inputs baseRegistry formed agreement base part) (target : Telescope next nextCount)
    {change : Map next context} (written : Code next scope change)
    (boundary : DependentGlue.BoundaryCheck (rebuilt formed change).input) (retains : baseRegistry.Extends registry)
    (baseOffer : registry.readKey (inputs.baseRead.transportRequirement change).key = some (inputs.baseRead.transportIso change))
    (partOffer : registry.readKey (inputs.partRead.transportRequirement (formed.input.face.contextMap change)).key =
      some (inputs.partRead.transportIso (formed.input.face.contextMap change)))
    (restoreOffer : registry.readKey (restoration formed change).key = some (restoration formed change).answer) :
    ∃ outside inside, Elaborates registry (.substitute target written (.glue formed agreement base part)) outside ∧
      Elaborates registry (.ascribe (.pull formed.tree change) (pushed formed target written boundary base part)) inside ∧
      outside.inferredMember = inside.inferredMember := by
  obtain ⟨checked, read, tree, agrees⟩ := inputs.recheck_pushed target written boundary retains baseOffer partOffer
  let original : Typed scope := inputs.result
  let moved : Typed target := ⟨(rebuilt formed change).type, checked⟩
  let iso := (comparison formed change).iso
  let code := Derivation.pull formed.tree change
  let selected : TypedAt target (formed.type.reindex change) :=
    ⟨convert iso checked.member, .convert code iso checked.derivation⟩
  have found : registry.query moved.checked.derivation.formation code = some iso := by
    change registry.query checked.derivation.formation code = _
    rw [tree]
    exact restoreOffer
  have checkedRestoration : moved.coerceTo registry code = some selected :=
    (moved.coerceTo_exact registry code selected).mpr ⟨iso, found, rfl⟩
  refine ⟨Typed.substitute target written original, _, .substitute target written (inputs.elaborates.extendConversionRegistry retains),
    .ascribe code read checkedRestoration, ?_⟩
  exact congrArg (fun value => InferredMember.mk (formed.type.reindex change) value code)
    (CutFreeJudgement.convert_to_pull (comparison formed change) agrees).symm

inductive QuerySlot where
  | baseOperand
  | faceOperand
  | restore

def requests (inputs : Inputs baseRegistry formed agreement base part) (change : Map next context) : QuerySlot → ConversionRequirement
  | .baseOperand => inputs.baseRead.transportRequirement change
  | .faceOperand => inputs.partRead.transportRequirement (formed.input.face.contextMap change)
  | .restore => restoration formed change

private def formationIsPull {context : Presheaf.{0}} {type : Small context} : Derivation context type → Bool
  | .pull _ _ => true
  | _ => false

private abbrev sourceIsPull (key : ConversionKey) : Bool := formationIsPull key.source

private theorem reverse_answer {first next : ConversionKey} (same : first = next)
    {left : first.Answer} {right : next.Answer} (equal : (same ▸ left : next.Answer) = right) :
    (same.symm ▸ right : first.Answer) = left := by
  subst next
  exact equal.symm

/-- Only the two transported operand keys can coincide. If they do, their exact native
isomorphisms must agree. The request for the final Glue term has a distinct head. -/
def OperandOffersAgree (inputs : Inputs baseRegistry formed agreement base part) (change : Map next context) : Prop :=
  ∀ same : (inputs.requests change .baseOperand).key = (inputs.requests change .faceOperand).key,
    (same ▸ (inputs.requests change .baseOperand).answer : (inputs.requests change .faceOperand).key.Answer) =
      (inputs.requests change .faceOperand).answer

theorem requests_coherent_iff (inputs : Inputs baseRegistry formed agreement base part) (change : Map next context) :
    ConversionRequirement.Coherent (inputs.requests change) ↔ inputs.OperandOffersAgree change := by
  constructor
  · intro coherent same
    exact coherent .baseOperand .faceOperand same
  · intro agrees first next equal
    cases first <;> cases next
    · rfl
    · exact agrees equal
    · have different : true = false := congrArg sourceIsPull equal
      cases different
    · exact reverse_answer equal.symm (agrees equal.symm)
    · rfl
    · have different : true = false := congrArg sourceIsPull equal
      cases different
    · have different : false = true := congrArg sourceIsPull equal
      cases different
    · have different : false = true := congrArg sourceIsPull equal
      cases different
    · rfl

theorem admits_conservatively_iff (inputs : Inputs baseRegistry formed agreement base part) (change : Map next context) :
    (∃ registry, baseRegistry.Extends registry ∧ ConversionRequirement.Satisfied (inputs.requests change) registry ∧
      ConversionRequirement.Retains (inputs.requests change) baseRegistry registry) ↔
      inputs.OperandOffersAgree change ∧ ConversionRequirement.OldAnswersAgree (inputs.requests change) baseRegistry := by
  constructor
  · rintro ⟨candidate, keeps, offered, holds⟩
    have coherent := ConversionRequirement.coherent_of_satisfied _ offered
    exact ⟨(inputs.requests_coherent_iff change).mp coherent,
      (ConversionRequirement.conservative_installation_iff _ baseRegistry coherent).mp ⟨candidate, keeps, offered, holds⟩⟩
  · rintro ⟨agree, old⟩
    exact (ConversionRequirement.conservative_installation_iff _ baseRegistry
      ((inputs.requests_coherent_iff change).mpr agree)).mpr old

/-- Install the actual transported offers, retaining all successful old lookups. Both
written terms then recheck with the same complete observation. -/
theorem install_replay (inputs : Inputs baseRegistry formed agreement base part) (target : Telescope next nextCount)
    {change : Map next context} (written : Code next scope change)
    (boundary : DependentGlue.BoundaryCheck (rebuilt formed change).input)
    (agrees : inputs.OperandOffersAgree change) (old : ConversionRequirement.OldAnswersAgree (inputs.requests change) baseRegistry) :
    let registry := ConversionRequirement.install (inputs.requests change) baseRegistry
    ∃ outside inside, (.substitute target written (.glue formed agreement base part) : Raw target).infer registry = some outside ∧
      (Raw.ascribe (.pull formed.tree change) (pushed formed target written boundary base part)).infer registry = some inside ∧
      outside.inferredMember = inside.inferredMember := by
  have coherence := (inputs.requests_coherent_iff change).mpr agrees
  have retains := ConversionRequirement.install_extends_of_agree (inputs.requests change) baseRegistry coherence old
  have offers := ConversionRequirement.install_satisfies (inputs.requests change) baseRegistry coherence
  obtain ⟨outside, inside, outsideRead, insideRead, same⟩ :=
    inputs.recheck_routes target written boundary retains (offers .baseOperand) (offers .faceOperand) (offers .restore)
  exact ⟨outside, inside, (Raw.infer_iff _ _ _).mpr outsideRead, (Raw.infer_iff _ _ _).mpr insideRead, same⟩

end Inputs

end Raw.GlueSubstitutionReplay

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
