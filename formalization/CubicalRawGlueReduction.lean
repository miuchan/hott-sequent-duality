import CubicalRawPathReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)

namespace Raw

/-- The native Glue projection drops the written partial operand and
retains the base operand with the conversion checked at introduction. -/
inductive GlueRootStep : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    Raw scope → Raw scope → Prop
  | beta {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input)
      (base : Raw scope) (part : Raw (.face scope formed.input.face)) :
      GlueRootStep (.unglue (.glue formed agreement base part)) (.ascribe formed.base base)

/-- A Russell interpretation that factors through the carrier projection
selects a scoped code independently of the carrier operand. -/
inductive RussellRootStep : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    Raw scope → Raw scope → Prop
  | projectedCode {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (code : Map context russellUniverse.{0}) (witness value : Raw scope) :
      RussellRootStep (.ascribeRussell formed (carrier.family.projection.thenMap code) witness value)
        (.ascribe (DependentRussell.form code) value)

def selectRussellCode {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
    (registry : Conversions) (formed : Derivation context carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) (witness : Raw scope) :
    Option (Map context russellUniverse.{0}) := do
  let inferred ← witness.infer registry
  let checked ← inferred.coerceTo registry formed
  return DependentRussell.observe checked.member meaning

/-- Specialize a written Russell ascription at its actual inferred
code. The operand conversion is left to the resulting ordinary ascription. -/
def specializeRussell {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
    (registry : Conversions) (formed : Derivation context carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) (witness value : Raw scope) : Option (Raw scope) :=
  (selectRussellCode registry formed meaning witness).map fun code => .ascribe (DependentRussell.form code) value

/-- A checked code cut contracts a written ascription even when its
interpretation varies with the recovered carrier member. -/
inductive RussellCodeCut (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} → Raw scope → Raw scope → Prop
  | selected {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
      (witness value : Raw scope) (code : Map context russellUniverse.{0})
      (found : selectRussellCode registry formed meaning witness = some code) :
      RussellCodeCut registry (.ascribeRussell formed meaning witness value) (.ascribe (DependentRussell.form code) value)

end Raw

private theorem section_eq {context : Presheaf.{0}} {type : Small context}
    {left right : Section type} (same : left.member = right.member) : left = right := by
  cases left
  cases right
  cases same
  rfl

private theorem converted_formation {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {registry : Conversions} {input : Typed scope}
    {formed : Derivation context type} {selected : TypedAt scope type}
    (checked : input.coerceTo registry formed = some selected) : selected.derivation.formation = formed := by
  obtain ⟨_, _, rfl⟩ := (input.coerceTo_exact registry formed selected).mp checked
  rfl

namespace Raw.GlueRootStep

/-- Recheck the actual written base. Its prior conversion is reused, so
the new derivation returns exactly the formation read by native unglue. -/
theorem preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} (step : GlueRootStep first next) {registry : Conversions} {input : Typed scope}
    (checked : Elaborates registry first input) :
    ∃ output, Elaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  cases step with
  | beta formed agreement base part =>
    cases checked with
    | unglue introduction projected =>
      cases introduction with
      | glue _ _ baseRead partRead baseFits partFits boundary =>
        rename_i rawBase rawPart checkedBase checkedPart
        let fit := (agreement.exact _ _).mp boundary
        let projectedBase := Typed.given (scope := scope) formed.base
          (DependentGlue.unglue formed.input
            (DependentGlue.introduce formed.input formed.extension checkedBase.member checkedPart.member fit))
        have exactProjection :
            (Typed.glueValue formed checkedBase checkedPart fit).unglueValue = some projectedBase := rfl
        have selectedBase := Option.some.inj (projected.symm.trans exactProjection)
        refine ⟨_, .ascribe formed.base baseRead baseFits, (congrArg Typed.inferredMember selectedBase).trans ?_⟩
        have sameMember := section_eq (DependentGlue.unglue_beta
          formed.input formed.extension checkedBase.member checkedPart.member fit)
        have sameFormation := converted_formation baseFits
        exact (congrArg (fun member => InferredMember.mk _ member formed.base) sameMember).trans
          (congrArg (InferredMember.mk _ checkedBase.member) sameFormation.symm)

theorem recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} (step : GlueRootStep first next) {registry : Conversions} {input : Typed scope}
    (checked : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨output, read, same⟩ := step.preserve (Raw.infer_sound checked)
  exact ⟨output, (Raw.infer_iff _ _ _).mpr read, same⟩

end Raw.GlueRootStep

namespace Raw.RussellRootStep

theorem observe_projection {context : Presheaf.{0}} {carrier : Small context}
    (member : Section carrier) (code : Map context russellUniverse.{0}) :
    DependentRussell.observe member (carrier.family.projection.thenMap code) = code := by
  apply Map.equal_of_apply_eq
  intro d site
  exact congrArg code.apply (member.indexed site)

/-- This contraction removes the written carrier while retaining the
conversion to the actual decoded type. The registry may choose any
Kan-preserving isomorphism for the carrier query. -/
theorem preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} (step : RussellRootStep first next) {registry : Conversions} {input : Typed scope}
    (checked : Elaborates registry first input) :
    ∃ output, Elaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  cases step with
  | projectedCode formed code witness value =>
    cases checked with
    | ascribeRussell _ _ carrierRead valueRead fits selected =>
      rename_i rawCarrier rawValue carrier
      have sameCode := observe_projection carrier.member code
      unfold Typed.ascribeDecoded DependentRussell.selectedFormation DependentRussell.selected at selected
      rw [sameCode] at selected
      obtain ⟨replacement, queried, rfl⟩ := Option.map_eq_some_iff.mp selected
      exact ⟨_, .ascribe (DependentRussell.form code) valueRead queried, rfl⟩

theorem recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} (step : RussellRootStep first next) {registry : Conversions} {input : Typed scope}
    (checked : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨output, read, same⟩ := step.preserve (Raw.infer_sound checked)
  exact ⟨output, (Raw.infer_iff _ _ _).mpr read, same⟩

end Raw.RussellRootStep

namespace Raw.RussellCodeCut

theorem specialize_exact {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
    (registry : Conversions) (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
    (witness value next : Raw scope) :
    specializeRussell registry formed meaning witness value = some next ↔
      RussellCodeCut registry (.ascribeRussell formed meaning witness value) next := by
  constructor
  · intro reduced
    obtain ⟨selected, found, rfl⟩ := Option.map_eq_some_iff.mp reduced
    exact .selected formed meaning witness value selected found
  · intro reduced
    cases reduced with
    | selected _ _ _ _ code found =>
      exact Option.map_eq_some_iff.mpr ⟨code, found, rfl⟩

private theorem select_from_elaboration {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {carrier : Small context}
    (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
    {witness : Raw scope} {inferred : Typed scope} {checked : TypedAt scope carrier}
    (read : Elaborates registry witness inferred) (fit : inferred.coerceTo registry formed = some checked) :
    selectRussellCode registry formed meaning witness = some (DependentRussell.observe checked.member meaning) := by
  unfold selectRussellCode
  rw [(Raw.infer_iff _ _ _).mpr read]
  simp only [Option.bind_eq_bind, Option.bind_some, fit, Pure.pure]

theorem preserve {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : Raw scope} (step : RussellCodeCut registry first next) {input : Typed scope}
    (checked : Elaborates registry first input) :
    ∃ output, Elaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  cases step with
  | selected formed meaning witness value code found =>
    cases checked with
    | ascribeRussell _ _ carrierRead valueRead fits chosen =>
      have sameCode := Option.some.inj ((select_from_elaboration formed meaning carrierRead fits).symm.trans found)
      unfold Typed.ascribeDecoded DependentRussell.selectedFormation DependentRussell.selected at chosen
      rw [sameCode] at chosen
      obtain ⟨replacement, queried, rfl⟩ := Option.map_eq_some_iff.mp chosen
      exact ⟨_, .ascribe (DependentRussell.form code) valueRead queried, rfl⟩

theorem recheck {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : Raw scope} (step : RussellCodeCut registry first next) {input : Typed scope}
    (checked : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨output, read, same⟩ := step.preserve (Raw.infer_sound checked)
  exact ⟨output, (Raw.infer_iff _ _ _).mpr read, same⟩

/-- Every accepted annotated Russell ascription emits a checked code
cut. The written value operand is subsequently rechecked at that code. -/
theorem reduce_accepted {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {carrier : Small context} {formed : Derivation context carrier}
    {meaning : Map carrier.family.total russellUniverse.{0}} {witness value : Raw scope} {input : Typed scope}
    (accepted : (Raw.ascribeRussell formed meaning witness value).infer registry = some input) :
    ∃ next output, specializeRussell registry formed meaning witness value = some next ∧
      next.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  have checked := Raw.infer_sound accepted
  cases checked with
  | ascribeRussell _ _ carrierRead valueRead fit selected =>
    let cut := RussellCodeCut.selected formed meaning witness value _ (select_from_elaboration formed meaning carrierRead fit)
    obtain ⟨output, read, same⟩ := cut.recheck accepted
    exact ⟨_, output, (specialize_exact registry formed meaning witness value _).mpr cut, read, same⟩

end Raw.RussellCodeCut

namespace WrittenRussell

/-- Structural reductions of written Russell codes. Quotation retains
the raw operand, and fusion retains the written composite substitution. -/
inductive CodeStep : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    WrittenRussell scope → WrittenRussell scope → Prop
  | quoteSubstitution {context new : Presheaf.{0}} {scope : Telescope context count}
      (newScope : Telescope new newCount) {change : Map new context}
      (written : Code new scope change) (term : Raw scope) :
      CodeStep (.substitute (newScope := newScope) written (.quoteType term))
        (.quoteType (.substitute newScope written term))
  | fuse {context middle new : Presheaf.{0}} {scope : Telescope context count}
      {middleScope : Telescope middle middleCount} (newScope : Telescope new newCount)
      {first : Map middle context} {next : Map new middle}
      (earlier : Code middle scope first) (later : Code new middleScope next) (value : WrittenRussell scope) :
      CodeStep (.substitute (newScope := newScope) later (.substitute (newScope := middleScope) earlier value))
        (.substitute (newScope := newScope) (earlier.precompose next) value)
  | substitute {context new : Presheaf.{0}} {scope : Telescope context count}
      (newScope : Telescope new newCount) {change : Map new context} (written : Code new scope change)
      {first next : WrittenRussell scope} (child : CodeStep first next) :
      CodeStep (.substitute (newScope := newScope) written first) (.substitute (newScope := newScope) written next)

theorem CodeStep.infer_same {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : WrittenRussell scope} (step : CodeStep first next) (registry : Conversions) :
    first.infer registry = next.infer registry := by
  induction step with
  | quoteSubstitution newScope written term =>
    simp only [infer, Raw.infer_substitute]
    cases read : term.infer registry with
    | none => rfl
    | some actual =>
      simp only [Option.map_some]
      exact congrArg some (DependentRussell.quote_substitute actual.checked.derivation.formation _).symm
  | fuse newScope earlier later value =>
    simp only [infer]
    cases read : value.infer registry <;> rfl
  | substitute newScope written move previous =>
    simp only [infer, previous]

theorem CodeStep.reuse_same {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : WrittenRussell scope} (step : CodeStep first next) (registry : Conversions) :
    reuse registry first = reuse registry next := by
  unfold reuse
  rw [step.infer_same registry]

/-- Rechecking a reduced raw operand of a quotation gives the same
code and the same formed decoding of that code. -/
theorem quotation_recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} {registry : Conversions} {before after : Typed scope}
    (left : first.infer registry = some before) (right : next.infer registry = some after)
    (same : before.inferredMember = after.inferredMember) :
    reuse registry (.quoteType first) = reuse registry (.quoteType next) := by
  unfold reuse
  simp only [infer, left, right, Option.map_some]
  exact congrArg (fun seen : InferredMember context =>
    let code := DependentRussell.quote seen.formation
    some (Formed.mk code (DependentRussell.form code))) same

end WrittenRussell

namespace NativeReductionExample

open PresheafNat (terminal naturals fibrantNat discreteMotive)

private abbrev scope := Telescope.empty terminal

private def naturalsForm : Derivation terminal fibrantNat := .given fibrantNat

private def numeral (n : Nat) : Section fibrantNat :=
  ⟨⟨fun site => ⟨site, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private noncomputable def identityQueries : Conversions where
  query {_ before after} _ _ := by
    classical
    exact if same : before = after then some (same ▸ FibrantIso.identity before) else none

private def checkedSupplied {context : Presheaf.{0}} {localScope : Telescope context count}
    {type : Small context} (formed : Derivation context type) (member : Section type) :
    TypedAt localScope type :=
  ⟨member, .convert formed (FibrantIso.identity type) (.supplied formed member)⟩

private theorem identityQuery {context : Presheaf.{0}} {localScope : Telescope context count}
    {type : Small context} (formed : Derivation context type) (member : Section type) :
    (Typed.given formed member : Typed localScope).coerceTo identityQueries formed = some (checkedSupplied formed member) := by
  classical
  change (if same : type = type then some (same ▸ FibrantIso.identity type) else none).map _ = _
  rw [dite_eq_left rfl]
  rfl

private def glueForm : DependentGlue.Formation terminal :=
  DependentGlue.FullIdentity.formation fibrantNat naturalsForm

private def baseLabel (base : Section glueForm.input.base) : Nat :=
  (base.member.apply (d := 0) ()).2

private def faceLabel (part : Section glueForm.input.part) : Nat :=
  (glueForm.input.forward.apply (part.member.apply (d := 0) ⟨(), True.intro⟩)).2

private def boundary : DependentGlue.BoundaryCheck glueForm.input where
  test base part := faceLabel part == baseLabel base
  exact base part := by
    rw [beq_iff_eq, DependentGlue.compatible_iff]
    constructor
    · intro agreed d site
      let toOrigin : BoundSides.CubeSub d 0 := fun _ => .bottom
      let actual := part.member.thenMap glueForm.input.forward
      apply Sigma.ext (Unit.ext _ _)
      apply heq_of_eq
      have faceNatural := congrArg (fun result : fibrantNat.family.total.At 0 => result.2)
        (actual.natural site toOrigin)
      have baseNatural := congrArg (fun result : fibrantNat.family.total.At 0 => result.2)
        (base.member.natural site.val toOrigin)
      have atOrigin : glueForm.input.face.context.restrict site toOrigin = ⟨(), True.intro⟩ :=
        Subtype.ext (Unit.ext _ _)
      rw [atOrigin] at faceNatural
      exact faceNatural.trans (agreed.trans baseNatural.symm)
    · intro compatible
      exact congrArg (fun result : fibrantNat.family.total.At 0 => result.2) (compatible (d := 0) ⟨(), True.intro⟩)

private def baseOperand : Raw scope := .given glueForm.base (numeral 7)

private def partialOperand : Raw (.face scope glueForm.input.face) :=
  .given glueForm.part (DependentGlue.FullIdentity.part fibrantNat (numeral 7))

private def glued : Raw scope := .glue glueForm boundary baseOperand partialOperand

theorem written_glue_beta :
    ∃ before after,
      (Raw.unglue glued).infer identityQueries = some before ∧
      (Raw.ascribe glueForm.base baseOperand).infer identityQueries = some after ∧
      before.inferredMember = after.inferredMember := by
  let base := numeral 7
  let part := DependentGlue.FullIdentity.part fibrantNat base
  let baseChecked := checkedSupplied (localScope := scope) glueForm.base base
  let partChecked := checkedSupplied (localScope := .face scope glueForm.input.face) glueForm.part part
  let fit := (boundary.exact baseChecked.member partChecked.member).mp (by rfl)
  let output := Typed.given (scope := scope) glueForm.base
    (DependentGlue.unglue glueForm.input (DependentGlue.introduce glueForm.input glueForm.extension base part fit))
  have introduction : Elaborates identityQueries glued (Typed.glueValue glueForm baseChecked partChecked fit) :=
    .glue glueForm boundary (.given glueForm.base base) (.given glueForm.part part)
      (identityQuery glueForm.base base) (identityQuery glueForm.part part) rfl
  have accepted : (Raw.unglue glued).infer identityQueries = some output :=
    (Raw.infer_iff _ _ _).mpr (.unglue introduction rfl)
  obtain ⟨after, checked, same⟩ := (Raw.GlueRootStep.beta glueForm boundary baseOperand partialOperand).recheck accepted
  exact ⟨output, after, accepted, checked, same⟩

private def indexFamily : Small naturals := discreteMotive fun n => Fin (n + 1)

private def codeOfNumeral : Map fibrantNat.family.total russellUniverse.{0} where
  apply member := indexFamily.classify.apply member.2
  natural member sub := indexFamily.classify.natural member.2 sub

private def selectedCode (n : Nat) := DependentRussell.observe (numeral n) codeOfNumeral

theorem carrier_selects_code (n : Nat) :
    Raw.selectRussellCode identityQueries naturalsForm codeOfNumeral (.given (scope := scope) naturalsForm (numeral n)) =
      some (selectedCode n) := by
  unfold Raw.selectRussellCode
  have read : (Raw.given (scope := scope) naturalsForm (numeral n)).infer identityQueries =
      some (Typed.given naturalsForm (numeral n)) := rfl
  rw [read]
  simp only [Option.bind_eq_bind, Option.bind_some, identityQuery, Pure.pure]
  rfl

private def numeralAt (n : Nat) : Map terminal naturals :=
  ⟨fun _ => n, fun _ _ => rfl⟩

theorem carrier_decodes_index (n : Nat) :
    Russell.decodeFibrant (selectedCode n) = indexFamily.reindex (numeralAt n) := by
  change Russell.decodeFibrant ((numeralAt n).thenMap indexFamily.classify) = _
  rw [DependentRussell.reuse_substitute, Russell.decodeFibrant_classify]

private def decodedMember (n : Nat) (label : Fin (n+1)) : Section (Russell.decodeFibrant (selectedCode n)) :=
  (carrier_decodes_index n).symm ▸
    (⟨⟨fun site => ⟨site, label⟩, fun _ _ => rfl⟩, fun _ => rfl⟩ : Section (indexFamily.reindex (numeralAt n)))

private def writtenValue (n : Nat) (label : Fin (n+1)) : Raw scope :=
  .given (DependentRussell.form (selectedCode n)) (decodedMember n label)

theorem written_russell_code_cut (n : Nat) (label : Fin (n+1)) :
    ∃ before after,
      (Raw.ascribeRussell naturalsForm codeOfNumeral (.given naturalsForm (numeral n)) (writtenValue n label)).infer
        identityQueries = some before ∧
      (Raw.ascribe (DependentRussell.form (selectedCode n)) (writtenValue n label)).infer identityQueries = some after ∧
      before.inferredMember = after.inferredMember ∧ after.type = indexFamily.reindex (numeralAt n) := by
  let form := DependentRussell.form (selectedCode n)
  let value := decodedMember n label
  let carrier := checkedSupplied (localScope := scope) naturalsForm (numeral n)
  let output : Typed scope := ⟨_, checkedSupplied form value⟩
  have selected : (Typed.given (scope := scope) form value).ascribeDecoded identityQueries carrier codeOfNumeral = some output :=
    congrArg (fun checked => checked.map fun item => (⟨_, item⟩ : Typed scope)) (identityQuery form value)
  have accepted : (Raw.ascribeRussell naturalsForm codeOfNumeral (.given naturalsForm (numeral n))
      (writtenValue n label)).infer identityQueries = some output :=
    (Raw.infer_iff _ _ _).mpr (.ascribeRussell naturalsForm codeOfNumeral (.given naturalsForm (numeral n))
      (.given form value) (identityQuery naturalsForm (numeral n)) selected)
  let step := Raw.RussellCodeCut.selected naturalsForm codeOfNumeral (.given naturalsForm (numeral n))
    (writtenValue n label) (selectedCode n) (carrier_selects_code n)
  obtain ⟨after, read, agrees⟩ := step.recheck accepted
  have sameType := congrArg InferredMember.type agrees
  exact ⟨output, after, accepted, read, agrees, sameType.symm.trans (carrier_decodes_index n)⟩

end NativeReductionExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
