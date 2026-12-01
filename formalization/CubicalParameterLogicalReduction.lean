import CubicalParameterContextReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)

theorem ParameterElaborates.unique {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {raw : ParameterRaw scope} {first next : Typed scope}
    (left : ParameterElaborates registry raw first) (right : ParameterElaborates registry raw next) : first = next :=
  Option.some.inj (((ParameterRaw.infer_iff registry raw first).mpr left).symm.trans
    ((ParameterRaw.infer_iff registry raw next).mpr right))

/-- The checked argument supplies the actual section inserted into
the dependent telescope. -/
structure ParameterSelectedArgument {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (registry : Conversions) (form : Derivation context type) (raw : ParameterRaw scope) where
  inferred : Typed scope
  checked : TypedAt scope type
  read : ParameterElaborates registry raw inferred
  chosen : inferred.coerceTo registry form = some checked

theorem ParameterSelectedArgument.exact {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {registry : Conversions} {form : Derivation context type} {raw : ParameterRaw scope}
    (picked : ParameterSelectedArgument registry form raw) {observed : Typed scope} {result : TypedAt scope type}
    (read : ParameterElaborates registry raw observed) (coercion : observed.coerceTo registry form = some result) :
    result = picked.checked := by
  rw [read.unique picked.read] at coercion
  exact Option.some.inj (coercion.symm.trans picked.chosen)

namespace ParameterSelectedArgument

variable {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}

def select (registry : Conversions) (form : Derivation context type) (raw : ParameterRaw scope) :
    Option (ParameterSelectedArgument registry form raw) :=
  match read : raw.infer registry with
  | none => none
  | some inferred =>
    match fits : inferred.coerceTo registry form with
    | none => none
    | some checked => some ⟨inferred, checked, ParameterRaw.infer_sound read, fits⟩

theorem select_complete {registry : Conversions} {form : Derivation context type} {raw : ParameterRaw scope}
    (actual : ParameterSelectedArgument registry form raw) : select registry form raw = some actual := by
  cases actual with
  | mk inferred checked read fits =>
    have found := (ParameterRaw.infer_iff registry raw inferred).mpr read
    unfold select
    split
    · rename_i missing
      rw [found] at missing
      contradiction
    · rename_i seen received
      cases Option.some.inj (received.symm.trans found)
      split
      · rename_i missing
        rw [fits] at missing
        contradiction
      · rename_i kept accepted
        cases Option.some.inj (accepted.symm.trans fits)
        rfl

end ParameterSelectedArgument

namespace ParameterRaw

def instantiateTerm {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    (value : Section domain) (body : ParameterRaw (.term scope domain)) : ParameterRaw scope :=
  .substitute scope (.term (Code.factor scope (Map.identityMap context)) value) body

/-- Principal rules select identity conversion at the introduced
outer type. Registry choices on argument and body operands are retained. -/
inductive OrdinaryRootStep (registry : Conversions) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → ParameterRaw scope → ParameterRaw scope → Prop
  | beta {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation domain.family.total bodyType) (body : ParameterRaw (.term scope domain)) (arg : ParameterRaw scope)
      (actual : ParameterSelectedArgument registry head arg)
      (identity : registry.query (.pi head tail) (.pi head tail) = some (FibrantIso.identity (domain.pi bodyType))) :
      OrdinaryRootStep registry (.apply head tail (.lambda head (.ascribe tail body)) arg)
        (instantiateTerm actual.checked.member (.ascribe tail body))
  | first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation domain.family.total bodyType) (left right : ParameterRaw scope)
      (identity : registry.query (.sigma head tail) (.sigma head tail) = some (FibrantIso.identity (domain.sigma bodyType))) :
      OrdinaryRootStep registry (.first head tail (.pair head tail left right)) (.ascribe head left)
  | second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation domain.family.total bodyType) (left right : ParameterRaw scope)
      (actual : ParameterSelectedArgument registry head left)
      (identity : registry.query (.sigma head tail) (.sigma head tail) = some (FibrantIso.identity (domain.sigma bodyType))) :
      OrdinaryRootStep registry (.second head tail (.pair head tail left right))
        (.ascribe (.pull tail actual.checked.member.member) right)

end ParameterRaw

namespace ParameterRaw.OrdinaryRootStep

theorem preserve {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : ParameterRaw scope} (step : OrdinaryRootStep registry first next) :
    ∀ {input : Typed scope}, ParameterElaborates registry first input →
      ∃ output, ParameterElaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  cases step with
  | beta head tail body arg actual identity =>
    intro input checked
    cases checked with
    | apply _ _ fnRead argRead fnFits argFits =>
      have argSame := actual.exact argRead argFits
      cases argSame
      cases fnRead with
      | lambda _ bodyRead =>
        cases bodyRead with
        | ascribe _ written fitted =>
          have sameTail := Typed.selected_formation fitted
          have sameFn := Typed.selected_identity_member (Typed.lambda_formation_of_body head sameTail) identity fnFits
          refine ⟨_, .substitute scope _ (.ascribe tail written fitted), ?_⟩
          simp only [Typed.inferredMember, Typed.apply, Typed.substitute, Judgement.formation]
          rw [sameFn, sameTail]
          exact congrArg (fun result => InferredMember.mk _ result (.pull tail actual.checked.member.member))
            (section_eq_of_member (pi_beta _ actual.checked.member))
  | first head tail left right identity =>
    intro input checked
    cases checked with
    | first _ _ pairRead pairFits =>
      cases pairRead with
      | pair _ _ leftRead _ leftFits _ =>
        have sameHead := Typed.selected_formation leftFits
        have samePair := Typed.selected_identity_member (Typed.pair_formation_of_domain tail _ sameHead) identity pairFits
        refine ⟨_, .ascribe head leftRead leftFits, ?_⟩
        simp only [Typed.inferredMember, Typed.first, Judgement.formation]
        rw [samePair, sameHead]
        exact congrArg (fun result => InferredMember.mk _ result head) (section_eq_of_member (sigma_beta_first _ _))
  | second head tail left right actual identity =>
    intro input checked
    cases checked with
    | second _ _ pairRead pairFits =>
      cases pairRead with
      | pair _ _ leftRead rightRead leftFits rightFits =>
        have firstSame := actual.exact leftRead leftFits
        cases firstSame
        have sameHead := Typed.selected_formation leftFits
        have samePair := Typed.selected_identity_member (Typed.pair_formation_of_domain tail _ sameHead) identity pairFits
        refine ⟨_, .ascribe (.pull tail actual.checked.member.member) rightRead rightFits, ?_⟩
        simp only [Typed.inferredMember, Typed.second, Judgement.formation]
        rw [samePair, Typed.selected_formation rightFits]
        exact Typed.sigma_beta_second_observation (scope := scope) tail actual.checked.member _

end ParameterRaw.OrdinaryRootStep

namespace ParameterRaw

/-- The native Glue projection drops the written partial operand and
retains the base operand with the conversion checked at introduction. -/
inductive GlueRootStep : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    ParameterRaw scope → ParameterRaw scope → Prop
  | beta {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input)
      (base : ParameterRaw scope) (part : ParameterRaw (.face scope formed.input.face)) :
      GlueRootStep (.unglue (.glue formed agreement base part)) (.ascribe formed.base base)

def selectRussellCode {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
    (registry : Conversions) (formed : Derivation context carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) (witness : ParameterRaw scope) :
    Option (Map context russellUniverse.{0}) := do
  let inferred ← witness.infer registry
  let checked ← inferred.coerceTo registry formed
  return DependentRussell.observe checked.member meaning

/-- Specialize a written Russell ascription at its actual inferred
code. The operand conversion is left to the resulting ordinary ascription. -/
def specializeRussell {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
    (registry : Conversions) (formed : Derivation context carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) (witness value : ParameterRaw scope) : Option (ParameterRaw scope) :=
  (selectRussellCode registry formed meaning witness).map fun code => .ascribe (DependentRussell.form code) value

/-- A checked code cut contracts a written ascription even when its
interpretation varies with the recovered carrier member. -/
inductive RussellCodeCut (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} → ParameterRaw scope → ParameterRaw scope → Prop
  | selected {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
      (witness value : ParameterRaw scope) (code : Map context russellUniverse.{0})
      (found : selectRussellCode registry formed meaning witness = some code) :
      RussellCodeCut registry (.ascribeRussell formed meaning witness value) (.ascribe (DependentRussell.form code) value)

end ParameterRaw

namespace ParameterRaw.GlueRootStep

/-- Recheck the actual written base. Its prior conversion is reused, so
the new derivation returns exactly the formation read by native unglue. -/
theorem preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : ParameterRaw scope} (step : GlueRootStep first next) {registry : Conversions} {input : Typed scope}
    (checked : ParameterElaborates registry first input) :
    ∃ output, ParameterElaborates registry next output ∧ input.inferredMember = output.inferredMember := by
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
        have sameMember := section_eq_of_member (DependentGlue.unglue_beta
          formed.input formed.extension checkedBase.member checkedPart.member fit)
        have sameFormation := Typed.selected_formation baseFits
        exact (congrArg (fun member => InferredMember.mk _ member formed.base) sameMember).trans
          (congrArg (InferredMember.mk _ checkedBase.member) sameFormation.symm)

theorem recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : ParameterRaw scope} (step : GlueRootStep first next) {registry : Conversions} {input : Typed scope}
    (checked : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨output, read, same⟩ := step.preserve (ParameterRaw.infer_sound checked)
  exact ⟨output, (ParameterRaw.infer_iff _ _ _).mpr read, same⟩

end ParameterRaw.GlueRootStep

namespace ParameterRaw.RussellCodeCut

theorem specialize_exact {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
    (registry : Conversions) (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
    (witness value next : ParameterRaw scope) :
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
    {witness : ParameterRaw scope} {inferred : Typed scope} {checked : TypedAt scope carrier}
    (read : ParameterElaborates registry witness inferred) (fit : inferred.coerceTo registry formed = some checked) :
    selectRussellCode registry formed meaning witness = some (DependentRussell.observe checked.member meaning) := by
  unfold selectRussellCode
  rw [(ParameterRaw.infer_iff _ _ _).mpr read]
  simp only [Option.bind_eq_bind, Option.bind_some, fit, Pure.pure]

theorem preserve {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : ParameterRaw scope} (step : RussellCodeCut registry first next) {input : Typed scope}
    (checked : ParameterElaborates registry first input) :
    ∃ output, ParameterElaborates registry next output ∧ input.inferredMember = output.inferredMember := by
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
    {first next : ParameterRaw scope} (step : RussellCodeCut registry first next) {input : Typed scope}
    (checked : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨output, read, same⟩ := step.preserve (ParameterRaw.infer_sound checked)
  exact ⟨output, (ParameterRaw.infer_iff _ _ _).mpr read, same⟩

/-- Every accepted annotated Russell ascription emits a checked code
cut. The written value operand is subsequently rechecked at that code. -/
theorem reduce_accepted {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {carrier : Small context} {formed : Derivation context carrier}
    {meaning : Map carrier.family.total russellUniverse.{0}} {witness value : ParameterRaw scope} {input : Typed scope}
    (accepted : (ParameterRaw.ascribeRussell formed meaning witness value).infer registry = some input) :
    ∃ next output, specializeRussell registry formed meaning witness value = some next ∧
      next.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  have checked := ParameterRaw.infer_sound accepted
  cases checked with
  | ascribeRussell _ _ carrierRead valueRead fit selected =>
    let cut := RussellCodeCut.selected formed meaning witness value _ (select_from_elaboration formed meaning carrierRead fit)
    obtain ⟨output, read, same⟩ := cut.recheck accepted
    exact ⟨_, output, (specialize_exact registry formed meaning witness value _).mpr cut, read, same⟩

end ParameterRaw.RussellCodeCut

namespace ParameterRaw

/-- Discharge an explicit substitution at an actual supplied leaf or
variable, or a selected conversion on a supplied leaf. -/
inductive LeafRootStep (registry : Conversions) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → ParameterRaw scope → ParameterRaw scope → Prop
  | given {context new : Presheaf.{0}} {scope : Telescope context count} (newScope : Telescope new n)
      {change : Map new context} (written : Code new scope change) {type : Small context}
      (formed : Derivation context type) (member : Section type) :
      LeafRootStep registry (.substitute newScope written (.given formed member))
        (.given (.pull formed change) (member.pull change))
  | lookup {context new : Presheaf.{0}} {scope : Telescope context count} (newScope : Telescope new n)
      {change : Map new context} (written : Code new scope change) (index : Fin count) :
      LeafRootStep registry (.substitute newScope written (.variable scope index))
        (.given (.pull (variableFormation scope index) change) ((variableSection scope index).pull change))
  | ascribed {context : Presheaf.{0}} {scope : Telescope context count} {type expected : Small context}
      (found : Derivation context type) (member : Section type) (form : Derivation context expected)
      (picked : ParameterSelectedArgument registry form (.given (scope := scope) found member)) :
      LeafRootStep registry (.ascribe form (.given (scope := scope) found member))
        (.given (scope := scope) form picked.checked.member)

theorem LeafRootStep.preserve {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : ParameterRaw scope} (step : LeafRootStep registry first next) {input : Typed scope}
    (accepted : ParameterElaborates registry first input) :
    ∃ output, ParameterElaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  cases step with
  | given _ _ _ _ =>
    cases accepted with
    | substitute _ _ inner =>
      cases inner
      exact ⟨_, .given _ _, rfl⟩
  | lookup _ _ _ =>
    cases accepted with
    | substitute _ _ inner =>
      cases inner
      exact ⟨_, .given _ _, rfl⟩
  | ascribed found member form picked =>
    cases accepted with
    | ascribe _ read fits =>
      have exact := picked.exact read fits
      cases exact
      obtain ⟨_, _, same⟩ := (picked.inferred.coerceTo_exact registry form _).mp picked.chosen
      refine ⟨_, .given form picked.checked.member, ?_⟩
      rw [same]
      rfl

end ParameterRaw

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
