import CubicalRawPathReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)

theorem section_eq_of_member {context : Presheaf.{0}} {type : Small context}
    {left right : Section type} (same : left.member = right.member) : left = right := by
  cases left
  cases right
  cases same
  rfl

private theorem identity_conversion {context : Presheaf.{0}} {type : Small context} (term : Section type) :
    convert (FibrantIso.identity type) term = term := by
  apply section_eq_of_member
  exact Map.equal_of_apply_eq fun _ => rfl

theorem Elaborates.unique {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {raw : Raw scope} {first next : Typed scope}
    (left : Elaborates registry raw first) (right : Elaborates registry raw next) : first = next :=
  Option.some.inj (((Raw.infer_iff registry raw first).mpr left).symm.trans
    ((Raw.infer_iff registry raw next).mpr right))

/-- The checked argument supplies the actual section inserted into
the dependent telescope. -/
structure SelectedArgument {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (registry : Conversions) (form : Derivation context type) (raw : Raw scope) where
  inferred : Typed scope
  checked : TypedAt scope type
  read : Elaborates registry raw inferred
  chosen : inferred.coerceTo registry form = some checked

theorem SelectedArgument.exact {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {registry : Conversions} {form : Derivation context type} {raw : Raw scope}
    (picked : SelectedArgument registry form raw) {observed : Typed scope} {result : TypedAt scope type}
    (read : Elaborates registry raw observed) (coercion : observed.coerceTo registry form = some result) :
    result = picked.checked := by
  rw [read.unique picked.read] at coercion
  exact Option.some.inj (coercion.symm.trans picked.chosen)

namespace Raw

def instantiateTerm {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    (value : Section domain) (body : Raw (.term scope domain)) : Raw scope :=
  .substitute scope (.term (Code.factor scope (Map.identityMap context)) value) body

/-- Principal rules select identity conversion at the introduced
outer type. Registry choices on argument and body operands are retained. -/
inductive OrdinaryRootStep (registry : Conversions) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → Raw scope → Raw scope → Prop
  | beta {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation domain.family.total bodyType) (body : Raw (.term scope domain)) (arg : Raw scope)
      (actual : SelectedArgument registry head arg)
      (identity : registry.query (.pi head tail) (.pi head tail) = some (FibrantIso.identity (domain.pi bodyType))) :
      OrdinaryRootStep registry (.apply head tail (.lambda head (.ascribe tail body)) arg)
        (instantiateTerm actual.checked.member (.ascribe tail body))
  | first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation domain.family.total bodyType) (left right : Raw scope)
      (identity : registry.query (.sigma head tail) (.sigma head tail) = some (FibrantIso.identity (domain.sigma bodyType))) :
      OrdinaryRootStep registry (.first head tail (.pair head tail left right)) (.ascribe head left)
  | second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation domain.family.total bodyType) (left right : Raw scope)
      (actual : SelectedArgument registry head left)
      (identity : registry.query (.sigma head tail) (.sigma head tail) = some (FibrantIso.identity (domain.sigma bodyType))) :
      OrdinaryRootStep registry (.second head tail (.pair head tail left right))
        (.ascribe (.pull tail actual.checked.member.member) right)

end Raw

theorem Typed.selected_formation {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {value : Typed scope} {registry : Conversions} {form : Derivation context type} {output : TypedAt scope type}
    (selected : value.coerceTo registry form = some output) :
    output.derivation.formation = form := by
  obtain ⟨_, _, rfl⟩ := (value.coerceTo_exact registry form _).mp selected
  rfl

theorem Typed.selected_identity_member {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : TypedAt scope type} {registry : Conversions} {form : Derivation context type}
    {output : TypedAt scope type} (sameForm : member.derivation.formation = form)
    (identity : registry.query form form = some (FibrantIso.identity type))
    (read : (⟨type, member⟩ : Typed scope).coerceTo registry form = some output) :
    output.member = member.member := by
  obtain ⟨iso, found, rfl⟩ := (Typed.coerceTo_exact _ registry form _).mp read
  change registry.query member.derivation.formation form = some iso at found
  rw [sameForm, identity] at found
  cases Option.some.inj found
  exact identity_conversion _

theorem Typed.lambda_formation_of_body {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {bodyType : Small domain.family.total} (head : Derivation context domain)
    {tail : Derivation _ bodyType} {body : TypedAt (.term scope domain) bodyType}
    (exactTail : body.derivation.formation = tail) :
    (Typed.lambda head ⟨bodyType, body⟩).checked.derivation.formation = .pi head tail :=
  congrArg (Derivation.pi head) exactTail

theorem Typed.pair_formation_of_domain {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {bodyType : Small domain.family.total} {head : Derivation context domain}
    (tail : Derivation _ bodyType) {first : TypedAt scope domain}
    (second : TypedAt scope (bodyType.reindex first.member.member))
    (exactHead : first.derivation.formation = head) :
    (Typed.pair tail first second).checked.derivation.formation = .sigma head tail :=
  congrArg (fun tree => Derivation.sigma tree tail) exactHead

theorem Typed.sigma_beta_second_observation {context : Presheaf.{0}} {scope : Telescope context count}
    {domain : Small context} {bodyType : Small domain.family.total}
    (tail : Derivation _ bodyType) (first : Section domain) (second : Section (bodyType.reindex first.member)) :
    (Typed.given (scope := scope) (.pull tail (sigmaFirst (pairTerm first second)).member)
      (sigmaSecond (pairTerm first second))).inferredMember =
    (Typed.given (scope := scope) (.pull tail first.member) second).inferredMember := by
  apply pulledMember_eq tail (sigma_beta_first first second)
  intro d site
  exact sigma_beta_second first second site

namespace Raw.OrdinaryRootStep

theorem preserve {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : Raw scope} (step : OrdinaryRootStep registry first next) :
    ∀ {input : Typed scope}, Elaborates registry first input →
      ∃ output, Elaborates registry next output ∧ input.inferredMember = output.inferredMember := by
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

end Raw.OrdinaryRootStep

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
