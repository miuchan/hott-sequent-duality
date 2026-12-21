import CubicalRawSigmaEta
import CubicalRawPathEtaRegistry

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

namespace ConversionRequirement

variable {I : Type u} (requests : I → ConversionRequirement)

/-- A registry extension can keep prior successful answers precisely at the requested keys
where those answers already select the required native isomorphisms. -/
def OldAnswersAgree (base : Conversions) : Prop :=
  ∀ i (answer : (requests i).key.Answer), base.readKey (requests i).key = some answer → answer = (requests i).answer

theorem install_extends_of_agree (base : Conversions) (coherent : Coherent requests) (agree : OldAnswersAgree requests base) :
    base.Extends (install requests base) := by
  intro key answer accepted
  classical
  by_cases used : ∃ index, (requests index).key = key
  · obtain ⟨index, rfl⟩ := used
    exact (install_satisfies requests base coherent index).trans (congrArg some (agree index answer accepted).symm)
  · exact (install_retains requests base key fun index same => used ⟨index, same⟩).trans accepted

theorem conservative_installation_iff (base : Conversions) (coherent : Coherent requests) :
    (∃ next, base.Extends next ∧ Satisfied requests next ∧ Retains requests base next) ↔ OldAnswersAgree requests base := by
  constructor
  · rintro ⟨next, preserves, satisfied, _⟩ index answer accepted
    exact Option.some.inj ((preserves (requests index).key accepted).symm.trans (satisfied index))
  · intro agrees
    exact ⟨install requests base, install_extends_of_agree requests base coherent agrees,
      install_satisfies requests base coherent, install_retains requests base⟩

/-- A registry entry asking for literal identity at a formed type. -/
structure IdentityFormation (context : Presheaf.{0}) where
  type : Small context
  form : Derivation context type

namespace IdentityFormation

variable {context : Presheaf.{0}}

def requirement (formed : IdentityFormation context) : ConversionRequirement :=
  ⟨⟨context, formed.type, formed.type, formed.form, formed.form⟩, FibrantIso.identity formed.type⟩

private theorem coherent_pair {first next : IdentityFormation context} (same : first.requirement.key = next.requirement.key) :
    (same ▸ first.requirement.answer : next.requirement.key.Answer) = next.requirement.answer := by
  cases first with
  | mk before source =>
    cases next with
    | mk after target =>
      change (⟨context, before, before, source, source⟩ : ConversionKey) =
        ⟨context, after, after, target, target⟩ at same
      have typeEq : before = after := eq_of_heq ((ConversionKey.mk.injEq ..).mp same).2.1
      subst after
      have formEq : source = target := eq_of_heq ((ConversionKey.mk.injEq ..).mp same).2.2.2.1
      subst target
      rfl

theorem coherent (forms : I → IdentityFormation context) : Coherent (fun i => (forms i).requirement) :=
  fun _ _ same => coherent_pair same

end IdentityFormation

end ConversionRequirement

namespace SelectedArgument

variable {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
variable {form : Derivation context type} {term : Raw scope} {base next : Conversions}

private theorem retained_choice (selected : SelectedArgument base form term) (keeps : base.Extends next) :
    selected.inferred.coerceTo next form = some selected.checked := by
  have ascribed : Elaborates base (.ascribe form term) ⟨type, selected.checked⟩ :=
    .ascribe form selected.read selected.chosen
  have retained := ascribed.extendConversionRegistry keeps
  have typed := selected.read.extendConversionRegistry keeps
  cases retained with
  | ascribe _ read choice =>
    rw [typed.unique read]
    exact choice

/-- Preserve the selected dependent member when extending the conversion registry. -/
def extendConversionRegistry (selected : SelectedArgument base form term) (keeps : base.Extends next) :
    SelectedArgument next form term :=
  ⟨selected.inferred, selected.checked, selected.read.extendConversionRegistry keeps, selected.retained_choice keeps⟩

end SelectedArgument

namespace Raw.SigmaEta

open ConversionRequirement (IdentityFormation)

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {domain : Small context} {codomain : Small domain.family.total}

inductive ProjectionSlot where
  | first
  | second

def projectionFormations (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (pair : Section (domain.sigma codomain)) : ProjectionSlot → IdentityFormation context
  | .first => ⟨domain, head⟩
  | .second => ⟨codomain.reindex (sigmaFirst pair).member, .pull tail (sigmaFirst pair).member⟩

def requests (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (pair : Section (domain.sigma codomain)) (slot : ProjectionSlot) : ConversionRequirement :=
  (projectionFormations head tail pair slot).requirement

theorem queries_iff_satisfied (registry : Conversions) (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) (pair : Section (domain.sigma codomain)) :
    Queries registry head tail pair ↔ ConversionRequirement.Satisfied (requests head tail pair) registry := by
  constructor
  · intro offered slot
    cases slot with
    | first => exact offered.first
    | second => exact offered.second
  · intro offered
    exact ⟨offered .first, offered .second⟩

/-- Register the two exact identity lookups of the Σ η expansion, using the actual selected first projection. -/
noncomputable def install (base : Conversions) (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) (pair : Section (domain.sigma codomain)) : Conversions :=
  ConversionRequirement.install (requests head tail pair) base

theorem install_queries (base : Conversions) (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) (pair : Section (domain.sigma codomain)) :
    Queries (install base head tail pair) head tail pair :=
  (queries_iff_satisfied _ head tail pair).mpr
    (ConversionRequirement.install_satisfies _ base (IdentityFormation.coherent (projectionFormations head tail pair)))

theorem install_extends (base : Conversions) (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) (pair : Section (domain.sigma codomain))
    (agrees : ConversionRequirement.OldAnswersAgree (requests head tail pair) base) : base.Extends (install base head tail pair) :=
  ConversionRequirement.install_extends_of_agree _ base (IdentityFormation.coherent (projectionFormations head tail pair)) agrees

theorem admits_conservatively_iff (base : Conversions) (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) (pair : Section (domain.sigma codomain)) :
    (∃ next, base.Extends next ∧ Queries next head tail pair ∧ ConversionRequirement.Retains (requests head tail pair) base next) ↔
      ConversionRequirement.OldAnswersAgree (requests head tail pair) base := by
  simp only [queries_iff_satisfied]
  exact ConversionRequirement.conservative_installation_iff _ base (IdentityFormation.coherent (projectionFormations head tail pair))

/-- The original Σ conversion and its exact typed ascription survive the installation. -/
theorem install_recheck {base : Conversions} (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    {term : Raw scope} (selected : SelectedArgument base (.sigma head tail) term)
    (agrees : ConversionRequirement.OldAnswersAgree (requests head tail selected.checked.member) base) :
    let next := install base head tail selected.checked.member
    ∃ result, Elaborates next (expansion head tail term) result ∧
      Elaborates next (.ascribe (.sigma head tail) term) ⟨domain.sigma codomain, selected.checked⟩ ∧
      result.inferredMember = (⟨domain.sigma codomain, selected.checked⟩ : Typed scope).inferredMember := by
  let moved := selected.extendConversionRegistry (install_extends base head tail selected.checked.member agrees)
  obtain ⟨result, expanded, same⟩ := recheck head tail moved (install_queries base head tail selected.checked.member)
  exact ⟨result, expanded, .ascribe (.sigma head tail) moved.read moved.chosen, same⟩

theorem install_infer {base : Conversions} (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    {term : Raw scope} (selected : SelectedArgument base (.sigma head tail) term)
    (agrees : ConversionRequirement.OldAnswersAgree (requests head tail selected.checked.member) base) :
    let next := install base head tail selected.checked.member
    ∃ result, (expansion head tail term).infer next = some result ∧
      (Raw.ascribe (.sigma head tail) term).infer next = some ⟨domain.sigma codomain, selected.checked⟩ ∧
      result.inferredMember = (⟨domain.sigma codomain, selected.checked⟩ : Typed scope).inferredMember := by
  obtain ⟨result, expansionRead, ascription, same⟩ := install_recheck head tail selected agrees
  exact ⟨result, (Raw.infer_iff _ _ _).mpr expansionRead, (Raw.infer_iff _ _ _).mpr ascription, same⟩

private def projectionComparisonFormations (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (pair : Section (domain.sigma codomain)) : Option ProjectionSlot → IdentityFormation context
  | none => ⟨domain.sigma codomain, .sigma head tail⟩
  | some slot => projectionFormations head tail pair slot

def projectionComparisonRequests (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (pair : Section (domain.sigma codomain)) (slot : Option ProjectionSlot) : ConversionRequirement :=
  (projectionComparisonFormations head tail pair slot).requirement

/-- The projection-after-η check also uses an identity comparison at the expanded sum itself. -/
noncomputable def installForProjections (base : Conversions) (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) (pair : Section (domain.sigma codomain)) : Conversions :=
  ConversionRequirement.install (projectionComparisonRequests head tail pair) base

theorem installForProjections_extends (base : Conversions) (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) (pair : Section (domain.sigma codomain))
    (agrees : ConversionRequirement.OldAnswersAgree (projectionComparisonRequests head tail pair) base) :
    base.Extends (installForProjections base head tail pair) :=
  ConversionRequirement.install_extends_of_agree _ base
    (IdentityFormation.coherent (projectionComparisonFormations head tail pair)) agrees

theorem installForProjections_queries (base : Conversions) (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) (pair : Section (domain.sigma codomain)) :
    let next := installForProjections base head tail pair
    Queries next head tail pair ∧ next.query (.sigma head tail) (.sigma head tail) =
      some (FibrantIso.identity (domain.sigma codomain)) := by
  have found := ConversionRequirement.install_satisfies (projectionComparisonRequests head tail pair) base
    (IdentityFormation.coherent (projectionComparisonFormations head tail pair))
  exact ⟨⟨found (some .first), found (some .second)⟩, found none⟩

theorem install_recheck_projections {base : Conversions} (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) {term : Raw scope} (selected : SelectedArgument base (.sigma head tail) term)
    (agrees : ConversionRequirement.OldAnswersAgree (projectionComparisonRequests head tail selected.checked.member) base) :
    let next := installForProjections base head tail selected.checked.member
    ∃ leftFirst rightFirst leftSecond rightSecond,
      Elaborates next (.first head tail (expansion head tail term)) leftFirst ∧
      Elaborates next (.first head tail term) rightFirst ∧ leftFirst.inferredMember = rightFirst.inferredMember ∧
      Elaborates next (.second head tail (expansion head tail term)) leftSecond ∧
      Elaborates next (.second head tail term) rightSecond ∧ leftSecond.inferredMember = rightSecond.inferredMember := by
  let moved := selected.extendConversionRegistry (installForProjections_extends base head tail selected.checked.member agrees)
  have offers := installForProjections_queries base head tail selected.checked.member
  exact recheck_projections head tail moved offers.1 offers.2

/-- At a visible Σ formation the same installation also rechecks the unannotated original term. -/
theorem install_recheck_visible {base : Conversions} (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    {term : Raw scope} (input : TypedAt scope (domain.sigma codomain))
    (accepted : Elaborates base term ⟨domain.sigma codomain, input⟩) (formed : input.derivation.formation = .sigma head tail)
    (agrees : ConversionRequirement.OldAnswersAgree (projectionComparisonRequests head tail input.member) base) :
    let next := installForProjections base head tail input.member
    ∃ result, Elaborates next (expansion head tail term) result ∧ Elaborates next term ⟨domain.sigma codomain, input⟩ ∧
      result.inferredMember = (⟨domain.sigma codomain, input⟩ : Typed scope).inferredMember := by
  have retained := accepted.extendConversionRegistry (installForProjections_extends base head tail input.member agrees)
  have offers := installForProjections_queries base head tail input.member
  obtain ⟨result, expanded, exactRead⟩ := recheck_visible head tail input retained formed offers.2 offers.1
  exact ⟨result, expanded, retained, exactRead⟩

end Raw.SigmaEta

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
