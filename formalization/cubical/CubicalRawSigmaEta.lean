import CubicalRawOrdinaryReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.SigmaEta

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {domain : Small context} {codomain : Small domain.family.total}

/-- Rebuild the written pair from two actual projections of the original source. -/
def expansion (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (term : Raw scope) : Raw scope :=
  .pair head tail (.first head tail term) (.second head tail term)

/-- Each projection is checked again at its own formation. The second query is made in
the actual dependent fibre over the first projection of the selected pair. -/
structure Queries (registry : Conversions) (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) (pair : Section (domain.sigma codomain)) : Prop where
  first : registry.query head head = some (FibrantIso.identity domain)
  second : registry.query (.pull tail (sigmaFirst pair).member) (.pull tail (sigmaFirst pair).member) =
    some (FibrantIso.identity (codomain.reindex (sigmaFirst pair).member))

private theorem identity_reads {type : Small context} (member : Section type) :
    convert (FibrantIso.identity type) member = member :=
  section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)

private def retain (source : Typed scope) (form : Derivation context source.type) : TypedAt scope source.type :=
  ⟨source.checked.member, (identity_reads source.checked.member) ▸
    .convert form (FibrantIso.identity source.type) source.checked.derivation⟩

private theorem retain_selected (source : Typed scope) (form : Derivation context source.type) (registry : Conversions)
    (offer : registry.query source.checked.derivation.formation form = some (FibrantIso.identity source.type)) :
    source.coerceTo registry form = some (retain source form) := by
  apply (source.coerceTo_exact registry form _).mpr
  refine ⟨_, offer, ?_⟩
  have castChecked {before after : Section source.type} (same : before = after) (checked : Judgement scope before) :
      (⟨after, same ▸ checked⟩ : TypedAt scope source.type) = ⟨before, checked⟩ := by
    subst after
    rfl
  exact castChecked (identity_reads source.checked.member)
    (.convert form (FibrantIso.identity source.type) source.checked.derivation)

private theorem checked_formation {type : Small context} {registry : Conversions} {source : Typed scope}
    {form : Derivation context type} {selected : TypedAt scope type}
    (choice : source.coerceTo registry form = some selected) : selected.derivation.formation = form := by
  obtain ⟨_, _, rfl⟩ := (source.coerceTo_exact registry form selected).mp choice
  rfl

/-- Raw dependent Σ η compares the pair of actual projections with the single original
operand at the chosen Σ formation. The original coercion is retained and need not be identity. -/
theorem recheck {registry : Conversions} (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) {term : Raw scope}
    (selected : SelectedArgument registry (.sigma head tail) term)
    (queries : Queries registry head tail selected.checked.member) :
    ∃ result, Elaborates registry (expansion head tail term) result ∧
      result.inferredMember = (⟨domain.sigma codomain, selected.checked⟩ : Typed scope).inferredMember := by
  let first := Typed.first head selected.checked
  let next := Typed.second tail selected.checked
  let secondFormation := Derivation.pull tail (sigmaFirst selected.checked.member).member
  let firstChecked : TypedAt scope domain := retain first head
  let secondChecked : TypedAt scope (codomain.reindex (sigmaFirst selected.checked.member).member) := retain next secondFormation
  have firstRead : Elaborates registry (.first head tail term) first := .first head tail selected.read selected.chosen
  have secondRead : Elaborates registry (.second head tail term) next := .second head tail selected.read selected.chosen
  have firstChosen : first.coerceTo registry head = some firstChecked := retain_selected first head registry queries.first
  have secondChosen : next.coerceTo registry secondFormation = some secondChecked :=
    retain_selected next secondFormation registry queries.second
  refine ⟨_, .pair head tail firstRead secondRead firstChosen secondChosen, ?_⟩
  change InferredMember.mk (domain.sigma codomain)
      (pairTerm (sigmaFirst selected.checked.member) (sigmaSecond selected.checked.member))
      (.sigma firstChecked.derivation.formation tail) =
    ⟨domain.sigma codomain, selected.checked.member, selected.checked.derivation.formation⟩
  exact (congrArg (fun form : Derivation context domain =>
      InferredMember.mk (domain.sigma codomain) (pairTerm (sigmaFirst selected.checked.member) (sigmaSecond selected.checked.member))
        (.sigma form tail)) (checked_formation firstChosen)).trans
    ((congrArg (fun member => InferredMember.mk (domain.sigma codomain) member (.sigma head tail))
      (section_eq_of_member (sigma_eta selected.checked.member))).trans
      (congrArg (InferredMember.mk (domain.sigma codomain) selected.checked.member) (checked_formation selected.chosen).symm))

/-- The two independently checked raw terms agree on the complete dependent formation and member. -/
theorem readings_eq {registry : Conversions} (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) {term : Raw scope}
    (selected : SelectedArgument registry (.sigma head tail) term)
    (queries : Queries registry head tail selected.checked.member) {left right : Typed scope}
    (leftRead : Elaborates registry (expansion head tail term) left)
    (rightRead : Elaborates registry (.ascribe (.sigma head tail) term) right) :
    left.inferredMember = right.inferredMember := by
  have ascribed : Elaborates registry (.ascribe (.sigma head tail) term) ⟨domain.sigma codomain, selected.checked⟩ :=
    .ascribe (.sigma head tail) selected.read selected.chosen
  obtain ⟨built, builtRead, same⟩ := recheck head tail selected queries
  rw [leftRead.unique builtRead, rightRead.unique ascribed]
  exact same

/-- At an already visible Σ formation with its literal identity offer, the written expansion
reads exactly as the unannotated original. -/
theorem recheck_visible {registry : Conversions} (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) {term : Raw scope} (input : TypedAt scope (domain.sigma codomain))
    (accepted : Elaborates registry term ⟨domain.sigma codomain, input⟩)
    (formed : input.derivation.formation = .sigma head tail)
    (sumIdentity : registry.query (.sigma head tail) (.sigma head tail) = some (FibrantIso.identity (domain.sigma codomain)))
    (queries : Queries registry head tail input.member) :
    ∃ result, Elaborates registry (expansion head tail term) result ∧
      result.inferredMember = (⟨domain.sigma codomain, input⟩ : Typed scope).inferredMember := by
  let original : Typed scope := ⟨domain.sigma codomain, input⟩
  let converted := retain original (.sigma head tail)
  have identityOffer : registry.query original.checked.derivation.formation (.sigma head tail) =
      some (FibrantIso.identity (domain.sigma codomain)) := by
    change registry.query input.derivation.formation (.sigma head tail) = _
    rw [formed]
    exact sumIdentity
  let selected : SelectedArgument registry (.sigma head tail) term :=
    ⟨original, converted, accepted, retain_selected original (.sigma head tail) registry identityOffer⟩
  obtain ⟨result, built, same⟩ := recheck head tail selected queries
  refine ⟨result, built, same.trans ?_⟩
  exact congrArg (InferredMember.mk (domain.sigma codomain) input.member)
    ((checked_formation selected.chosen).trans formed.symm)

private theorem select_identity_from_reading {type : Small context} {registry : Conversions}
    (input : Typed scope) (form : Derivation context type) (member : Section type)
    (observed : input.inferredMember = ⟨type, member, form⟩)
    (identity : registry.query form form = some (FibrantIso.identity type)) :
    ∃ checked, input.coerceTo registry form = some checked ∧ checked.member = member := by
  let canonical : InferredMember context := ⟨type, member, form⟩
  have projection : (input.coerceTo registry form).map TypedAt.member =
      (registry.query input.inferredMember.formation form).map (fun iso => convert iso input.inferredMember.member) := by
    unfold Typed.coerceTo
    rw [Option.map_map]
    rfl
  have atCanonical :
      (registry.query input.inferredMember.formation form).map (fun iso => convert iso input.inferredMember.member) =
        (registry.query canonical.formation form).map (fun iso => convert iso canonical.member) :=
    congrArg (fun read => (registry.query read.formation form).map fun iso => convert iso read.member) observed
  have exactRead : (registry.query canonical.formation form).map (fun iso => convert iso canonical.member) =
      some member := by
    change (registry.query form form).map (fun iso => convert iso member) = _
    rw [identity, Option.map_some, identity_reads]
  exact Option.map_eq_some_iff.mp (projection.trans (atCanonical.trans exactRead))

/-- Both actual projections can be checked before or after the η expansion. The second
projection has the same complete dependent fibre over the two literally equal first sections. -/
theorem recheck_projections {registry : Conversions} (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) {term : Raw scope}
    (selected : SelectedArgument registry (.sigma head tail) term)
    (queries : Queries registry head tail selected.checked.member)
    (sumIdentity : registry.query (.sigma head tail) (.sigma head tail) = some (FibrantIso.identity (domain.sigma codomain))) :
    ∃ leftFirst rightFirst leftSecond rightSecond,
      Elaborates registry (.first head tail (expansion head tail term)) leftFirst ∧
      Elaborates registry (.first head tail term) rightFirst ∧ leftFirst.inferredMember = rightFirst.inferredMember ∧
      Elaborates registry (.second head tail (expansion head tail term)) leftSecond ∧
      Elaborates registry (.second head tail term) rightSecond ∧ leftSecond.inferredMember = rightSecond.inferredMember := by
  obtain ⟨expanded, expandedRead, sameReading⟩ := recheck head tail selected queries
  have readSum : expanded.inferredMember = ⟨domain.sigma codomain, selected.checked.member, .sigma head tail⟩ :=
    sameReading.trans (congrArg (InferredMember.mk (domain.sigma codomain) selected.checked.member)
      (checked_formation selected.chosen))
  obtain ⟨checked, choice, sameMember⟩ :=
    select_identity_from_reading expanded (.sigma head tail) selected.checked.member readSum sumIdentity
  refine ⟨_, _, _, _, .first head tail expandedRead choice, .first head tail selected.read selected.chosen, ?_,
    .second head tail expandedRead choice, .second head tail selected.read selected.chosen, ?_⟩
  · exact congrArg (fun value : Section (domain.sigma codomain) => InferredMember.mk domain (sigmaFirst value) head) sameMember
  · exact congrArg (fun value : Section (domain.sigma codomain) =>
      InferredMember.mk _ (sigmaSecond value) (.pull tail (sigmaFirst value).member)) sameMember

private def pullObservation {target : Presheaf.{0}} (change : Map target context) (original : InferredMember context) :
    InferredMember target := ⟨_, original.member.pull change, .pull original.formation change⟩

/-- Any further written mixed substitution rechecks both η terms and retains their common observation. -/
theorem recheck_mixed {registry : Conversions} (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) {term : Raw scope}
    (selected : SelectedArgument registry (.sigma head tail) term)
    (queries : Queries registry head tail selected.checked.member) {target : Presheaf.{0}}
    (targetScope : Telescope target targetCount) {change : Map target context} (written : Code target scope change) :
    ∃ left right, Elaborates registry (.substitute targetScope written (expansion head tail term)) left ∧
      Elaborates registry (.substitute targetScope written (.ascribe (.sigma head tail) term)) right ∧
      left.inferredMember = right.inferredMember := by
  obtain ⟨value, built, same⟩ := recheck head tail selected queries
  exact ⟨_, _, .substitute targetScope written built,
    .substitute targetScope written (.ascribe (.sigma head tail) selected.read selected.chosen),
    congrArg (pullObservation change) same⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.SigmaEta
