import CubicalLexicalConversionRequirements
import CubicalParameterAscriptionChains

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

/-- A choice of canonical representative that retains every actual
fibrant type index. The fibre of the normalization map determines
which pairs of written query keys must select the same certificate. -/
structure FormationCanonicalization where
  normalize : ∀ {context : Presheaf.{0}} {type : Small context}, Derivation context type → Derivation context type
  idempotent : ∀ {context : Presheaf.{0}} {type : Small context} (form : Derivation context type),
    normalize (normalize form) = normalize form

namespace FormationCanonicalization

variable (canonical : FormationCanonicalization)

def Respects (registry : Conversions) : Prop :=
  ∀ {context : Presheaf.{0}} {before after : Small context}
    {source source' : Derivation context before} {target target' : Derivation context after},
    canonical.normalize source = canonical.normalize source' →
      canonical.normalize target = canonical.normalize target' → registry.query source target = registry.query source' target'

/-- Finite typed closure of successful queries under changes of
canonical representatives and exact composition of the selected maps. -/
inductive Closure (registry : Conversions) {context : Presheaf.{0}} :
    {before after : Small context} → Derivation context before → Derivation context after → FibrantIso before after → Prop
  | registered {before after} {source : Derivation context before} {target : Derivation context after}
      {answer : FibrantIso before after} (chosen : registry.query source target = some answer) :
      Closure registry source target answer
  | replace {before after} {source nextSource : Derivation context before}
      {target nextTarget : Derivation context after} {answer : FibrantIso before after}
      (sameSource : canonical.normalize source = canonical.normalize nextSource)
      (sameTarget : canonical.normalize target = canonical.normalize nextTarget)
      (prior : Closure registry source target answer) : Closure registry nextSource nextTarget answer
  | compose {before middle after} {source : Derivation context before} {tip : Derivation context middle}
      {target : Derivation context after} {first : FibrantIso before middle} {next : FibrantIso middle after}
      (left : Closure registry source tip first) (right : Closure registry tip target next) :
      Closure registry source target (first.thenIso next)

variable {canonical}

theorem Closure.forced {registry receiver : Conversions} (retains : registry.Extends receiver)
    (invariant : canonical.Respects receiver) (closed : receiver.Composes) {context : Presheaf.{0}}
    {before after : Small context} {source : Derivation context before} {target : Derivation context after}
    {answer : FibrantIso before after} (path : canonical.Closure registry source target answer) :
    receiver.query source target = some answer := by
  induction path with
  | registered chosen => exact retains ⟨_, _, _, _, _⟩ chosen
  | replace left right _ accepted => exact (invariant left right).symm.trans accepted
  | compose _ _ left right => exact closed left right

variable (canonical)

def Compatible (registry : Conversions) : Prop :=
  ∀ {context : Presheaf.{0}} {before after : Small context}
    {source : Derivation context before} {target : Derivation context after} {first next : FibrantIso before after},
    canonical.Closure registry source target first → canonical.Closure registry source target next → first = next

private noncomputable def choose {Answer : Type u} (generated : Answer → Prop) : Option Answer := by
  classical
  exact if paths : ∃ answer, generated answer then some (Classical.choose paths) else none

noncomputable def completion (registry : Conversions) : Conversions where
  query source target := choose (canonical.Closure registry (canonical.normalize source) (canonical.normalize target))

theorem completion_respects (registry : Conversions) : canonical.Respects (canonical.completion registry) := by
  intro _ _ _ _ _ _ _ source target
  simp only [completion, source, target]

variable {canonical}

theorem completion_exact {registry : Conversions} (compatible : canonical.Compatible registry)
    {context : Presheaf.{0}} {before after : Small context}
    {source : Derivation context before} {target : Derivation context after} {answer : FibrantIso before after} :
    (canonical.completion registry).query source target = some answer ↔ canonical.Closure registry source target answer := by
  classical
  have left := canonical.idempotent source
  have right := canonical.idempotent target
  simp only [completion, choose]
  split
  · rename_i paths
    constructor
    · intro chosen
      exact .replace left right (Option.some.inj chosen ▸ Classical.choose_spec paths)
    · intro path
      exact congrArg some (compatible (Classical.choose_spec paths) (.replace left.symm right.symm path))
  · rename_i missing
    constructor
    · intro impossible
      cases impossible
    · intro path
      exact (missing ⟨answer, .replace left.symm right.symm path⟩).elim

theorem completion_extends {registry : Conversions} (compatible : canonical.Compatible registry) :
    registry.Extends (canonical.completion registry) := by
  intro key answer accepted
  exact (completion_exact compatible).mpr (.registered accepted)

theorem completion_composes {registry : Conversions} (compatible : canonical.Compatible registry) :
    (canonical.completion registry).Composes := by
  intro _ _ _ _ _ _ _ _ _ first next
  exact (completion_exact compatible).mpr (.compose ((completion_exact compatible).mp first)
    ((completion_exact compatible).mp next))

theorem completion_least {registry receiver : Conversions} (compatible : canonical.Compatible registry)
    (retains : registry.Extends receiver) (invariant : canonical.Respects receiver) (closed : receiver.Composes) :
    (canonical.completion registry).Extends receiver := by
  intro key answer checked
  exact ((completion_exact compatible).mp checked).forced retains invariant closed

theorem exists_completion_iff (registry : Conversions) :
    (∃ receiver, registry.Extends receiver ∧ canonical.Respects receiver ∧ receiver.Composes) ↔
      canonical.Compatible registry := by
  constructor
  · rintro ⟨receiver, retains, invariant, closed⟩ _ _ _ _ _ _ _ first next
    exact Option.some.inj ((first.forced retains invariant closed).symm.trans (next.forced retains invariant closed))
  · intro compatible
    exact ⟨canonical.completion registry, completion_extends compatible, canonical.completion_respects registry,
      completion_composes compatible⟩

end FormationCanonicalization

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
