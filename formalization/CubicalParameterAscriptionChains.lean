import CubicalParameterIntroductionReduction
import CubicalContextualMixedPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NatCubical.SimpleFunctions (ReductionJoin)

/-- A registry is closed under composition when a two-step accepted
conversion is also offered directly, using exactly the composed map
and its verified Kan preservation. -/
def Conversions.Composes (registry : Conversions) : Prop :=
  ∀ {context : Presheaf.{0}} {first middle after : Small context}
    {source : Derivation context first} {tip : Derivation context middle} {target : Derivation context after}
    {left : FibrantIso first middle} {right : FibrantIso middle after},
    registry.query source tip = some left → registry.query tip target = some right →
      registry.query source target = some (left.thenIso right)

namespace ParameterRaw

theorem AdministrativeRootStep.fusion_of_acceptance {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (composes : registry.Composes)
    {middle after : Small context} {inner : Derivation context middle} {outer : Derivation context after}
    {base : ParameterRaw scope} {input : Typed scope}
    (accepted : ParameterElaborates registry (.ascribe outer (.ascribe inner base)) input) :
    AdministrativeRootStep registry (.ascribe outer (.ascribe inner base)) (.ascribe outer base) := by
  cases accepted with
  | ascribe _ staged lastFit =>
    cases staged with
    | ascribe _ checked firstFit =>
      rename_i final read actual
      obtain ⟨first, chosenFirst, _⟩ := (read.coerceTo_exact registry inner actual).mp firstFit
      have actualFormation := Typed.selected_formation firstFit
      obtain ⟨last, chosenLast, _⟩ := (Typed.coerceTo_exact _ registry outer final).mp lastFit
      have secondCheck : registry.query inner outer = some last := by
        change registry.query actual.derivation.formation outer = some last at chosenLast
        rwa [actualFormation] at chosenLast
      exact .fuseAscriptions inner outer base read checked first last chosenFirst secondCheck
        (composes chosenFirst secondCheck)

/-- A list of written ascriptions, with its outermost annotation
first. All annotations are in the same actual scope. -/
def ascriptionChain {context : Presheaf.{0}} {scope : Telescope context count} :
    List ((type : Small context) × Derivation context type) → ParameterRaw scope → ParameterRaw scope
  | [], base => base
  | form :: rest, base => .ascribe form.2 (ascriptionChain rest base)

theorem ascriptionChain_fuses {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (composes : registry.Composes)
    (outer : (type : Small context) × Derivation context type)
    (rest : List ((type : Small context) × Derivation context type)) (base : ParameterRaw scope) :
    ∀ {input : Typed scope}, ParameterElaborates registry (ascriptionChain (outer :: rest) base) input →
      IntroductionSteps registry (ascriptionChain (outer :: rest) base) (.ascribe outer.2 base) := by
  induction rest with
  | nil =>
    intro _ _
    exact .refl _
  | cons middle rest ih =>
    intro input accepted
    have nested : ParameterElaborates registry
        (.ascribe outer.2 (.ascribe middle.2 (ascriptionChain rest base))) input := accepted
    have head := AdministrativeRootStep.fusion_of_acceptance composes nested
    obtain ⟨_, shorter, _⟩ := head.preserve nested
    exact .more (.root (.inl (.inr head))) (ih shorter)

/-- The critical overlap of two fusion contractions sharing the
middle ascription joins literally at the direct outer annotation. -/
theorem adjacent_fusions_join {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (composes : registry.Composes)
    {A B C : Small context} {inner : Derivation context A} {middle : Derivation context B}
    {outer : Derivation context C} {base : ParameterRaw scope} {input : Typed scope}
    (accepted : ParameterElaborates registry (.ascribe outer (.ascribe middle (.ascribe inner base))) input) :
    ReductionJoin (IntroductionStep registry)
      (.ascribe outer (.ascribe inner base)) (.ascribe outer (.ascribe middle base)) := by
  let fuseOuter := AdministrativeRootStep.fusion_of_acceptance composes accepted
  obtain ⟨_, leftRead, _⟩ := fuseOuter.preserve accepted
  have atBody : ∃ reading, ParameterElaborates registry (.ascribe middle (.ascribe inner base)) reading := by
    cases accepted with
    | ascribe _ child _ => exact ⟨_, child⟩
  obtain ⟨_, bodyRead⟩ := atBody
  let fuseInner := AdministrativeRootStep.fusion_of_acceptance composes bodyRead
  have innerStep : IntroductionStep registry
      (.ascribe outer (.ascribe middle (.ascribe inner base))) (.ascribe outer (.ascribe middle base)) :=
    .ascribe outer (.root (.inl (.inr fuseInner)))
  obtain ⟨_, rightRead, _⟩ := innerStep.preserve (introduction_preserves registry) accepted
  exact ⟨.ascribe outer base,
    .single (.root (.inl (.inr (AdministrativeRootStep.fusion_of_acceptance composes leftRead)))),
    .single (.root (.inl (.inr (AdministrativeRootStep.fusion_of_acceptance composes rightRead))))⟩

end ParameterRaw

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
