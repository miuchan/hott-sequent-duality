import SyntacticCwFHoTTJudgmentalContractibleDisplay
import SyntacticCwFHoTTJudgmentalSourceMappingPaths

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)

variable {B X Y Z : TelescopeContext}

/-- The projection of every existing pullback is a whole-context weak
    equivalence. Display presentations separately ensure existence. -/
def WeakUnderPullback (p : Arrow X B) : Prop :=
  ∀ {Z : TelescopeContext} (along : Arrow Z B) (square : Pullback (D := category) along p), Weak square.left

namespace WeakUnderPullback

variable {p : Arrow X B}

theorem weak (stable : WeakUnderPullback p) : Weak p :=
  stable (category.id B) (swapPullback (identityPullback (D := category) p))

/-- The stability certificate survives another arbitrary base change by
    pasting the two original quotiented pullback squares. -/
theorem reindex (stable : WeakUnderPullback p) {u : Arrow Y B}
    (base : Pullback (D := category) u p) : WeakUnderPullback base.left := by
  intro Z v further
  exact stable (comp v u) (swapPullback (pastePullbacks (swapPullback base) (swapPullback further)))

/-- A composite of stably weak displayed arrows is stably weak. Both
    displayed pullbacks are taken at the actual reindexed base. -/
theorem compose {first : Arrow X Y} {next : Arrow Y B}
    (firstDisplay : PresentedDisplay first) (nextDisplay : PresentedDisplay next)
    (firstStable : WeakUnderPullback first) (nextStable : WeakUnderPullback next) :
    WeakUnderPullback (comp first next) := by
  intro Z along shown
  let outer := (nextDisplay.pullback along).square
  let inner := (firstDisplay.pullback outer.right).square
  let pasted := pastePullbacks outer inner
  have combined : Weak pasted.left :=
    (weak_two_of_three inner.left outer.left).1 (firstStable outer.right inner) (nextStable along outer)
  let compared := comparePullbacks shown pasted
  have aligned : Weak (comp compared.forward pasted.left) :=
    (weak_two_of_three compared.forward pasted.left).1
      (actualContextualPathObjects.weak_of_iso compared.inverse) combined
  exact compared.readsLeft ▸ aligned

theorem contractible (A : TypeAt B) (contraction : DisplayContraction A) :
    WeakUnderPullback (classOf (project A)) :=
  fun along square => contraction.pullback_weak along square

end WeakUnderPullback

namespace SourceMappingPath

/-- For the actual strict factorization, the incoming graph is weak
    exactly when its displayed retraction is weak. -/
theorem incoming_weak_iff_source_weak {f : Arrow X Y} (selected : SourceMappingPath f) :
    Weak selected.incoming ↔ Weak selected.square.left := by
  have weakIdentity : Weak (category.id X) :=
    actualContextualPathObjects.weak_of_iso ⟨category.id X, category.id_then _, category.id_then _⟩
  have retractWeak : Weak (comp selected.incoming selected.square.left) :=
    selected.incoming_source.symm ▸ weakIdentity
  let close := weak_two_of_three selected.incoming selected.square.left
  exact ⟨fun incoming => close.2.1 incoming retractWeak, fun source => close.2.2 source retractWeak⟩

/-- Stability of the original source path projection would supply the
    weak incoming leg at every actual quotient substitution. -/
theorem incoming_weak_of_source_stability {f : Arrow X Y} (selected : SourceMappingPath f)
    (stable : WeakUnderPullback (contextualPath Y).source) : Weak selected.incoming :=
  selected.incoming_weak_iff_source_weak.mpr (stable f selected.square)

end SourceMappingPath
end SyntacticCwF.HoTTComprehension.Judgmental
