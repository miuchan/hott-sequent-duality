import CubicalSignatureNativePrefixPathCompatibilityTests
import CubicalSignatureNativeCompatibilityWeakEquivalenceObstruction
import CubicalSignatureNativePrefixGeneratedUniformity

namespace NatCubical.Glue.Sections.SignatureNativePrefixPathCompatibilityExample

open SignatureNativeCompatibilityWeakEquivalenceObstruction
  (declaration endpoint sourceModel targetModel collapse collapse_marked source_empty target_inhabited)
open SignatureNativePrefixPathCompatibility (withPath withPathUniform includeStrict)
open SignatureNativePrefixPathCompatibilityTests (strictify)
open SignatureNativePrefixGeneratedUniformity (Native)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

noncomputable section

/-- The earlier obstruction becomes a genuinely marked map when the
    complete common-coordinate witness is retained. -/
def compatibleUniform : UniformFillers (over := (withPath (endpoint false) (endpoint true)).change collapse)
    Cofibrations.original :=
  let base := Native.ofMarked collapse (declaration.next.coreMarked collapse_marked)
  withPathUniform (endpoint false) (endpoint true) collapse base.index base.index
    (base.relative.compose (base.index.pullback (declaration.next.carrier.obj targetModel).projection.value))

private abbrev Target := (withPath (endpoint false) (endpoint true)).space targetModel
private abbrev Source := (withPath (endpoint false) (endpoint true)).space sourceModel

private def targetPoint (d : Nat) : Target.At d :=
  ((includeStrict (endpoint false) (endpoint true)).map targetModel).apply (target_inhabited d)

private def emptyWall (d : Nat) : Partial Source (Extent.empty d) where
  value _ shown := (Extent.empty_elim shown).elim
  natural _ _ shown _ := (Extent.empty_elim shown).elim
  congruent _ shown _ := (Extent.empty_elim shown).elim

private def filled (d : Nat) := compatibleUniform.lifts (Extent.empty d) (Extent.empty_allowed d) (targetPoint d)
  (emptyWall d) (fun _ shown => (Extent.empty_elim shown).elim)

/-- There is an actual path-compatible source above the old strict
    target in every cubical degree, with its full named witness. -/
def sourcePoint (d : Nat) : Source.At d := (filled d).value

theorem sourcePoint_reads (d : Nat) :
    ((withPath (endpoint false) (endpoint true)).change collapse).apply (sourcePoint d) = targetPoint d :=
  (filled d).over

/-- Strict rectification in the earlier source is impossible. The actual
    right endpoint expression fails even objectwise chosen original Kan. -/
theorem source_right_not_kan : ¬ Nonempty (Kan Cofibrations.original ((endpoint true).map sourceModel)) := by
  rintro ⟨chosen⟩
  exact source_empty ((strictify (endpoint false) (endpoint true) sourceModel chosen).apply (sourcePoint 0))

end
end NatCubical.Glue.Sections.SignatureNativePrefixPathCompatibilityExample
