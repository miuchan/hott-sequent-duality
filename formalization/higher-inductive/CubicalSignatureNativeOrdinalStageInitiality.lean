import CubicalSignatureNativeOrdinalCompletionComparison
import CubicalSignatureLocalizedInitialCone

namespace NatCubical.Glue.Sections.SignatureNativeOrdinalStageInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Algebra Stage StageMap Move Preserves Signature)
open SignatureNativeOrdinalCompletionComparison (Completion)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative
  (extend extend_preserves extend_after extend_unique)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A} (base : Stage theory)

/-- A strict target algebra carrying the whole original partial stage. -/
structure Under where
  algebra : Algebra theory
  stage : StageMap theory base algebra

namespace Under

variable {base}

abbrev Hom (source target : Under base) :=
  {f : Move source.algebra.carrier target.algebra.carrier // Preserves theory source.algebra target.algebra f ∧
    source.stage.after.val.thenMap f.val = target.stage.after.val}

/-- Retaining the attached carrier also retains the map on the original
    seed, by the two actual stage equations. -/
theorem reads_before {source target : Under base} (f : Hom source target) :
    source.stage.before.val.thenMap f.val.val = target.stage.before.val :=
  (congrArg (fun map => map.thenMap f.val.val) source.stage.onSeed).symm.trans
    ((congrArg base.inclusion.val.thenMap f.property.2).trans target.stage.onSeed)

end Under

/-- Strict algebra maps under a common, already interpreted stage. -/
def category : SortCategory where
  Obj := Under base
  Hom := Under.Hom
  id X := ⟨Move.id X.algebra.carrier, Preserves.identity X.algebra, rfl⟩
  thenDo f g := ⟨f.val.thenDo g.val, Preserves.thenDo f.property.1 g.property.1,
    (congrArg (fun map => map.thenMap g.val.val) f.property.2).trans g.property.2⟩
  id_then _ := Subtype.ext rfl
  then_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

variable {base} (complete : Completion base)

def free : Under base := ⟨complete.algebra, complete.original⟩

/-- The chosen ordinal completion is initial among full strict models
    under their prescribed maps from the original stage. -/
def initial : Initial (D := category base) (free complete) where
  arrow target := ⟨extend complete.least complete.final target.stage,
    extend_preserves complete.least complete.final target.stage, extend_after complete.least complete.final target.stage⟩
  unique target other := Subtype.ext
    (extend_unique complete.least complete.final target.stage other.val other.property.1 other.property.2)

open GuardedCarrierReflection.Localization in
/-- The initial cone descends to ordinary localization, including at
    the original weak maps of the underlying recursive algebras. -/
def localizedInitial (marks : ∀ {X Y : Under base}, Under.Hom X Y → Prop) :
    Initial (D := GuardedCarrierReflection.Localization.category (D := category base) marks) (free complete) := by
  let D := category base
  let Q := includeMaps (D := D) marks
  let point := initial complete
  refine initialOfCone (D := D) marks (fun target => Q.map (point.arrow target)) (fun f => ?_) ?_
  · exact (Q.map_comp _ _).symm.trans (congrArg Q.map (point.unique _ _))
  · exact (congrArg Q.map (point.unique _ (D.id _)).symm).trans (Q.map_id _)

end
end NatCubical.Glue.Sections.SignatureNativeOrdinalStageInitiality
