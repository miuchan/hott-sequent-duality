import CubicalSignatureNativeRawRoofInitiality
import CubicalSignatureNativeKanLeftLifting

namespace NatCubical.Glue.Sections.SignatureNativeGuardedFieldAdjunction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow category forget adjoin TerminalFibres)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativeRawRoofInitiality (Step)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths}
  {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion)

/-- Only the demanded fibres away from the actual written guard have
    to be thin. On the guard, the original boundary fixes the value. -/
def ThinOffGuard : Prop :=
  ∀ (X : P.models.Obj) {d : Nat} (point : (rule.input.space X).At d),
    ¬ rule.face.Holds ((rule.parameter.map X).apply point) →
    ∀ {first next : (entry.family X).family.total.At d},
      (entry.family X).family.projection.apply first = (rule.result.map X).apply point →
      (entry.family X).family.projection.apply next = (rule.result.map X).apply point →
      first = next

abbrev FullGuard :=
  ∀ (X : P.models.Obj) {d : Nat} (point : (rule.input.space X).At d),
    rule.face.Holds ((rule.parameter.map X).apply point)

abbrev Fibres := ∀ X : P.models.Obj,
  SingletonAlong (entry.family X).family.projection (rule.result.map X)

/-- A section at one reached earlier model, over the exact result and
    extending the original checked boundary. -/
structure Sections where
  atModel : ∀ X : P.models.Obj, Map (rule.input.space X) (entry.family X).family.total
  over : ∀ X, (atModel X).thenMap (entry.family X).family.projection = rule.result.map X
  onBoundary : ∀ X, (rule.includeGuard.map X).thenMap (atModel X) = rule.boundary.map X

namespace Sections

def ofFullGuard (covered : FullGuard rule) : Sections rule where
  atModel X := ⟨fun point => (rule.boundary.map X).apply ⟨point, covered X point⟩,
    fun point sub => (rule.boundary.map X).natural ⟨point, covered X point⟩ sub⟩
  over X := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => (map.map X).apply ⟨point, covered X point⟩) rule.describes
  onBoundary _ := Map.equal_of_apply_eq fun _ => rfl

def ofSingleton (fibres : Fibres rule) : Sections rule where
  atModel X := (fibres X).sectionMap
  over X := (fibres X).section_over
  onBoundary X := Map.equal_of_apply_eq fun point =>
    (fibres X).thin point.val ((fibres X).chosen point.val).property
      (congrArg (fun map => (map.map X).apply point) rule.describes)

private theorem exists_section (X : P.models.Obj) (lifts : Lifts (rule.includeGuard.map X)) :
    ∃ value : Map (rule.input.space X) (entry.family X).family.total,
      (rule.includeGuard.map X).thenMap value = rule.boundary.map X ∧
        value.thenMap (entry.family X).family.projection = rule.result.map X :=
  lifts _ (entry.family X).kan (rule.boundary.map X) (rule.result.map X)
    (congrArg (fun map => map.map X) rule.describes)

/-- The actual guard inclusion's left lifting property supplies the
    sections in the original small Kan family. -/
def ofLifts (lifts : ∀ X, Lifts (rule.includeGuard.map X)) : Sections rule where
  atModel X := Classical.choose (exists_section rule X (lifts X))
  over X := (Classical.choose_spec (exists_section rule X (lifts X))).2
  onBoundary X := (Classical.choose_spec (exists_section rule X (lifts X))).1

def model (sections : Sections rule) (X : P.models.Obj) : Model rule :=
  ⟨X, sections.atModel X, sections.over X, sections.onBoundary X⟩

end Sections

theorem thin_ofFullGuard (covered : FullGuard rule) : ThinOffGuard rule := by
  intro X _ point unguarded
  exact (unguarded (covered X point)).elim

theorem thin_ofSingleton (fibres : Fibres rule) : ThinOffGuard rule := by
  intro X _ point _
  exact (fibres X).thin point

private theorem coveredBefore {X Y : P.models.Obj} (f : P.models.Hom X Y)
    {d : Nat} (point : (rule.input.space X).At d)
    (covered : rule.face.Holds ((rule.parameter.map Y).apply ((rule.input.change f).apply point))) :
    rule.face.Holds ((rule.parameter.map X).apply point) := by
  have same := congrArg (fun map => map.apply point) (rule.parameter.natural f)
  exact same.symm ▸ covered

/-- Every earlier arrow lifts uniquely between actual models: a guard
    value follows the original boundary and any other value follows
    from thinness of the corresponding result fibre. -/
def lift (thin : ThinOffGuard rule) {X Y : Model rule} (f : P.models.Hom X.old Y.old) : Arrow X Y where
  old := f
  preserves := by
    apply Map.equal_of_apply_eq
    intro d point
    let moved := (rule.input.change f).apply point
    by_cases covered : rule.face.Holds ((rule.parameter.map Y.old).apply moved)
    · let original : (rule.guard.space X.old).At d := ⟨point, coveredBefore rule f point covered⟩
      let later := (rule.guard.change f).apply original
      have start := congrArg (fun map => map.apply original) X.onBoundary
      have boundary := congrArg (fun map => map.apply original) (rule.boundary.natural f)
      have target := congrArg (fun map => map.apply later) Y.onBoundary
      exact (congrArg (entry.change f).value.apply start).trans (boundary.trans target.symm)
    · exact thin Y.old moved covered
        (((entry.change f).over _).trans
          ((congrArg (D.change f).apply (congrArg (fun map => map.apply point) X.over)).trans
            (congrArg (fun map => map.apply point) (rule.result.natural f))))
        (congrArg (fun map => map.apply moved) Y.over)

section Adjunction

variable (sections : Sections rule) (thin : ThinOffGuard rule)

private def free : Functor P.models (category rule) where
  obj := sections.model rule
  map f := lift rule thin f
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext rfl

/-- The native endpoint extension has a strict free functor preserving
    the inherited marks, as does its right adjoint. -/
def step (names : Naming entry motion) (terminal : TerminalFibres rule P.terminal.obj)
    (base : P.Supported D) (support : EndpointSupport P entry) :
    Step P (adjoin rule names terminal base support) where
  free := free rule sections thin
  forget := forget rule
  adjunction := {
    raise arrow := arrow.old
    lower f := lift rule thin f
    lower_raise _ := Arrow.ext rfl
    raise_lower _ := rfl
    pre _ _ := Arrow.ext rfl
    post _ _ := Arrow.ext rfl }
  marked _ mark := mark
  forgetMarked _ mark := mark

end Adjunction

end
end NatCubical.Glue.Sections.SignatureNativeGuardedFieldAdjunction
