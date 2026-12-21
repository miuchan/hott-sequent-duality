import CubicalNativeCheckedTermSystems
import CubicalNativeCheckedRussellSystems
import CubicalGeneratedGuardComparison

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedTermSystems

open BoundSides (CubeSub Dimension)
open NeutralSpines (DimensionCode)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

def joinGuards {d : Nat} : List (Dimension d) → Dimension d
  | [] => .bottom
  | face :: rest => .join face (joinGuards rest)

private theorem joinGuards_holds {d e : Nat} (expressions : List (Dimension d)) (point : CubeSub d e) :
    (Extent.formula (joinGuards expressions)).holds point ↔
      ∃ expression ∈ expressions, (Extent.formula expression).holds point := by
  induction expressions with
  | nil =>
    simp only [joinGuards, Extent.formula_holds, Dimension.subst, List.not_mem_nil, false_and, exists_false]
    exact ⟨fun impossible => Bool.false_ne_true impossible, False.elim⟩
  | cons head tail ih =>
    rw [joinGuards, ← Extent.formula_union]
    change ((Extent.formula head).holds point ∨ (Extent.formula (joinGuards tail)).holds point) ↔ _
    rw [ih]
    constructor
    · rintro (active | ⟨expression, listed, active⟩)
      · exact ⟨head, .head _, active⟩
      · exact ⟨expression, .tail _ listed, active⟩
    · rintro ⟨expression, listed, active⟩
      rcases List.mem_cons.mp listed with same | later
      · exact .inl (same ▸ active)
      · exact .inr ⟨expression, later, active⟩

private theorem scope_holds {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n)
    (expression : Dimension scope.dimensionCount) (site : c.At d) :
    (scope.faceOfExpression expression).holds site ↔
      (Extent.formula expression).holds (scope.dimensionSub site) := by
  change ((DimensionCode.ofExpression (expression.subst (scope.dimensionSub site))).val.erase.eval
    ([].contains : CCHMGeometry.Literal → Bool) = true) ↔ _
  rw [DimensionCode.ofExpression_eval, Extent.formula_holds]
  rfl

variable {c : Presheaf.{0}} {n width : Nat} (scope : Telescope c n)
  (mask : Dimension scope.dimensionCount) (guards : Fin width → Dimension scope.dimensionCount)

abbrev masked := Telescope.face scope (scope.faceOfExpression mask)

def scopedGuards (i : Fin width) : WrittenFace (masked scope mask) :=
  WrittenFace.ofScoped (masked scope mask) (guards i)

/-- The finite syntactic cover test needs only the declared ambient
mask, not a semantic search over the term-dependent presheaf. -/
def coverTest : Bool :=
  GeneratedGuard.checkInclusion (.face mask) (.face (joinGuards (List.ofFn guards)))

/-- A checked syntactic cover supplies the entire original locality
premise in the masked telescope, including over dependent binders
and vacuously at the empty face. -/
theorem covered_of_test (checked : coverTest scope mask guards = true)
    (point : (scope.faceOfExpression mask).context.At d) :
    ∃ i, (face (scopedGuards scope mask guards) i).holds point := by
  have onMask := (scope_holds scope mask point.val).mp point.property
  have valid : GeneratedGuard.includedIn (.face mask) (.face (joinGuards (List.ofFn guards))) :=
    (GeneratedGuard.checkInclusion_iff _ _).mp checked
  obtain ⟨expression, listed, active⟩ := (joinGuards_holds _ _).mp (valid (scope.dimensionSub point.val) onMask)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp listed
  refine ⟨i, ?_⟩
  have interpreted := WrittenFace.interpret_scoped (masked scope mask) (guards i)
  exact Eq.mpr (congrArg (fun guard : DependentKan.Exterior (scope.faceOfExpression mask).context =>
    guard.face.holds point) interpreted) ((scope_holds scope (guards i) point.val).mpr active)

variable {scope mask guards} {decls : VariableDeclarations (masked scope mask)} {host : Host}
  {type : Small (scope.faceOfExpression mask).context} {form : Derivation _ type}

/-- Build the dependent term-system judgement on the written ambient
mask using the finite geometric cover checker. -/
def ofCheckedCover (checked : coverTest scope mask guards = true)
    (rows : ∀ i, Branch host (masked scope mask) decls form (face (scopedGuards scope mask guards) i))
    (equations : ∀ i j,
      ContextualEquality host (scope := .face (masked scope mask)
        (intersection (face (scopedGuards scope mask guards) i) (face (scopedGuards scope mask guards) j)))
        ((rows i).lexicalCut (fun active => active.1)) ((rows j).lexicalCut (fun active => active.2))) :
    System host (masked scope mask) decls form (scopedGuards scope mask guards) :=
  System.ofWritten _ rows (covered_of_test scope mask guards checked) equations

open UniverseComposition (CodeTerm CodeEquation Codes)

/-- Use the same original cover check for a small type system.
The each-face premises and all overlap equations are at the
Russell code judgment before decoding. -/
def ofCheckedRussellCover {registry : Conversions} (checked : coverTest scope mask guards = true)
    (rows : ∀ i, CodeTerm (.face (masked scope mask) (face (scopedGuards scope mask guards) i)))
    (codes : ∀ i, Map (face (scopedGuards scope mask guards) i).context Codes)
    (branches : ∀ i, UniverseComposition.Elaborates registry (rows i) (codes i))
    (equations : ∀ i j, CodeEquation registry
      (scope := .face (masked scope mask)
        (intersection (face (scopedGuards scope mask guards) i) (face (scopedGuards scope mask guards) j)))
      (UniverseComposition.CheckedRussellSystems.restrictCode (rows i) (fun active => active.1))
      (UniverseComposition.CheckedRussellSystems.restrictCode (rows j) (fun active => active.2))) :
    UniverseComposition.CheckedRussellSystems.System registry (masked scope mask) (scopedGuards scope mask guards) :=
  ⟨rows, codes, branches, covered_of_test scope mask guards checked, equations⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedTermSystems
