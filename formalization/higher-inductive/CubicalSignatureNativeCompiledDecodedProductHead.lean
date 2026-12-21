import CubicalSignatureNativePrefixProductSpineSections
import CubicalSignatureNativeCheckedMixedTelescope

namespace NatCubical.Glue.Sections.SignatureNativeCompiledDecodedProductHead

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm RawSignature checkSignature)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativeMixedRecipeCompiler (Opening Decoded Leaf Lowered Queries)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExpressions (Morphism weaken weakenMap constructorValue)
open SignatureNativePrefixExactExpressions (weakenGenerated)
open SignatureNativePrefixProductBinderSections (boundSite boundSite_fresh checked_head)
open SignatureNativePrefixProductSpineSections (curryGraph applyGraph apply_curry depth_with_terminal)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {host : Host.{u}}
  {scope lastScope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {site : Site old.paths scope}
  {bodySource : RawTerm} {atLast : Site old.paths lastScope} {read : CodeRead host atLast bodySource}
  (values : Decoded read) (steps : Opening host old recipe site (Recipe.decoded read.checked) atLast)

abbrev target := values.guard.next

/-- Keep the prior caller in the very model prefix installed by the
    ordinary carrier-level decoded rule. -/
def earlier {scope : Scope.{u}} (location : Site old.paths scope) : Site (target values).paths scope where
  input := weaken values.guard.rule values.guard.evaluation location.input
  generated := weakenGenerated values.guard.rule values.guard.evaluation location.generated
  parameter := weakenMap values.guard.rule values.guard.evaluation location.parameter
  chart X := location.chart X.old
  over X := location.over X.old

private abbrev decoded := atLast.positiveBinder read.code read.index read.agrees

private abbrev bodyValue := constructorValue values.guard.rule values.guard.evaluation

/-- Pair the real installed dependent value with its original argument
    before any lexical code projection. Both coordinates are strict
    on the entire chosen mapping-path motion. -/
def selectedPair :
    Morphism (earlier values atLast).input (earlier values (decoded (read := read))).input where
  map X := {
    apply point := ⟨(point, X.value.apply point), congrArg (fun move => move.apply point) X.over⟩
    natural point sub := Subtype.ext (Prod.ext rfl (X.value.natural point sub)) }
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (Prod.ext rfl (congrArg (fun move => move.apply point) f.preserves))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (Prod.ext rfl (congrArg (fun move => move.apply point) ((bodyValue values).preserves f)))

/-- The lexical view of the selected body is constructed from its
    original strictly selected member by the Cartesian positive chart. -/
def terminalGraph (X : (target values).models.Obj) :
    Graph (.decoded read.code) (atLast.chart X.old) where
  value := ((selectedPair values).map X).thenMap ((decoded (read := read)).chart X.old)
  over :=
    (congrArg ((selectedPair values).map X).thenMap
      (atLast.positive_chart_old read.code read.index read.agrees X.old)).trans (Map.equal_of_apply_eq fun _ => rfl)

def chosenHead (X : (target values).models.Obj) : Graph formed (site.chart X.old) :=
  curryGraph steps X.old (terminalGraph values X)

def bind : Site (target values).paths (scope.bind formed) :=
  boundSite (earlier values site) (chosenHead values steps)

def boundGraph (X : (target values).models.Obj) : Graph formed (site.chart X.old) where
  value := ((bind values steps).chart X).thenMap (Section.fresh (original := scope) formed).term.name
  over :=
    (congrArg (fun map => map.thenMap formed.formed.projection)
      (boundSite_fresh (earlier values site) (chosenHead values steps) X)).trans (chosenHead values steps X).over

theorem bound_terminates (X : (target values).models.Obj) :
    applyGraph steps X.old (boundGraph values steps X) = terminalGraph values X :=
  (congrArg (applyGraph steps X.old)
    (Graph.ext (boundSite_fresh (earlier values site) (chosenHead values steps) X))).trans
      (apply_curry steps X.old (terminalGraph values X))

abbrev resultMap (X : (target values).models.Obj) :=
  (applyGraph steps X.old (boundGraph values steps X)).value

theorem resultMap_exact (X : (target values).models.Obj) :
    resultMap values steps X =
      ((selectedPair values).map X).thenMap ((decoded (read := read)).chart X.old) :=
  congrArg Graph.value (bound_terminates values steps X)

/-- The decoded result of the fresh product takes the whole motion of
    the very pair selected by the underlying guarded compiler. -/
theorem resultMap_motion {X Y : (target values).models.Obj} (f : (target values).models.Hom X Y) :
    (atLast.input.motion f.old).thenMap (applyPaths (resultMap values steps Y)) =
      (((selectedPair values).map ((target values).paths f).apex).thenMap
        ((decoded (read := read)).input.motion f.old)).thenMap
          (applyPaths ((decoded (read := read)).chart Y.old)) :=
  (congrArg (fun map => (atLast.input.motion f.old).thenMap (applyPaths map))
    (resultMap_exact values steps Y)).trans
      (congrArg (fun map => map.thenMap (applyPaths ((decoded (read := read)).chart Y.old)))
        ((selectedPair values).preserves f).symm)

section Compiler

variable {root : RawType} {rootForm : TypeForm scope.total} {rootRecipe : Recipe host scope root rootForm}
  {start : Site old.paths scope}

/-- A decoded selection indexes the exact result of the existing
    compiler, including its full opening and chosen guarded rule. -/
inductive Selection : Lowered rootRecipe start → Type (u+3) where
  | decoded {lastScope : Scope.{u}} {bodySource : RawTerm} {atLast : Site old.paths lastScope}
      (read : CodeRead host atLast bodySource) (chosen : Decoded read)
      (opening : Opening host old rootRecipe start (Recipe.decoded read.checked) atLast) :
      Selection ⟨lastScope, .decode bodySource, .decoded read.code, .decoded read.checked, atLast, opening,
        Leaf.decoded read chosen⟩

/-- The native compiler tells us which terminal it reached. This
    branch accepts exactly its decoded terminal. -/
def select (result : Lowered rootRecipe start) : Option (Selection result) := by
  rcases result with ⟨current, terminal, formation, leafRecipe, atTerminal, opening, leaf⟩
  cases leaf with
  | «universe» _ => exact none
  | decoded read chosen => exact some (.decoded read chosen opening)
  | identity _ _ | namedIdentity _ _ => exact none

theorem select_replays {result : Lowered rootRecipe start} (selection : Selection result) :
    select result = some selection := by
  cases selection
  rfl

def Selection.bind {result : Lowered rootRecipe start} (selected : Selection result) :
    Site result.next.paths (scope.bind rootForm) :=
  match selected with
  | .decoded _ chosen opening => SignatureNativeCompiledDecodedProductHead.bind chosen opening

def Selection.oldModel {result : Lowered rootRecipe start} (selected : Selection result) :
    result.next.models.Obj → old.models.Obj :=
  match selected with
  | .decoded _ _ _ => fun X => X.old

def Selection.terminalGraph {result : Lowered rootRecipe start} (selected : Selection result) :
    (X : result.next.models.Obj) → Graph result.lastForm (result.atLast.chart (selected.oldModel X)) := by
  cases selected with
  | decoded _ chosen _ => exact fun X => SignatureNativeCompiledDecodedProductHead.terminalGraph chosen X

def Selection.boundGraph {result : Lowered rootRecipe start} (selected : Selection result) :
    (X : result.next.models.Obj) → Graph rootForm (start.chart (selected.oldModel X)) := by
  cases selected with
  | decoded _ chosen opening => exact fun X => SignatureNativeCompiledDecodedProductHead.boundGraph chosen opening X

/-- The actual runtime selection retains the exact roundtrip between
    the chosen fresh bound function and its original decoded body. -/
theorem Selection.read_terminal {result : Lowered rootRecipe start} (selected : Selection result)
    (X : result.next.models.Obj) :
    applyGraph result.opening (selected.oldModel X) (selected.boundGraph X) = selected.terminalGraph X := by
  cases selected with
  | decoded _ chosen opening => exact bound_terminates chosen opening X

theorem Selection.depth_exact {result : Lowered rootRecipe start} (_selected : Selection result) :
    result.opening.depth = Opening.binderCount root :=
  result.opened_all

structure Installed (start : Site old.paths scope) (written : RawType) where
  checked : SignatureNativeMixedRecipeCompiler.Checked (host := host) start written
  chosen : Selection checked.result

variable (queries : Queries host old)

def compile (start : Site old.paths scope) (written : RawType) : Option (Installed (host := host) start written) := do
  let checked ← SignatureNativeMixedRecipeCompiler.compile queries start written
  (select checked.result).map fun selected => ⟨checked, selected⟩

/-- The binding layer adds no queries. Its only selection is the
    decoded case of the actual already lowered terminal. -/
theorem compile_exact {written : RawType} (installed : Installed (host := host) start written) :
    compile queries start written = some installed ↔
      SignatureNativeMixedRecipeCompiler.compile queries start written = some installed.checked ∧
        select installed.checked.result = some installed.chosen := by
  constructor
  · intro found
    obtain ⟨checked, raw, lowered⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨chosen, matched, rfl⟩ := Option.map_eq_some_iff.mp lowered
    exact ⟨raw, matched⟩
  · rintro ⟨raw, chosen⟩
    exact Option.bind_eq_some_iff.mpr ⟨installed.checked, raw, Option.map_eq_some_iff.mpr ⟨installed.chosen, chosen,
      by cases installed; rfl⟩⟩

theorem compile_iff_native {written : RawType} (installed : Installed (host := host) start written) :
    compile queries start written = some installed ↔
      SignatureNativeMixedRecipeCompiler.compile queries start written = some installed.checked :=
  ⟨fun read => ((compile_exact queries installed).mp read).1,
   fun read => (compile_exact queries installed).mpr ⟨read, select_replays installed.chosen⟩⟩

variable {written : RawType} (installed : Installed (host := host) start written)

abbrev Installed.bind : Site installed.checked.result.next.paths (scope.bind installed.checked.formed) :=
  installed.chosen.bind

def Installed.modelHead : Telescope old installed.checked.result.next :=
  installed.checked.result.telescope

theorem Installed.modelHead_length : installed.modelHead.length = 1 :=
  installed.checked.result.telescope_length

variable {terminal : Prefix B} {endScope : Scope.{u}} {destination : Site terminal.paths endScope}
  {rest : RawSignature}
  (tail : SignatureNativeCheckedMixedTelescope.Checked host installed.bind rest destination)

def Installed.models : Telescope old terminal := installed.modelHead.append tail.models

theorem Installed.models_length : (installed.models tail).length = (written :: rest).length := by
  rw [Installed.models, Telescope.append_length, installed.modelHead_length, tail.length]
  exact Nat.add_comm 1 rest.length

include tail in
theorem Installed.replay : checkSignature host scope (written :: rest) = some endScope :=
  (checked_head installed.checked.recipe.derives rest).trans tail.checks

end Compiler
end
end NatCubical.Glue.Sections.SignatureNativeCompiledDecodedProductHead
