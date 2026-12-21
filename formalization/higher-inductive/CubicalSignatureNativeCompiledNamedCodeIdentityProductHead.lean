import CubicalSignatureNativePrefixProductSpineSections
import CubicalSignatureNativePrefixNamedCodeIdentitySource
import CubicalSignatureNativeCheckedTapeBoundaryReplay

namespace NatCubical.Glue.Sections.SignatureNativeCompiledNamedCodeIdentityProductHead

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm RawSignature checkSignature)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsLargeGuardedFields (Graph MatchingLine codeIdentityLine codeIdentityLine_graph)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativeMixedRecipeCompiler (Opening Identity Leaf Lowered Queries)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeIdentitySource (Header matching)
open SignatureNativePrefixComputedCodeIdentitySource (endpoints realized)
open SignatureNativeMixedCodeLineNamedExtension (TerminalChoice withNamed)
open SignatureNativePrefixProductBinderSections (boundSite boundSite_old boundSite_fresh checked_head)
open SignatureNativePrefixProductSpineSections (curryGraph applyGraph apply_curry)
open SignatureNativeCheckedTapeBoundaryReplay (Installation)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {host : Host.{u}}
  {scope lastScope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {site : Site old.paths scope}
  {first last : RawTerm} {atLast : Site old.paths lastScope} {header : Header host lastScope first last}
  (data : Identity atLast header)

private abbrev ends := endpoints atLast header data.lower data.upper

private abbrev evaluated := SignatureNativeMixedCodeLineEvaluated.adjoin old data.operations

/-- Reuse the terminal object and terminal fibrations of the actual lowered leaf. -/
private def terminal : TerminalChoice old (ends data) :=
  ⟨(evaluated data).terminal, (evaluated data).terminalFib⟩

private def motion (side : Bool) :=
  SignatureNativePrefixEndpointTotals.ofExact (ends data side) (data.paths side)

private def names (side : Bool) :=
  SignatureNativePrefixEndpointPathNames.ofExactPaths (ends data side) (data.paths side)

private abbrev limits := SignatureNativePrefixCodeLineMatchingGlue.cones old (ends data)
  (old.generated_supported atLast.generated) data.matching data.kan

/-- The selected leaf's actual endpoints and matching cones carry whole named paths. -/
def next : Prefix B := withNamed old (ends data) (terminal data) (motion data) (names data) (limits data)

abbrev restriction := SignatureNativePrefixNamedCodeIdentitySource.restriction old (ends data)
  (terminal data) (motion data) (names data) (limits data)

abbrev coordinates := SignatureNativePrefixNamedCodeIdentitySource.coordinates old (ends data)
  (terminal data) (motion data) (names data) (limits data)

def prepend {Q : Prefix B} (tail : Telescope (next data) Q) : Telescope old Q :=
  .namedCodeLine (ends data) (terminal data) (motion data) (names data) (limits data) tail

abbrev earlier (location : Site old.paths scope) :=
  SignatureNativeRetainedWrittenBoundaries.site (restriction data) (coordinates data) location

abbrev terminalBind : Site (next data).paths (lastScope.bind header.type) :=
  SignatureNativePrefixNamedCodeIdentitySource.bind atLast header data.lower data.upper
    (terminal data) (motion data) (names data) (limits data)

/-- This is the same whole selected line read by the direct named identity binder. -/
def terminalLine (X : (next data).models.Obj) : MatchingLine header.lower header.upper (atLast.chart X.old) :=
  matching (earlier data atLast) header (realized atLast header data.lower data.upper) X

variable (steps : Opening host old recipe site (.identity header.lowerRead header.upperRead) atLast)

/-- Abstract the line through the actual positive and external openings of the checked recipe. -/
def chosenGraph (X : (next data).models.Obj) : Graph formed ((earlier data site).chart X) :=
  curryGraph steps X.old (terminalLine data X).graph

def bind : Site (next data).paths (scope.bind formed) := boundSite (earlier data site) (chosenGraph data steps)

/-- The whole declared product can be installed at its original lexical position. -/
def installation : Installation site formed (bind data steps) where
  restriction := restriction data
  coordinates := coordinates data
  arity := Morphism.id (bind data steps).input
  profile _ := rfl
  lexical X := boundSite_old (earlier data site) (chosenGraph data steps) X

def freshGraph (X : (next data).models.Obj) : Graph formed (site.chart X.old) where
  value := ((bind data steps).chart X).thenMap (Section.fresh (original := scope) formed).term.name
  over := (congrArg (fun map => map.thenMap formed.formed.projection)
    (boundSite_fresh (earlier data site) (chosenGraph data steps) X)).trans (chosenGraph data steps X).over

theorem applies_terminal (X : (next data).models.Obj) :
    applyGraph steps X.old (freshGraph data steps X) = (terminalLine data X).graph :=
  (congrArg (applyGraph steps X.old)
    (Graph.ext (boundSite_fresh (earlier data site) (chosenGraph data steps) X))).trans
    (apply_curry steps X.old (terminalLine data X).graph)

/-- Applying the fresh declaration along the original spine recovers the selected whole line. -/
theorem reads_terminal (X : (next data).models.Obj) :
    codeIdentityLine header.lower header.upper (applyGraph steps X.old (freshGraph data steps X)) =
      terminalLine data X :=
  (congrArg (codeIdentityLine header.lower header.upper) (applies_terminal data steps X)).trans
    (codeIdentityLine_graph header.lower header.upper (terminalLine data X))

section Compiler

variable {data steps}

/-- The original mixed compiler fixes the terminal identity and its exact opened site. -/
inductive Selection : Lowered recipe site → Type (u+3) where
  | identity {lastScope : Scope.{u}} {first last : RawTerm} {atLast : Site old.paths lastScope}
      (header : Header host lastScope first last) (data : Identity atLast header)
      (opening : Opening host old recipe site (.identity header.lowerRead header.upperRead) atLast) :
      Selection ⟨lastScope, .codeIdentity first last, header.type, .identity header.lowerRead header.upperRead,
        atLast, opening, Leaf.identity header data⟩

/-- Promote a leaf selected by the evaluated identity query. A leaf
    carrying its own names can already be installed by mixed lowering. -/
def select (lowered : Lowered recipe site) : Option (Selection lowered) := by
  rcases lowered with ⟨_, _, _, _, _, opening, leaf⟩
  cases leaf with
  | «universe» _ => exact none
  | decoded _ _ => exact none
  | identity header data => exact some (.identity header data opening)
  | namedIdentity _ _ => exact none

namespace Selection

variable {lowered : Lowered recipe site} (selected : Selection lowered)

def next : Prefix B :=
  match selected with
  | .identity _ data _ => SignatureNativeCompiledNamedCodeIdentityProductHead.next data

def bound : Site selected.next.paths (scope.bind formed) :=
  match selected with
  | .identity _ data opening => bind data opening

def install : Installation site formed selected.bound :=
  match selected with
  | .identity _ data opening => installation data opening

def prepend {Q : Prefix B} (tail : Telescope selected.next Q) : Telescope old Q :=
  match selected with
  | .identity _ data _ => SignatureNativeCompiledNamedCodeIdentityProductHead.prepend data tail

def oldModel : selected.next.models.Obj → old.models.Obj :=
  match selected with
  | .identity _ _ _ => fun X => X.old

def terminalGraph : (X : selected.next.models.Obj) →
    Graph lowered.lastForm (lowered.atLast.chart (selected.oldModel X)) := by
  cases selected with
  | identity _ data _ => exact fun X => (terminalLine data X).graph

def boundGraph : (X : selected.next.models.Obj) → Graph formed (site.chart (selected.oldModel X)) := by
  cases selected with
  | identity _ data opening => exact fun X => freshGraph data opening X

theorem reads_terminal (X : selected.next.models.Obj) :
    applyGraph lowered.opening (selected.oldModel X) (selected.boundGraph X) = selected.terminalGraph X := by
  cases selected with
  | identity _ data opening => exact applies_terminal data opening X

end Selection

structure Installed (site : Site old.paths scope) (written : RawType) where
  checked : SignatureNativeMixedRecipeCompiler.Checked (host := host) site written
  chosen : Selection checked.result

namespace Installed

variable (installed : Installed (host := host) site written)
  {Q : Prefix B} {finishScope : Scope.{u}} {finish : Site Q.paths finishScope} {rest : RawSignature}
  (tail : SignatureNativeCheckedMixedTelescope.Checked host installed.chosen.bound rest finish)

def models : Telescope old Q := installed.chosen.prepend tail.models

include tail in
theorem suffix_checks : checkSignature host scope (written :: rest) = some finishScope :=
  (checked_head installed.checked.recipe.derives rest).trans tail.checks

end Installed

def compile (queries : Queries host old) (site : Site old.paths scope) (written : RawType) :
    Option (Installed (host := host) site written) := do
  let checked ← SignatureNativeMixedRecipeCompiler.compile queries site written
  (select checked.result).map fun chosen => ⟨checked, chosen⟩

theorem compile_replays (queries : Queries host old) {lowered : Lowered recipe site}
    (selected : Selection lowered) (found : SignatureNativeMixedRecipeCompiler.lower queries recipe site = some lowered) :
    compile queries site written = some ⟨⟨formed, recipe, lowered⟩, selected⟩ := by
  unfold compile
  rw [SignatureNativeMixedRecipeCompiler.compile_replays queries recipe found]
  cases selected
  rfl

/-- The named installation accepts a written code identity under an actual nonempty external opening. -/
theorem compile_under_external (queries : Queries host old) {token : Nat} {domain : Fibrant.{u+1,u} scope.base}
    (writtenDomain : host.external.type scope.base token = some domain)
    (body : Header host (scope.underExternal domain) first last)
    (identity : Identity (site.externalBinder domain) body)
    (found : queries.identity (site.externalBinder domain) body = some identity) :
    (compile queries site (.externalProduct token (.codeIdentity first last))).isSome := by
  let leafRecipe := Recipe.identity body.lowerRead body.upperRead
  let result := (Lowered.finish (Leaf.identity body identity)).underExternal writtenDomain leafRecipe
  have checked : SignatureNativeMixedRecipeCompiler.lower queries (.external writtenDomain leafRecipe) site = some result := by
    rw [SignatureNativeMixedRecipeCompiler.lower,
      SignatureNativeMixedRecipeCompiler.lower_identity queries body identity found]
    rfl
  have selected : Selection result :=
    .identity body identity (.external site writtenDomain leafRecipe (.done leafRecipe (site.externalBinder domain)))
  rw [compile_replays queries selected checked]
  rfl

end Compiler
end
end NatCubical.Glue.Sections.SignatureNativeCompiledNamedCodeIdentityProductHead
