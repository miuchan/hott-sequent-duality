import CubicalSignatureOutputDeclarationScope

namespace NatCubical.Glue.Sections.SignatureGeneratedComputations.Position

open PrincipalMatching PrincipalMatching.DecodedConstructors

universe m

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry

/-- Concatenate typed source paths. Each suffix edge keeps its original
branch, including the checked address of an infinitary operand. -/
def compose {root middle : Raw} (firstPath : Position root middle) :
    ∀ {node : Raw}, Position middle node → Position root node
  | _, .here => firstPath
  | _, .descend earlier edge => .descend (compose firstPath earlier) edge

@[simp] theorem compose_here {root node : Raw} (position : Position root node) :
    position.compose .here = position := rfl

@[simp] theorem here_compose {root node : Raw} (position : Position root node) :
    Position.here.compose position = position := by
  induction position with
  | here => rfl
  | descend earlier edge ih => rw [compose, ih]

theorem compose_assoc {root first next node : Raw}
    (firstPath : Position root first) (middle : Position first next) (suffix : Position next node) :
    (firstPath.compose middle).compose suffix = firstPath.compose (middle.compose suffix) := by
  induction suffix with
  | here => rfl
  | descend earlier edge ih => rw [compose, compose, compose, ih]

end NatCubical.Glue.Sections.SignatureGeneratedComputations.Position

namespace NatCubical.Glue.Sections.SignatureComputationScopes

open PrincipalMatching PrincipalMatching.DecodedConstructors
open SignatureIdentityCompiler (Context)
open SignatureGeneratedComputations (Position)

universe m u

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : LedgerIteration.FullTarget rows (domains.templates C))
  {Value : Context.{u} → Type (u+2)} (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (adapter : SignatureCompleteTerms.Adapter Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "Follow" => followWithOutput registry environment external full supplier adapter output
set_option hygiene false in
local notation "Reads" => ReadsWithOutput registry environment external full supplier adapter output

/-- Following the concatenated source path performs precisely the two
separate traversals with the same output reader. -/
theorem followWithOutput_compose (initial : State Value) {root middle node : Raw}
    (firstPath : Position root middle) (suffix : Position middle node) :
    Follow initial (firstPath.compose suffix) = (Follow initial firstPath).bind (fun entered => Follow entered suffix) := by
  induction suffix with
  | here =>
    rw [Position.compose]
    cases chosen : Follow initial firstPath <;> rfl
  | descend earlier edge ih =>
    rw [Position.compose, followWithOutput, ih, Option.bind_assoc]
    rfl

theorem followWithOutput_compose_exact (initial : State Value) {root middle node : Raw}
    (firstPath : Position root middle) (suffix : Position middle node) (scope : State Value) :
    Follow initial (firstPath.compose suffix) = some scope ↔
      ∃ entered, Follow initial firstPath = some entered ∧ Follow entered suffix = some scope := by
  rw [followWithOutput_compose, Option.bind_eq_some_iff]

/-- Replay the suffix from the already reached, checked parent scope.
The child reading and the recomposed path use exactly the same state. -/
theorem followWithOutput_fromAcceptedScope (initial parentScope : State Value) {root parent child : Raw}
    (firstPath : Position root parent) (suffix : Position parent child)
    (entered : Follow initial firstPath = some parentScope) (accepted : Reads parentScope parent) :
    ∃ childScope, Follow parentScope suffix = some childScope ∧
      Follow initial (firstPath.compose suffix) = some childScope ∧ Reads childScope child := by
  obtain ⟨scope, followed, read⟩ :=
    follow_checkedWithOutput registry environment external full supplier adapter output parentScope suffix accepted
  exact ⟨scope, followed,
    (followWithOutput_compose_exact registry environment external full supplier adapter output initial firstPath suffix scope).mpr
      ⟨parentScope, entered, followed⟩, read⟩

end NatCubical.Glue.Sections.SignatureComputationScopes

namespace NatCubical.Glue.Sections.SignatureOutputDeclarationScope

open PrincipalMatching PrincipalMatching.DecodedConstructors
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State ReadsWithOutput followWithOutput follow_checkedWithOutput followWithOutput_compose)
open SignatureGeneratedComputations (Position Occurrence ReadingWithOutput readWithOutput readWithOutput_exact)
open SignatureGeneratedDeclarationProgram (DeclarationAddress)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Follow" => followWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "Locate" => locate registry environment external full supplier output
set_option hygiene false in
local notation "LocateComputation" => locateComputation registry environment external full supplier output
set_option hygiene false in
local notation "ReadAt" => ReadingWithOutput environment external full supplier Adapter output
set_option hygiene false in
local notation "Read" => readWithOutput environment external full supplier Adapter output
set_option hygiene false in
local notation "NativeCheck" =>
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output

variable {written : List (SignatureLargeFormations.Raw Raw)} {root : Raw}
  (initial : State.{u} Value) (declaration : DeclarationAddress written root)

/-- Read the selected declaration prefix once, then follow the two
typed term paths through the original output-aware scopes. -/
theorem locate_compose {middle node : Raw} (firstPath : Position root middle) (suffix : Position middle node) :
    Locate initial declaration (firstPath.compose suffix) =
      (Locate initial declaration firstPath).bind (fun entered => Follow entered suffix) := by
  unfold locate
  rw [Option.bind_assoc]
  congr 1
  funext entered
  exact followWithOutput_compose registry environment external full supplier Adapter output entered firstPath suffix

/-- An arbitrary selected computation under the suffix is read in
the state reached by following that suffix from the parent term. -/
theorem locateComputation_compose {middle : Raw} {child : Occurrence registry}
    (firstPath : Position root middle) (suffix : Position middle child.raw) :
    LocateComputation initial declaration (firstPath.compose suffix) =
      (Locate initial declaration firstPath).bind (fun entered =>
        (Follow entered suffix).bind fun scope =>
          (Read scope.locals child).map fun reading => ⟨scope, reading⟩) := by
  unfold locateComputation
  rw [locate_compose, Option.bind_assoc]

/-- The returned child package exposes both readings exactly once the
parent's previously selected state is fixed. -/
theorem locateComputation_fromScope_exact {middle : Raw} {child : Occurrence registry}
    (firstPath : Position root middle) (suffix : Position middle child.raw)
    {parentScope childScope : State.{u} Value} (childRead : ReadAt childScope.locals child)
    (atParent : Locate initial declaration firstPath = some parentScope) :
    LocateComputation initial declaration (firstPath.compose suffix) = some ⟨childScope, childRead⟩ ↔
      Follow parentScope suffix = some childScope ∧ Read childScope.locals child = some childRead := by
  rw [locateComputation_compose, atParent, Option.bind_some, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨reached, followed, stored⟩
    obtain ⟨reading, checked, same⟩ := Option.map_eq_some_iff.mp stored
    have exactScope : reached = childScope := congrArg Sigma.fst same
    subst reached
    cases same
    exact ⟨followed, checked⟩
  · rintro ⟨followed, checked⟩
    exact ⟨childScope, followed, Option.map_eq_some_iff.mpr ⟨childRead, checked, rfl⟩⟩

/-- Starting from an actual accepted parent computation preserves both
the reached child scope and the child's exact native lexical value.
The suffix may pass through any of the checked source binders. -/
theorem locateComputation_fromParent {parent child : Occurrence registry}
    (firstPath : Position root parent.raw) (suffix : Position parent.raw child.raw)
    (parentScope : State.{u} Value) (parentRead : ReadAt parentScope.locals parent)
    (parentLocated : LocateComputation initial declaration firstPath = some ⟨parentScope, parentRead⟩) :
    ∃ childScope, ∃ (childRead : ReadAt childScope.locals child),
      Follow parentScope suffix = some childScope ∧
      LocateComputation initial declaration (firstPath.compose suffix) = some ⟨childScope, childRead⟩ ∧
      NativeCheck childScope.context childScope.locals child.raw = some childRead.lexicalValue := by
  obtain ⟨actual, located, selected⟩ := Option.bind_eq_some_iff.mp parentLocated
  obtain ⟨read, _, same⟩ := Option.map_eq_some_iff.mp selected
  have exactScope : actual = parentScope := congrArg Sigma.fst same
  subst actual
  obtain ⟨childScope, followed, nativeResult, checked⟩ :=
    follow_checkedWithOutput registry environment external full supplier Adapter output parentScope suffix
      ⟨parentRead.lexicalValue, parentRead.lexical_exact⟩
  have checkedRead := readWithOutput_exact environment external full supplier Adapter output childScope.locals child
  rw [checked] at checkedRead
  obtain ⟨childRead, found, exactValue⟩ := Option.map_eq_some_iff.mp checkedRead
  refine ⟨childScope, childRead, followed, ?_, exactValue.symm ▸ checked⟩
  exact (locateComputation_fromScope_exact registry environment external full supplier output
    initial declaration firstPath suffix childRead located).mpr ⟨followed, found⟩

end NatCubical.Glue.Sections.SignatureOutputDeclarationScope
