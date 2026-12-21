import CubicalSignatureNativeBoundaryTranslation
import CubicalSignatureNativeBoundaryApplications
import CubicalSignatureGeneratedClauseAssembly
import CubicalSignatureGeneratedEndpointLocals

namespace NatCubical.Glue.Sections.SignatureGeneratedBoundaryCompiler

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsComputedAtlas (Atlas)
open SignatureCheckedConstructorSources (singletonTable)
open SignatureComputedBranchAddresses (address)
open SignatureLexicalBoundaryLowering (joinedHeader)
open SignatureNativeBoundaryApplications (Binding locate Located)
open SignatureNativeBoundaryTranslation (translate)
open SignatureGeneratedClauseCells (scopeNames nativeFace)
open SignatureIntrinsicBoundaries (Extension)
open SignatureGeneratedClauseDomains (FreshFields)
open SignatureGeneratedClauseAssembly (SignedAddress Policy)
open SignatureKaposiKovacsExternalAtlas (terminalAt)
open SignatureKaposiKovacsConstructorBoundaryBridge (Endpoint)

universe m u

noncomputable section

section RetainedCalls

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Root RootLabel : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel (ULift.{m,0} Nat) Root RootLabel}
  (header : Table.Checked sorts table) (printRoot : Nat → RootLabel)

set_option hygiene false in
local notation "Lexical" => SignatureCompleteTerms.Raw (header.numericRegistry printRoot (fun n => ULift.up n))

variable (bindings : Nat → Nat → Option (Binding (table := table) printRoot))

/-- At a selected spine, recursively translate each retained native operand. The dependent reader
    supplies strict decrease at each such operand, even when its slot is selected by an external tag. -/
def dispatch (depth : Nat) (source : RawTerm) : Option (Lexical) :=
  (locate (bindings depth) source).bind fun located =>
    located.translateProper (header := header) fun child _below =>
      some (translate (fun nestedDepth nested =>
        if _smaller : sizeOf nested < sizeOf source then dispatch nestedDepth nested else none) depth child)
termination_by sizeOf source
decreasing_by exact _smaller

def lower (depth : Nat) (source : RawTerm) : Lexical := translate (dispatch header printRoot bindings) depth source

theorem translate_below {registry : HeadResolution.Registry signature}
    (first next : Nat → RawTerm → Option (SignatureCompleteTerms.Raw registry)) (source : RawTerm) (depth : Nat)
    (same : ∀ d child, sizeOf child ≤ sizeOf source → first d child = next d child) :
    translate first depth source = translate next depth source := by
  induction source generalizing depth <;>
    simp only [translate] <;> rw [same _ _ (Nat.le_refl _)] <;>
    split <;> try rfl
  all_goals
    congr 1 <;> apply_assumption <;> intro d child smaller <;>
      exact same d child (Nat.le_trans smaller (by simp_wf <;> omega))

/-- The selected call uses exactly the recursively translated source at each typed operand slot. -/
theorem dispatch_located {depth : Nat} {source : RawTerm} (selected : Located (bindings depth) source)
    (found : locate (bindings depth) source = some selected) :
    dispatch header printRoot bindings depth source = some ((selected.checkedCall (header := header)).term
      (fun slot => lower header printRoot bindings depth ((selected.checkedCall (header := header)).source slot))) := by
  rw [dispatch, found, Option.bind_some]
  unfold Located.translateProper
  apply SignatureNativeBoundaryApplications.Call.translateSlots_replays
  intro slot
  apply congrArg some
  apply translate_below
  intro current nested bounded
  exact dite_eq_left (Nat.lt_of_le_of_lt bounded (selected.operand_smaller (header := header) slot))

theorem dispatch_exact {depth : Nat} {source : RawTerm} {result : Lexical}
    (found : dispatch header printRoot bindings depth source = some result) :
    ∃ selected : Located (bindings depth) source, locate (bindings depth) source = some selected ∧
      result = (selected.checkedCall (header := header)).term
        (fun slot => lower header printRoot bindings depth ((selected.checkedCall (header := header)).source slot)) := by
  cases pick : locate (bindings depth) source with
  | none => rw [dispatch, pick, Option.bind_none] at found; cases found
  | some selected => exact ⟨selected, rfl,
      Option.some.inj (found.symm.trans (dispatch_located header printRoot bindings selected pick))⟩

end RetainedCalls

section ConstructorPolicy

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {host : Host.{u}} {B : Context.{u}} {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {chart : Map B scope.base}
  (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart PEmpty)
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := ULift.{m,0} Nat) C sorts sortEq)

set_option hygiene false in
local notation "Fresh" => singletonTable atlas.constructorType.generate
set_option hygiene false in
local notation "Together" => Table.append earlier.table (Fresh)

variable (header : Table.Checked sorts (Fresh)) (printRoot : Nat → earlier.Label ⊕ PUnit.{m+1})

set_option hygiene false in
local notation "Joined" => joinedHeader earlier (Fresh) header
set_option hygiene false in
local notation "Registry" => (Joined).numericRegistry printRoot (fun n => ULift.up n)
set_option hygiene false in
local notation "Branch" key:arg => address atlas (key).op
set_option hygiene false in
local notation "NamesAt" key:arg => scopeNames atlas earlier header (Branch key) ((Branch key).reference earlier header)

variable (fields : ∀ op, FreshFields atlas.constructorType.generate earlier header (Registry) op)
  (bindings : SignedAddress atlas → Nat → Nat → Option (Binding (table := Together) printRoot))
  (extra : ∀ key : SignedAddress atlas, Extension (Joined) (NamesAt key) (Registry))

/-- Use the native branch for local positions and the checked constructor registry for recursive
    calls. The guard policy still specifies any additional primitive symbolic meanings. -/
def policy : Policy atlas earlier header printRoot where
  fields := fields
  translate := fun key source => some (lower (Joined) printRoot (bindings key) 0 source)
  scope := fun key => SignatureGeneratedEndpointLocals.localScope atlas earlier header (Branch key) (Registry)
    (extension := extra key)

section LexicalReplay

variable {Y : Diagram.{m,m,m} J} {domains : Signature.Domains (Joined).signature}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier (Registry) environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (key : SignedAddress atlas) {admitted : Nat → Scope.{u} → Prop}

set_option hygiene false in
local notation "Site" => (terminalAt recipe chart (Branch key).choice).scope
set_option hygiene false in
local notation "Source" => SignatureGeneratedFaceEquations.original atlas (Branch key)
  (SignatureGeneratedClauseAssembly.face atlas earlier header key)

/-- The native endpoint witness and the guarded frontend return exactly the same value under
    the local primitive and selected-call comparisons. The source is determined by the signed address. -/
theorem endpoint_replay
    (rules : SignatureNativeBoundaryTranslation.Rules host environment external full supplier output
      (dispatch (Joined) printRoot (bindings key)) admitted) (within : admitted 0 (Site)) :
    ∃ (domain : Term (Site).total russellUniverse.{u}) (endpoint : Endpoint host (Site) (Source) domain),
      RawTerm.elaborate host (Site) (Source) = some endpoint.value ∧
      SignatureCompleteTerms.elaborateWithOutput (Registry) environment external full supplier
        (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output (Site).total (Site).locals
        (lower (Joined) printRoot (bindings key) 0 (Source)) = some endpoint.value := by
  let original := nativeFace atlas (Branch key) key.layer key.side
  have checked : RawTerm.elaborate host (Site) (Source) = some original.endpoint.value :=
    SignatureKaposiKovacsDeclarativeProvenance.elaborate_iff.mpr original.endpoint.derives
  have target := SignatureNativeBoundaryTranslation.elaborate_replays host environment external full supplier output
    (dispatch (Joined) printRoot (bindings key)) rules (Source) 0 (Site) within checked
  exact ⟨original.domain, original.endpoint, checked, target⟩

end LexicalReplay

end ConstructorPolicy

end
end NatCubical.Glue.Sections.SignatureGeneratedBoundaryCompiler
