import CubicalSignatureNativeCallRuntime
import CubicalSignatureGeneratedHistoryBindings
import CubicalSignatureGeneratedBoundaryPrimitivePolicy
import CubicalSignatureIntrinsicOutputSemantics

namespace NatCubical.Glue.Sections.SignatureGeneratedEndpointModel

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction LedgerIteration
open DeclarativeRaw.Named (Names)
open InfinitaryOperands (Inputs)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsComputedAtlas (Atlas)
open SignatureKaposiKovacsExternalAtlas (terminalAt)
open SignatureKaposiKovacsConstructorBoundaryBridge (Endpoint)
open SignatureCheckedConstructorSources (singletonTable)
open SignatureComputedBranchAddresses (address)
open SignatureLexicalBoundaryLowering (joinedHeader HeadNames)
open SignatureNativeBoundaryApplications (Binding)
open SignatureNativeBoundaryTranslation (PrimitiveRules)
open SignatureGeneratedBoundaryCompiler (lower policy)
open SignatureGeneratedHistoryBindings (NativeHistory branchBindings)
open SignatureGeneratedClauseCells (scopeNames nativeFace)
open SignatureGeneratedClauseDomains (FreshFields)
open SignatureGeneratedClauseAssembly (SignedAddress Policy Boundary readBoundary face)
open SignatureIntrinsicBoundaries (Extension Realizes CoreOutputCoherence)
open SignatureGeneratedEndpointLocals (localScope readValuation related_of_read)
open SignatureGeneratedBoundaryPrimitivePolicy (lower_noFinite)
open SignatureNativeCallRuntime (Grade rowReader ModelsAt elaborate_from_models)

universe m u

noncomputable section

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

variable (header : Table.Checked sorts (Fresh))

set_option hygiene false in
local notation "Joined" => joinedHeader earlier (Fresh) header
set_option hygiene false in
local notation "Branch" key:arg => address atlas (key).op
set_option hygiene false in
local notation "Variables" key:arg => scopeNames atlas earlier header (Branch key) ((Branch key).reference earlier header)

section History

variable {length : Nat} (history : NativeHistory earlier.table scope length)

set_option hygiene false in
local notation "OrdinalRoot" => SignatureGeneratedHistoryBindings.printRoot history.roots PUnit.unit
set_option hygiene false in
local notation "Registry" => (Joined).numericRegistry (OrdinalRoot) (fun n => ULift.up n)

/-- Use the actual declaration history at the original lexical positions for all selected calls
    in a generated boundary. Only the field and additional primitive rules remain configurable. -/
def fromHistory
    (fields : ∀ op, FreshFields atlas.constructorType.generate earlier header (Registry) op)
    (extra : ∀ key : SignedAddress atlas, Extension (Joined) (Variables key) (Registry)) :
    Policy atlas earlier header (OrdinalRoot) :=
  policy atlas earlier header (OrdinalRoot) fields
    (fun key => branchBindings atlas earlier header (Branch key) history) extra

end History

section Model

variable (printRoot : Nat → earlier.Label ⊕ PUnit.{m+1})

set_option hygiene false in
local notation "Registry" => (Joined).numericRegistry printRoot (fun n => ULift.up n)

variable (fields : ∀ op, FreshFields atlas.constructorType.generate earlier header (Registry) op)
  (bindings : SignedAddress atlas → Nat → Nat → Option (Binding (table := Together) printRoot))
  (extra : ∀ key : SignedAddress atlas, Extension (Joined) (Variables key) (Registry))
  {Y : Diagram.{m,m,m} J} {domains : Signature.Domains (Joined).signature}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier (Registry) environment Value)
  (name : ∀ (Γ : Context.{u}) (op : (Joined).signature.Operation), Inputs Y op → Grade (Y := Y) (Joined) op → Option (Value Γ))
  (key : SignedAddress atlas) {admitted : Nat → Scope.{u} → Prop}

set_option hygiene false in
local notation "Site" => (terminalAt recipe chart (Branch key).choice).scope
set_option hygiene false in
local notation "Source" => SignatureGeneratedFaceEquations.original atlas (Branch key) (face atlas earlier header key)
set_option hygiene false in
local notation "Generated" => policy atlas earlier header printRoot fields bindings extra
set_option hygiene false in
local notation "Output" => rowReader (Joined) environment full name
set_option hygiene false in
local notation "Lexical" => SignatureCompleteTerms.elaborateWithOutput (Registry) environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) (Output) (Site).total (Site).locals

set_option maxHeartbeats 1400000 in
/-- The installed symbolic boundary denotes the native value at its original signed address.
    Recursive calls use the selected model rows and the valuation comes from the actual native slots. -/
theorem boundary_realizes (complete : supplier.Complete) (primitive : PrimitiveRules host environment external admitted)
    (models : ModelsAt (Joined) environment name host (bindings key) admitted) (entered : admitted 0 (Site))
    {valuation : ((Joined).signature.head ((Branch key).reference earlier header).val).inputs.scope.Env Y}
    (observed : readValuation atlas earlier header (Branch key) environment = some valuation)
    (laws : CoreOutputCoherence (Γ := (Site).total) full (Output) external supplier valuation (extra key))
    {body : Boundary atlas earlier header key}
    (found : readBoundary atlas earlier header printRoot (Generated) key = some body) :
    ∃ (domain : Term (Site).total russellUniverse.{u}) (endpoint : Endpoint host (Site) (Source) domain),
      RawTerm.elaborate host (Site) (Source) = some endpoint.value ∧
      (Lexical) (lower (Joined) printRoot (bindings key) 0 (Source)) = some endpoint.value ∧
      Realizes (Joined) (Variables key) environment (Site).total valuation body endpoint.value := by
  let native := nativeFace atlas (Branch key) key.layer key.side
  have actual : RawTerm.elaborate host (Site) (Source) = some native.endpoint.value :=
    SignatureKaposiKovacsDeclarativeProvenance.elaborate_iff.mpr native.endpoint.derives
  have lexical := elaborate_from_models (Joined) environment external full supplier name host (bindings key) admitted
    complete primitive models (Source) 0 (Site) entered actual
  obtain ⟨spelling, spelled, checked, _, makes⟩ := SignatureGeneratedFaceEquations.read_exact atlas earlier header (Branch key)
    (face atlas earlier header key) ((Branch key).names earlier) (HeadNames.numeric (Joined) printRoot fun n => ULift.up n)
    ((Generated).translate key) ((Generated).scope key) found
  have same : spelling = lower (Joined) printRoot (bindings key) 0 (Source) := (Option.some.inj spelled).symm
  subst spelling
  subst body
  exact ⟨native.domain, native.endpoint, actual, lexical,
    checked.derives.interpretsWithOutputNoFinite laws (lower_noFinite (Joined) printRoot (bindings key) 0 (Source))
      (related_of_read atlas earlier header (Branch key) environment observed) lexical⟩

end Model
end
end NatCubical.Glue.Sections.SignatureGeneratedEndpointModel
