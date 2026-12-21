import CubicalSignatureGeneratedClauseCells
import CubicalSignatureAllFaces

namespace NatCubical.Glue.Sections.SignatureGeneratedFaceEquations

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open GeneratedProfiles (CellType)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalAtlas (terminalAt)
open SignatureKaposiKovacsComputedAtlas (Atlas)
open SignatureKaposiKovacsConstructorBoundaryBridge (Endpoint annotationAt)
open SignatureCheckedConstructorSources (singletonTable)
open SignatureComputedBranchAddresses (Address)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureGeneratedClauseCells (LocalScope)
open SignatureLexicalBoundaryLowering (joinedHeader HeadNames)
open AllFaces (faceAt forgetRecent)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {host : Host.{u}} {B : Context.{u}} {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {chart : Map B scope.base}
  (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart PEmpty)

set_option hygiene false in
local notation "Fresh" => singletonTable atlas.constructorType.generate

variable (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := ULift.{m,0} Nat) C sorts sortEq)
  (header : Table.Checked sorts (Fresh)) {operation : (Fresh).RawOperation} (branch : Address atlas operation)

set_option hygiene false in
local notation "Together" => Table.append earlier.table (Fresh)
set_option hygiene false in
local notation "Joined" => joinedHeader earlier (Fresh) header
set_option hygiene false in
local notation "Reference" => branch.reference earlier header
set_option hygiene false in
local notation "Subject" => branch.subject earlier
set_option hygiene false in
local notation "Head" => (Joined).signature.head (Reference).val
set_option hygiene false in
local notation "CellTypeAt" => atlas.constructorType.resultAt (atlas.encodeChoice branch.choice)
set_option hygiene false in
local notation "Terminal" => terminalAt recipe chart branch.choice

/-- The chosen identity layer is both an actual written layer and the corresponding coordinate of the checked head. -/
structure Face (degree : Nat) where
  coordinate : Fin (degree + 1)
  visible : coordinate.val < (CellTypeAt).identityDepth
  side : Bool

variable {degree : Nat} (face : Face atlas branch degree)

def original : RawTerm := (CellTypeAt).endpointAt ⟨face.coordinate.val, face.visible⟩ face.side

theorem native_endpoint :
    ∃ (source annotation : RawTerm) (domain : Term (Terminal).scope.total russellUniverse.{u}),
      (Terminal).written = .decode source ∧ annotationAt source face.coordinate.val = some annotation ∧
      RawTerm.code host (Terminal).scope annotation = some domain ∧
      Nonempty (Endpoint host (Terminal).scope (original atlas branch face) domain) := by
  obtain ⟨source, selected, all⟩ := atlas.terminal_faces branch.choice ⟨face.coordinate.val, face.visible⟩
  obtain ⟨annotation, domain, exactAnnotation, checked, endpoint⟩ := all face.side
  exact ⟨source, annotation, domain, selected, exactAnnotation, checked, endpoint⟩

variable (names : ∀ key : (Together).RawReference (Subject), Names VarLabel ((Together).rawLayout key.val).Slot)
  {registry : HeadResolution.Registry (Joined).interleaved} (heads : HeadNames (Joined) registry)

set_option hygiene false in
local notation "Variables" => ((Joined).inputFit (Reference).val).bindings (names ((Joined).rawReference (Reference)))

variable (translate : RawTerm → Option (SignatureCompleteTerms.Raw registry))
  (localScope : LocalScope (Joined) (Variables) registry)

def read : Option (Symbolic (Joined) (Variables) (Head).sort (degree - face.coordinate.val)) :=
  (translate (original atlas branch face)).bind fun source =>
    ((localScope.clause (Joined) (Variables) registry source).check heads (Head).sort (degree - face.coordinate.val)).map fun checked => checked.body

theorem read_exact {body : Symbolic (Joined) (Variables) (Head).sort (degree - face.coordinate.val)}
    (found : read atlas earlier header branch face names heads translate localScope = some body) :
    ∃ source, translate (original atlas branch face) = some source ∧
      ∃ checked, (localScope.clause (Joined) (Variables) registry source).check heads (Head).sort (degree - face.coordinate.val) = some checked ∧
        checked.body = body := by
  obtain ⟨source, translated, checked⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨bodyAt, checkedAt, same⟩ := Option.map_eq_some_iff.mp checked
  exact ⟨source, translated, bodyAt, checkedAt, same⟩

/-- A checked face is weakened only after checking at its original degree. The index equation
    compares that term with the same signed coordinate of the higher output. -/
def equation (body : Symbolic (Joined) (Variables) (Head).sort (degree - face.coordinate.val)) :
    Independent.Equation (J := J) (Together) (Head).sort degree :=
  ⟨Subject, ⟨(Head).sort, degree + 1, J.id (Head).sort, faceAt face.coordinate face.side⟩,
    names, fun _ => (body.restrict (forgetRecent degree face.coordinate.val)).term⟩

end
end NatCubical.Glue.Sections.SignatureGeneratedFaceEquations
