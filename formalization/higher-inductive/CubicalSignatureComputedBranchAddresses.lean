import CubicalSignatureKaposiKovacsComputedAtlas

namespace NatCubical.Glue.Sections.SignatureComputedBranchAddresses

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalAtlas (Choices readChoice readChoice_exact choice_has_tags)
open SignatureKaposiKovacsComputedAtlas (Atlas)
open SignatureCheckedConstructorSources (singletonTable)
open SignatureLexicalBoundaryLowering (joinedHeader)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {host : Host.{u}} {B : Context.{u}} {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {chart : Map B scope.base}
  (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart PEmpty)

set_option hygiene false in
local notation "Atom" => ULift.{m,0} Nat
set_option hygiene false in
local notation "Fresh" => singletonTable atlas.constructorType.generate

/-- Retain the declaration's own variable names at the terminal scope of its selected branch. -/
def terminalNames : ∀ {Slots : Type m} (source : Written SortLabel VarLabel Atom Slots)
    (layout : Layout.{m}), layout.Slot = Slots → (choice : source.Choice) →
      Names VarLabel (source.layout layout choice).Slot
  | _, .result names _, _, same, _ => same.symm ▸ names
  | _, .product I _ _ body, layout, same, choice =>
    terminalNames body (.extend layout I) (congrArg (fun earlier : Type m => earlier ⊕ I) same) choice
  | _, .external _ _ branches, layout, same, choice => terminalNames (branches choice.1) layout same choice.2

def operationNames {Root Label : Type m} (table : Table SortLabel VarLabel Atom Root Label)
    (operation : table.RawOperation) : Names VarLabel (table.rawLayout operation).Slot :=
  terminalNames (table.declare operation.1) .empty rfl operation.2

def name (tokens : List Nat) : Table.HeadName (RootLabel := PUnit.{m+1}) (Token := Atom) :=
  (PUnit.unit, tokens.map ULift.up)

def raw (choice : Choices.{u,m} recipe chart) : (Fresh).RawOperation :=
  ⟨PUnit.unit, atlas.encodeChoice choice⟩

/-- Resolving a branch of the generated singleton table reads the original tape unchanged. -/
theorem read_fresh (tokens : List Nat) :
    (Fresh).rawLookup (name tokens) = (readChoice recipe chart tokens).map (raw atlas) := by
  change (atlas.constructorType.generate.readChoice (tokens.map ULift.up)).map
    (fun choice => (⟨PUnit.unit, choice⟩ : (Fresh).RawOperation)) = _
  rw [atlas.generated_read]
  cases readChoice recipe chart tokens <;> rfl

theorem raw_surjective : Function.Surjective (raw atlas) := by
  rintro ⟨⟨⟩, choice⟩
  obtain ⟨prior, rfl⟩ := atlas.encodeChoice_surjective choice
  exact ⟨prior, rfl⟩

/-- Every fresh operation admits an actual native choice and a tape which resolves to it.
    Alias tapes continue to use the original native reader. -/
structure Address (op : (Fresh).RawOperation) where
  choice : Choices.{u,m} recipe chart
  tokens : List Nat
  selected : readChoice recipe chart tokens = some choice
  same : raw atlas choice = op

theorem address_exists (op : (Fresh).RawOperation) : Nonempty (Address atlas op) := by
  obtain ⟨choice, same⟩ := raw_surjective atlas op
  obtain ⟨tokens, selected⟩ := choice_has_tags recipe chart choice
  exact ⟨⟨choice, tokens, (readChoice_exact recipe chart tokens choice).mpr selected, same⟩⟩

def address (op : (Fresh).RawOperation) : Address atlas op := Classical.choice (address_exists atlas op)

variable (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Atom) C sorts sortEq)
  (header : Table.Checked sorts (Fresh))

set_option hygiene false in
local notation "Together" => Table.append earlier.table (Fresh)
set_option hygiene false in
local notation "Joined" => joinedHeader earlier (Fresh) header

theorem read_joined (tokens : List Nat) :
    (Together).rawLookup (Table.newName (name tokens)) =
      (readChoice recipe chart tokens).map (fun choice => Table.newRaw earlier.table (Fresh) (raw atlas choice)) := by
  rw [Table.lookup_new_raw, read_fresh, Option.map_map]
  rfl

theorem read_checked (tokens : List Nat) :
    (Joined).names.lookup (Table.newName (name tokens)) =
      (readChoice recipe chart tokens).map
        (fun choice => (Joined).typedOperation (Table.newRaw earlier.table (Fresh) (raw atlas choice))) := by
  have rebuilt := congrArg (fun read => read.map (Joined).typedOperation)
    ((Joined).raw_lookup_iff (Table.newName (name tokens)))
  rw [Option.map_map, show (Joined).typedOperation ∘ (Joined).rawOperation = id from
    funext (Joined).typed_raw_inverse, Option.map_id] at rebuilt
  exact rebuilt.trans (by rw [read_joined, Option.map_map]; rfl)

namespace Address

variable {atlas} {op : (Fresh).RawOperation} (found : Address atlas op)

def subject := Table.newName (OldLabel := earlier.Label) (name found.tokens)

def reference : (Joined).names.Reference (found.subject earlier) :=
  ⟨(Joined).typedOperation (Table.newRaw earlier.table (Fresh) op),
    ((Joined).names.exact _ _).mp (by rw [show found.subject earlier = Table.newName (name found.tokens) from rfl,
      read_checked atlas earlier header, found.selected, Option.map_some, found.same])⟩

theorem raw_exact : ((Joined).rawReference (found.reference earlier header)).val = Table.newRaw earlier.table (Fresh) op :=
  (Joined).raw_typed_inverse _

theorem layout_exact : (Together).rawLayout ((Joined).rawReference (found.reference earlier header)).val = (Fresh).rawLayout op := by
  rw [found.raw_exact earlier header]
  rfl

def names (ref : (Together).RawReference (found.subject earlier)) := operationNames (Together) ref.val

end Address

end
end NatCubical.Glue.Sections.SignatureComputedBranchAddresses
