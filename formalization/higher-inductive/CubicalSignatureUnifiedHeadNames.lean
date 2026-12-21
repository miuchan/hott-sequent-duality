import CubicalSignatureHeadResolution
import CubicalSignatureProfileSource

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler

universe m

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root RootLabel : Type m}

namespace ExternalReader

variable (printToken : Nat → Token)

/-- Read numeric identifiers using the original name reader at each
selected external binder of the checked written profile. -/
def numeric : ∀ {prior : Arity J} {declaration : Telescope J prior},
    ExternalReader Token declaration → HeadResolution.Reader declaration
  | _, _, .result => .result
  | _, _, .product child => .smallProduct (numeric child)
  | _, _, .external names branches =>
    .external ⟨fun number => names.lookup (printToken number), fun number => names.denotes (printToken number),
      fun number value => names.exact (printToken number) value⟩ (fun branch => numeric (branches branch))

theorem select_numeric {prior : Arity J} {decl : Telescope J prior} (reader : ExternalReader Token decl)
    (tokens : List Nat) :
    (reader.numeric printToken).select tokens = reader.read (tokens.map printToken) := by
  induction reader generalizing tokens with
  | result => cases tokens <;> rfl
  | product child ih => exact ih tokens
  | external names child ih =>
    cases tokens with
    | nil => rfl
    | cons first tail =>
      change (names.lookup (printToken first)).bind (fun branch =>
        ((child branch).numeric printToken).select tail |>.map (Sigma.mk branch)) =
          (names.lookup (printToken first)).bind (fun branch =>
          ((child branch).read (tail.map printToken)).map (Sigma.mk branch))
      simp only [ih]

end ExternalReader

namespace Table.Checked

open DeclarativeRaw.Named (Names)

variable {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table) (printRoot : Nat → RootLabel) (printToken : Nat → Token)

def printedName (root : Nat) (tokens : List Nat) : RootLabel × List Token :=
  (printRoot root, tokens.map printToken)

/-- The complete lexical frontend and the named body checker now
resolve heads from the same checked table and external branch tree. -/
def numericRegistry : HeadResolution.Registry header.interleaved where
  constructors := ⟨fun number => table.names.lookup (printRoot number),
    fun number => table.names.denotes (printRoot number), fun number root => table.names.exact (printRoot number) root⟩
  binders root := (header.declarations root).reader.numeric printToken

theorem numeric_lookup (root : Nat) (tokens : List Nat) :
    (header.numericRegistry printRoot printToken).lookup root tokens =
      header.directLookup (printedName printRoot printToken root tokens) := by
  unfold HeadResolution.Registry.lookup numericRegistry directLookup printedName
  apply Option.bind_congr
  intro name _
  let atRoot (entry : (header.declarations name).telescope.Instance) : header.interleaved.Operation :=
    ⟨name, entry⟩
  exact congrArg (Option.map atRoot)
    ((header.declarations name).reader.select_numeric printToken tokens)

theorem numeric_resolution (root : Nat) (tokens : List Nat) (op : header.interleaved.Operation) :
    (header.numericRegistry printRoot printToken).resolves root tokens op ↔
      header.directResolution (printedName printRoot printToken root tokens) op :=
  ((header.numericRegistry printRoot printToken).lookup_iff root tokens op).symm.trans
    ((congrArg (· = some op) (header.numeric_lookup printRoot printToken root tokens)).to_iff.trans
      (header.direct_lookup_iff _ op))

theorem numeric_denotes {root : Nat} {tokens : List Nat}
    (op : {operation : header.signature.Operation //
      (header.numericRegistry printRoot printToken).resolves root tokens (header.interleaved.decode operation)}) :
    header.names.denotes (printedName printRoot printToken root tokens) op.val :=
  (header.numeric_resolution printRoot printToken root tokens _).mp op.property

/-- Both readers select the identical typed operation and fail on
the identical unresolved or surplus external tags. -/
theorem numeric_check (root : Nat) (tokens : List Nat) :
    ((header.numericRegistry printRoot printToken).check root tokens).map Subtype.val =
      header.names.lookup (printedName printRoot printToken root tokens) := by
  let registry := header.numericRegistry printRoot printToken
  let recorded := printedName printRoot printToken root tokens
  have lookup := header.numeric_lookup printRoot printToken root tokens
  change (registry.check root tokens).map Subtype.val = (header.directLookup recorded).map header.interleaved.encode
  rw [← lookup]
  unfold HeadResolution.Registry.check
  rw [Option.map_map]
  exact Option.attachWith_map_val header.interleaved.encode (registry.lookup root tokens) _

end Table.Checked

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler
