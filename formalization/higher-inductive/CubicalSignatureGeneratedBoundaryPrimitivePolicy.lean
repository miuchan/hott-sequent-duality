import CubicalSignatureGeneratedBoundaryCompiler
import CubicalSignatureFiniteCallPositions
import CubicalSignatureGeneratedHistoryBindings

namespace NatCubical.Glue.Sections.SignatureGeneratedBoundaryPrimitivePolicy

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open InfinitaryOperands (Slot)
open SignatureGeneratedComputations (Child Position HasFiniteCall NoFiniteCall)
open SignatureNestedInfinitary (Resolved)
open SignatureKaposiKovacsSyntax (Host RawTerm Scope)
open SignatureIdentityCompiler (Binder)
open SignatureGeneratedBoundaryCompiler (dispatch dispatch_exact lower)
open SignatureNativeBoundaryTranslation (translate)
open SignatureNativeBoundaryApplications (Binding Call)
open SignatureGeneratedHistoryBindings (Opening)

universe m u

section Grammar

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}

set_option hygiene false in
local notation "Lexical" => SignatureCompleteTerms.Raw registry

private theorem noFinite_of_children {source : Lexical}
    (root : ∀ head tokens count (operands : Fin count → Lexical), source ≠ .finiteCall head tokens count operands)
    (children : ∀ {child}, Child source child → NoFiniteCall child) : NoFiniteCall source := by
  have below {node : Lexical} (path : Position source node) : node = source ∨ NoFiniteCall node := by
    induction path with
    | here => exact Or.inl rfl
    | descend _ edge induction =>
      rcases induction with rfl | clean
      · exact Or.inr (children edge)
      · exact Or.inr (NoFiniteCall.atChild edge clean)
  rintro ⟨head, tokens, count, operands, ⟨path⟩⟩
  rcases below path with same | finiteFree
  · exact root head tokens count operands same.symm
  · exact finiteFree (HasFiniteCall.root head tokens count operands)

theorem call_noFinite {head tokens}
    (operands : ∀ branch : Resolved registry head tokens, Slot branch.val → Lexical)
    (clean : ∀ branch slot, NoFiniteCall (operands branch slot)) :
    NoFiniteCall (.call head tokens operands) := by
  apply noFinite_of_children
  · intro _ _ _ _ impossible
    cases impossible
  · intro child edge
    cases edge with
    | callArgument branch _ slot => exact clean branch slot

/-- The structural translation introduces no finite calls. It suffices
to check successful custom selections at native subterm sizes. -/
theorem translate_noFinite (select : Nat → RawTerm → Option Lexical) (depth : Nat) (source : RawTerm)
    (clean : ∀ d child result, sizeOf child ≤ sizeOf source → select d child = some result → NoFiniteCall result) :
    NoFiniteCall (translate select depth source) := by
  induction source generalizing depth <;> rw [translate] <;> split
  all_goals first
    | exact clean _ _ _ (Nat.le_refl _) (by assumption)
    | apply noFinite_of_children
      · intro _ _ _ _ impossible
        cases impossible
      · intro child edge
        cases edge <;> apply_assumption <;> intro d nested result bounded selected <;>
          exact clean d nested result (Nat.le_trans bounded (by simp_wf <;> omega)) selected

end Grammar

section Generated

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Root RootLabel : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel (ULift.{m,0} Nat) Root RootLabel}
  (header : Table.Checked sorts table) (printRoot : Nat → RootLabel)
  (bindings : Nat → Nat → Option (Binding (table := table) printRoot))

set_option hygiene false in
local notation "Lexical" => SignatureCompleteTerms.Raw (header.numericRegistry printRoot ULift.up)

/-- Generated constructor calls use the selected arbitrary-slot
application. Each retained operand is a proper original native subterm. -/
theorem lower_noFinite (depth : Nat) (source : RawTerm) :
    NoFiniteCall (lower header printRoot bindings depth source) := by
  induction source using (measure (fun term : RawTerm => sizeOf term)).wf.induction generalizing depth with
  | h source earlier =>
    unfold lower
    apply translate_noFinite
    intro nestedDepth child result bounded selected
    obtain ⟨located, _, rfl⟩ := dispatch_exact header printRoot bindings selected
    unfold Call.term
    apply call_noFinite
    intro branch slot
    unfold Call.children
    apply earlier
    exact Nat.lt_of_lt_of_le (located.operand_smaller (header := header) _) bounded

theorem dispatch_noFinite {depth : Nat} {source : RawTerm} {result : Lexical}
    (found : dispatch header printRoot bindings depth source = some result) : NoFiniteCall result := by
  have same : lower header printRoot bindings depth source = result := by
    cases source <;> rw [lower, translate, found]
  exact same ▸ lower_noFinite header printRoot bindings depth source

end Generated

section Opened

/-- A reached native scope is described by its actual lexical openings.
The number of added positions is derived from those openings. -/
def Admitted (initial : Scope.{u}) (depth : Nat) (reached : Scope.{u}) : Prop :=
  Nonempty (Opening initial depth reached)

namespace Admitted

theorem here (initial : Scope.{u}) : Admitted initial 0 initial :=
  ⟨.here⟩

theorem motive {initial reached : Scope.{u}} {depth : Nat} (admitted : Admitted initial depth reached)
    (binder : Binder reached.total) : Admitted initial (depth + 2) (reached.underMotive binder) := by
  obtain ⟨opened⟩ := admitted
  exact ⟨.motive opened binder⟩

theorem external {initial reached : Scope.{u}} {depth : Nat} (admitted : Admitted initial depth reached)
    (domain : Fibrant.{u+1,u} reached.base) : Admitted initial depth (reached.underExternal domain) := by
  obtain ⟨opened⟩ := admitted
  exact ⟨.external opened domain⟩

end Admitted

end Opened

end NatCubical.Glue.Sections.SignatureGeneratedBoundaryPrimitivePolicy
