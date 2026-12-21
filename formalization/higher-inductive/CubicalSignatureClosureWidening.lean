import CubicalSignatureNestedInheritedOperands
import CubicalSignatureSymbolicClosures

namespace NatCubical.Glue.Sections.SignatureClosureWidening

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureIntrinsicBoundaries (Local Symbolic)
open SignatureSymbolicClosures (Closure Template Assignment cut)
open SignatureNestedInheritedOperands (widen)

universe m

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  {New Label : Type m} {new : Table SortLabel VarLabel Token New Label}
  (fresh : Table.Checked sorts new)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table new sorts (Before) fresh
set_option hygiene false in
local notation "Retag" => OperationReindex.code (Joined).signature (Sum.inl : earlier.Root → earlier.Root ⊕ New)

variable {source target : DemandScope.{m,m,m} J}
  {sourceNames : Names VarLabel source.Variable} {targetNames : Names VarLabel target.Variable}

/-- Retag every captured operand in its original typed slot. -/
def assignment (entry : Assignment (Before) targetNames source) : Assignment (Joined) targetNames source :=
  fun slot => widen fresh (entry slot)

/-- Widen each branch of an actual represented closure before admission.
Both external templates keep their original token sets. -/
def template : ∀ {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable},
    Template (Before) scope names → Template (Joined) scope names
  | _, _, .ordinary term => .ordinary (widen fresh term)
  | _, _, .positive i d opened body => .positive i d opened (template body)
  | _, _, .external available branches => .external available (fun token chosen => template (branches token chosen))
  | _, _, .externalSmall available branches => .externalSmall available (fun token chosen => template (branches token chosen))

def closure : Closure (Before) targetNames → Closure (Joined) targetNames
  | .direct value => .direct (widen fresh value)
  | .capture body entry => .capture (template fresh body) (assignment fresh entry)

def stack (entries : List (Option (Closure (Before) targetNames))) :
    List (Option (Closure (Joined) targetNames)) :=
  entries.map (Option.map (closure fresh))

theorem stack_lookup (entries : List (Option (Closure (Before) targetNames))) (index : Nat) :
    (stack fresh entries)[index]? = entries[index]?.map (Option.map (closure fresh)) :=
  List.getElem?_map

theorem stack_contains (entries : List (Option (Closure (Before) targetNames))) {index : Nat}
    {found : Closure (Before) targetNames} (exactLookup : entries[index]? = some (some found)) :
    (stack fresh entries)[index]? = some (some (closure fresh found)) := by
  rw [stack_lookup, exactLookup]
  rfl

def settled (entry : Local (Before) targetNames) : Local (Joined) targetNames :=
  ⟨entry.1, entry.2.1, widen fresh entry.2.2⟩

private theorem widen_push (entry : Assignment (Before) targetNames source) {i d}
    (arg : Symbolic (Before) targetNames i d) :
    assignment fresh (entry.push arg) = (assignment fresh entry).push (widen fresh arg) := by
  funext slot
  cases slot <;> rfl

theorem positive_step {fn result : Closure (Before) targetNames} {argument : Local (Before) targetNames}
    (replayed : Closure.Positive fn argument result) :
    Closure.Positive (closure fresh fn) (settled fresh argument) (closure fresh result) := by
  cases replayed with
  | step body entry arg =>
    dsimp only [closure, settled, template]
    rw [widen_push]
    exact .step (template fresh body) (assignment fresh entry) (widen fresh arg)

theorem external_step {fn result : Closure (Before) targetNames} {token : Nat}
    (replayed : Closure.External fn token result) :
    Closure.External (closure fresh fn) token (closure fresh result) := by
  cases replayed with
  | step entry allowed => exact .step (assignment fresh entry) allowed

theorem externalSmall_step {fn result : Closure (Before) targetNames} {token : Nat}
    (replayed : Closure.ExternalSmall fn token result) :
    Closure.ExternalSmall (closure fresh fn) token (closure fresh result) := by
  cases replayed with
  | step entry allowed => exact .step (assignment fresh entry) allowed

/-- Retagging commutes with the typed substitutions used by a closure cut. -/
theorem cut_code (entry : Assignment (Before) targetNames source) {i d}
    (body : Symbolic (Before) sourceNames i d) :
    (cut (Joined) sourceNames targetNames (assignment fresh entry) (widen fresh body)).code =
      Retag ((cut (Before) sourceNames targetNames entry body).code) :=
  (OperationReindex.substitute_code (Joined).signature (Sum.inl : earlier.Root → earlier.Root ⊕ New)
    entry.code body.code).symm

theorem readback_code {fn : Closure (Before) targetNames} {i d} {body : Symbolic (Before) targetNames i d}
    (read : fn.readback = some ⟨i, d, body⟩) :
    ∃ joined : Symbolic (Joined) targetNames i d,
      (closure fresh fn).readback = some ⟨i, d, joined⟩ ∧ joined.code = Retag body.code := by
  cases fn with
  | direct value =>
    cases Option.some.inj read
    exact ⟨_, rfl, rfl⟩
  | capture source entry =>
    cases source with
    | ordinary value =>
      cases Option.some.inj read
      exact ⟨_, rfl, cut_code fresh entry value⟩
    | positive => cases read
    | external => cases read
    | externalSmall => cases read

end
end NatCubical.Glue.Sections.SignatureClosureWidening
