import CubicalSignatureAppendAcceptance

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} {before : Table.Checked sorts old} {after : Table.Checked sorts new}
  {additions : Additions (J := J) old new} {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}}
  {raw : Body (J := J) old}
  (whole : ScopedPackage before after additions sortEq solver raw)
  (policy : ∀ header : Table.Checked sorts (Table.append old new),
    DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C)

local notation "Joined" => Table.appendChecked old new sorts before after
local notation "Appended" => Body.append old new raw additions
local notation "Plan" => whole.scope.plan (policy (Joined))

private theorem indexLabels (i : J.Obj) (d : Nat) :
    whole.named.IndexLaw i d = (raw.IndexLaw i d ⊕ additions.IndexLaw i d) := by
  obtain ⟨_, _, _, _, exactSource⟩ := (Appended).lower_exact (Joined) sortEq solver whole.lowered
  exact congrArg (fun source => source.IndexLaw i d) exactSource

private theorem cellLabels :
    whole.named.Identity = (raw.Identity ⊕ additions.Identity) := by
  obtain ⟨_, _, _, _, exactSource⟩ := (Appended).lower_exact (Joined) sortEq solver whole.lowered
  exact congrArg (fun source => source.Identity) exactSource

def operation (op : (Joined).signature.Operation) : Prop :=
  DeclarativeRaw.PrefixPlan.Conditions (Plan).shape.domains ((Plan).earlier op)

def index (address : whole.named.IndexAddress) : Prop :=
  DeclarativeRaw.LocalCode.Conditions (Plan).shape.domains
    ((Plan).completeScope (whole.scope.direct.index address.2.2).op) ((Plan).shape.index address)

def cell (name : whole.named.Identity) : Prop :=
  ((Joined).signature.head (whole.scope.direct.cell name)).cube = whole.named.dimension name + 1 ∧
    ∀ side, DeclarativeRaw.LocalCode.Conditions (Plan).shape.domains
      ((Plan).completeScope (whole.scope.direct.cell name)) ((Plan).shape.endpoint name side)

/-- Obligations at inherited scopes, read with the actual widened
    policy. The previous acceptance alone need not provide this data
    for a different policy. -/
def InheritedGuards : Prop :=
  (∀ op : before.signature.Operation, operation whole policy (Table.oldTyped old new sorts before after op)) ∧
  (∀ (i : J.Obj) (d : Nat) (law : raw.IndexLaw i d),
    index whole policy ⟨i,d,(indexLabels whole i d).symm ▸ Sum.inl law⟩) ∧
  (∀ name : raw.Identity, cell whole policy ((cellLabels whole).symm ▸ Sum.inl name))

def AddedGuards : Prop :=
  (∀ op : after.signature.Operation, operation whole policy (newTyped before after op)) ∧
  (∀ (i : J.Obj) (d : Nat) (law : additions.IndexLaw i d),
    index whole policy ⟨i,d,(indexLabels whole i d).symm ▸ Sum.inr law⟩) ∧
  (∀ name : additions.Identity, cell whole policy ((cellLabels whole).symm ▸ Sum.inr name))

private theorem actual_obligations :
    (Plan).Conditions ↔
      (∀ op, operation whole policy op) ∧
      (∀ address, index whole policy address) ∧
      (∀ name, cell whole policy name) := by
  constructor
  · rintro ⟨prefixes, laws, dimensions, endpoints⟩
    exact ⟨prefixes, laws, fun name => ⟨dimensions name, fun side => endpoints (name, side)⟩⟩
  · rintro ⟨prefixes, laws, cells⟩
    exact ⟨prefixes, laws, fun name => (cells name).1, fun a => (cells a.1).2 a.2⟩

private theorem from_sum {X L R : Type m} (same : X = (L ⊕ R)) (holds : X → Prop)
    (old : ∀ element : L, holds (same.symm ▸ Sum.inl element))
    (new : ∀ element : R, holds (same.symm ▸ Sum.inr element)) :
    ∀ address, holds address := by
  cases same
  rintro (first | next)
  · exact old first
  · exact new next

/-- The exact guard condition splits at the actual original and
    newly adjoined constructor and law addresses. -/
theorem guards_iff :
    (Plan).Conditions ↔ InheritedGuards whole policy ∧ AddedGuards whole policy := by
  rw [actual_obligations]
  constructor
  · rintro ⟨operations, laws, cells⟩
    exact ⟨⟨fun _ => operations _, fun _ _ _ => laws _, fun _ => cells _⟩,
      ⟨fun _ => operations _, fun _ _ _ => laws _, fun _ => cells _⟩⟩
  · rintro ⟨⟨oldOps, oldIndices, oldCells⟩, ⟨newOps, newIndices, newCells⟩⟩
    refine ⟨?_, ?_, from_sum (cellLabels whole) (cell whole policy) oldCells newCells⟩
    · rintro ⟨root, tag⟩
      cases root with
      | inl root => exact oldOps ⟨root,tag⟩
      | inr root => exact newOps ⟨root,tag⟩
    · rintro ⟨i,d,address⟩
      exact from_sum (indexLabels whole i d) (fun name => index whole policy ⟨i,d,name⟩)
        (oldIndices i d) (newIndices i d) address

/-- When the enlarged policy carries every inherited obligation,
    whole acceptance tests exactly the added obligations. -/
theorem acceptance_iff_added (complete : solver.Complete) (inherited : InheritedGuards whole policy) :
    (Independent.check (Appended) sortEq solver policy).isSome ↔ AddedGuards whole policy := by
  rw [acceptance_iff before after additions sortEq solver raw policy complete whole, guards_iff]
  exact ⟨And.right, fun added => ⟨inherited, added⟩⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
