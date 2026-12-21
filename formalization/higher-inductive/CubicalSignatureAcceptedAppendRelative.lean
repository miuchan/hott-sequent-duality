import CubicalSignatureAppendAcceptance

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open LedgerIteration ConstructorCharts ScheduledTarget
open Signature

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} (before : Table.Checked sorts old) (after : Table.Checked sorts new)

local notation "Joined" => Table.appendChecked old new sorts before after
local notation "Inject" => Table.oldTyped old new sorts before after

namespace Relative

variable {X Y : Diagram.{m,m,m} J}

/-- Read the inherited rows of an actual independently generated widened signature. -/
def reduct (combined : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) X) :
    DemandInterpretation.{m,m,m,m,m,m,m,m,m} (before.signature.profile C) X where
  Row op := combined.Row (Inject op)
  input row slot := combined.input row slot
  output row := combined.output row

variable (original : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (before.signature.profile C) X)

def seedRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) X where
  Row
    | ⟨.inl root,tag⟩ => original.Row ⟨root,tag⟩
    | ⟨.inr _,_⟩ => PEmpty
  input {op} row slot := by
    rcases op with ⟨root,tag⟩
    cases root with
    | inl root => exact original.input (op := ⟨root,tag⟩) row slot
    | inr _ => exact row.elim
  output {op} row := by
    rcases op with ⟨root,tag⟩
    cases root with
    | inl root => exact original.output (op := ⟨root,tag⟩) row
    | inr _ => exact row.elim

variable {additions : Additions (J := J) old new} {raw : Body (J := J) old}
  {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}}
  (whole : ScopedPackage before after additions sortEq solver raw)
  (policy : ∀ header : Table.Checked sorts (Table.append old new),
    DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C)
  (guards : (whole.scope.plan (policy (Table.appendChecked old new sorts before after))).Conditions)

set_option quotPrecheck false in
local notation "Certified" => (whole.accept policy guards).result.certificate
set_option quotPrecheck false in
local notation "Written" => (Certified).lower

/-- Relative initialization retains every old assigned row. It adds
    no rows of newly introduced operations at the seed. -/
def seed : State ((Joined).signature.profile C) where
  carrier := X
  live := { records := seedRows before after original
            templates := ((Written).domains).templates C
            prior := ⟨fun _ _ => False⟩ }

local notation "Seed" => seed before after original whole policy guards
local notation "Theory" => MultiSortedBoundaries.canonicalTheory (Signature.Presentation.lower C (Written)) Seed

noncomputable abbrev Free := ((Theory).canonicalChain Seed).colimit
noncomputable abbrev rows := (Theory).canonicalRecords Seed

noncomputable def unit : DiagramMap X (Free before after original whole policy guards) :=
  ((Theory).canonicalSeed Seed).map

noncomputable def unitRows :
    DemandInterpretation.Map original (reduct before after (rows before after original whole policy guards))
      (unit before after original whole policy guards) where
  row {op} row := ((Theory).canonicalSeed Seed).rows.row (op := Inject op) row
  input {op} row slot := ((Theory).canonicalSeed Seed).rows.input (op := Inject op) row slot
  output {op} row := ((Theory).canonicalSeed Seed).rows.output (op := Inject op) row

theorem full : FullTarget (rows before after original whole policy guards) ((Written).domains.templates C) :=
  (Theory).canonical_full Seed

theorem computes : (Written).RowsCompute (rows before after original whole policy guards) :=
  (ConsequentLaws.rows_compute_iff (Written) _ (full before after original whole policy guards)
    (Certified).typed).mpr ((Theory).canonical_guarded_model Seed)

variable {before after original whole policy guards}

def liftSeed {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) Y}
    {map : DiagramMap X Y} (interpret : DemandInterpretation.Map original (reduct before after target) map) :
    SoundStage Seed target where
  map := map
  rows := {
    row := by
      rintro ⟨root, tag⟩ row
      cases root with
      | inl root => exact interpret.row (op := ⟨root, tag⟩) row
      | inr _ => exact row.elim
    input := by
      rintro ⟨root, tag⟩ row slot
      cases root with
      | inl root => exact interpret.input (op := ⟨root, tag⟩) row slot
      | inr _ => exact row.elim
    output := by
      rintro ⟨root, tag⟩ row
      cases root with
      | inl root => exact interpret.output (op := ⟨root, tag⟩) row
      | inr _ => exact row.elim }
  sound impossible := impossible.elim

/-- The canonical model of the actual accepted widened source is
    strictly free over assigned rows of any original model. -/
theorem initial
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) Y)
    (certified : FullTarget target ((Written).domains.templates C)) (writtenLaws : (Written).RowsCompute target)
    (map : DiagramMap X Y) (interpret : DemandInterpretation.Map original (reduct before after target) map) :
    ∃ extended : DiagramMap (Free before after original whole policy guards) Y,
      Nonempty (DemandInterpretation.Map (rows before after original whole policy guards) target extended) ∧
      composeMap (unit before after original whole policy guards) extended = map ∧
      ∀ other, DemandInterpretation.Map (rows before after original whole policy guards) target other →
        composeMap (unit before after original whole policy guards) other = map → other = extended :=
  (Theory).initial_over_seed Seed target certified (liftSeed interpret)
    ((ConsequentLaws.rows_compute_iff (Written) target certified (Certified).typed).mp writtenLaws)

end Relative

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
