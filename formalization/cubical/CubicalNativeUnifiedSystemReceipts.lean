import CubicalNativeUnifiedCCHMNormalization
import CubicalParameterFullWallSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.SystemReceipts

open BoundSides (Dimension)
open Lexical (TypeReading)
open WrittenNat (Recognizer)
open MixedNat (rowScope rowForm SystemEvidence systemTable systemReading)
open NativeCutProof (ofReading ofReading_normalReading)
open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

noncomputable section

variable {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n}
  {decls : VariableDeclarations scope}

private abbrev faces (scope : Telescope c n) (guards : Fin width → Dimension scope.dimensionCount) :=
  fun i => (WrittenFace.ofScoped scope (guards i)).interpret

/-- A finite generator test for the actual union of all written row faces. -/
def coverTest (basis : FiniteGenerators c) (scope : Telescope c n)
    (guards : Fin width → Dimension scope.dimensionCount) : Bool :=
  basis.sites.all fun site =>
    (List.ofFn (fun i => (faces scope guards i).test.exposed site.2)).any id

theorem coverTest_exact (basis : FiniteGenerators c) (scope : Telescope c n)
    (guards : Fin width → Dimension scope.dimensionCount) :
    coverTest basis scope guards = true ↔ ∀ {d} (point : c.At d), ∃ i, (faces scope guards i).face.holds point := by
  have atSite {d : Nat} (point : c.At d) :
      (List.ofFn (fun i => (faces scope guards i).test.exposed point)).any id = true ↔
        ∃ i, (faces scope guards i).face.holds point := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨value, member, on⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      exact ⟨i, ((faces scope guards i).test.exposed_iff point).mp on⟩
    · rintro ⟨i, on⟩
      exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ((faces scope guards i).test.exposed_iff point).mpr on⟩
  constructor
  · intro covered d point
    obtain ⟨site, present, sub, same⟩ := basis.covers point
    obtain ⟨i, on⟩ := (atSite site.2).mp (List.all_eq_true.mp covered site present)
    exact ⟨i, same ▸ (faces scope guards i).face.stable on sub⟩
  · intro covered
    exact List.all_eq_true.mpr fun site _ => (atSite site.2).mpr (covered site.2)

variable (host : Host) (recognizer : Recognizer)
  (type : Source (.russell .formation) n scope.dimensionCount)
  (guards : Fin width → Dimension scope.dimensionCount)
  (writtenRows : Fin width → Source .check n scope.dimensionCount)

/-- The actual top-level checked system, before the ordinary compiler
    replaces the retained branch proofs with the assembled supplied member. -/
structure Packet where
  formation : TypeReading c
  formed : Derives host recognizer (_decls := decls) type (.russell .formation) formation
  rows : ∀ i, SurfaceAt (rowScope scope (guards i)) (rowForm formation.expected.form scope (guards i))
  checked : ∀ i, Derives host recognizer (_decls := decls.faceExtension (faces scope guards i).face)
    (writtenRows i) (.check ⟨⟨_, rowForm formation.expected.form scope (guards i)⟩, none⟩) (rows i)
  evidence : SystemEvidence formation.expected.form guards rows

namespace Packet

variable {host recognizer type guards writtenRows}
variable (packet : Packet host recognizer (decls := decls) type guards writtenRows)

abbrev table := systemTable packet.formation.expected.form guards packet.rows packet.evidence
abbrev reading := systemReading packet.formation.expected.form guards packet.rows packet.evidence
abbrev compiled := NativeSystemProofTables.compiled packet.table

theorem accepts : Derives host recognizer (_decls := decls) (.system type guards writtenRows) .synth packet.reading :=
  .system packet.formed packet.checked packet.evidence

theorem runs : run host recognizer scope decls (.system type guards writtenRows) .synth = some packet.reading :=
  (run_iff host recognizer _ _ _).mpr packet.accepts

theorem compiles : NativeTerms.compile host recognizer (.raw (.system type guards writtenRows) : Written scope decls .synth) =
    some packet.compiled := by
  simp only [NativeTerms.compile, packet.runs, Option.bind_some, NativeTerms.termReading, Option.map_some]
  exact congrArg some (ofReading_normalReading packet.compiled)

theorem branch_compiles (i : Fin width) :
    NativeTerms.compile host recognizer
      (.raw (writtenRows i) : Written (rowScope scope (guards i)) (decls.faceExtension (faces scope guards i).face)
        (.check ⟨⟨_, rowForm packet.formation.expected.form scope (guards i)⟩, none⟩)) =
      some (NativeSystemProofTables.branchProof packet.table i) := by
  simp only [NativeTerms.compile, (run_iff host recognizer _ _ _).mpr (packet.checked i),
    Option.bind_some, NativeTerms.termReading, Option.map_some]
  rfl

/-- Specializing the compiled whole system to a row agrees by the native
    checked conversion with the original compiled branch. -/
theorem branch_replay (i : Fin width) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (NativeSystemProofTables.restricted packet.table i) (NativeSystemProofTables.branchProof packet.table i) :=
  NativeSystemProofTables.full_branch packet.table i

end Packet

/-- Recover all row judgments from any accepted original system derivation. -/
theorem accepted_packet {reading : SurfaceReading scope}
    (accepted : Derives host recognizer (_decls := decls) (.system type guards writtenRows) .synth reading) :
    ∃ packet : Packet host recognizer (decls := decls) type guards writtenRows, packet.reading = reading := by
  cases accepted with
  | system formed checked evidence => exact ⟨⟨_, formed, _, checked, evidence⟩, rfl⟩

/-- Use the finite cover decision when a basis is available while retaining
    the supplied exact native overlap conversions. -/
def packetOfFinite {formation : TypeReading c}
    (formed : Derives host recognizer (_decls := decls) type (.russell .formation) formation)
    (rows : ∀ i, SurfaceAt (rowScope scope (guards i)) (rowForm formation.expected.form scope (guards i)))
    (checked : ∀ i, Derives host recognizer (_decls := decls.faceExtension (faces scope guards i).face)
      (writtenRows i) (.check ⟨⟨_, rowForm formation.expected.form scope (guards i)⟩, none⟩) (rows i))
    (basis : FiniteGenerators c)
    (covers : coverTest basis scope guards = true)
    (overlap : ∀ i j, NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (s := .face scope (CheckedTermSystems.intersection (faces scope guards i).face (faces scope guards j).face))
      (NativeSystemProofTables.cutOn (rows i).term.read.allowCuts fun active => active.1)
      (NativeSystemProofTables.cutOn (rows j).term.read.allowCuts fun active => active.2)) :
    Packet host recognizer (decls := decls) type guards writtenRows :=
  ⟨formation, formed, rows, checked, ⟨(coverTest_exact basis scope guards).mp covers, overlap⟩⟩

private def retain {A : Type u} (check : Option A) : Option {value : A // check = some value} :=
  match check with
  | none => none
  | some value => some ⟨value, rfl⟩

private theorem retain_some {A : Type u} {check : Option A} {value : A} (found : check = some value) :
    retain check = some ⟨value, found⟩ := by
  cases found
  rfl

abbrev EvidenceReader (scope : Telescope c n) (guards : Fin width → Dimension scope.dimensionCount) :=
  (formation : TypeReading c) →
  (rows : ∀ i, SurfaceAt (rowScope scope (guards i)) (rowForm formation.expected.form scope (guards i))) →
  Option (PLift (SystemEvidence formation.expected.form guards rows))

/-- Read the original checked rows in their own face telescopes before
    the ordinary compiler assembles them. The final evidence reader can
    use a finite cover test and a caller's independently checked overlaps. -/
def readWith (evidence : EvidenceReader scope guards) :
    Option (Packet host recognizer (decls := decls) type guards writtenRows) := do
  let formation ← retain (run host recognizer scope decls type (.russell .formation))
  let rows ← allTable fun i =>
    retain (run host recognizer (rowScope scope (guards i))
      (decls.faceExtension (faces scope guards i).face) (writtenRows i)
      (.check ⟨⟨_, rowForm formation.val.expected.form scope (guards i)⟩, none⟩))
  (match evidence formation.val (fun i => (rows i).val) with
  | none => none
  | some checked =>
    some ⟨formation.val, (run_iff host recognizer _ _ _).mp formation.property, fun i => (rows i).val,
      (fun i => (run_iff host recognizer _ _ _).mp (rows i).property), checked.down⟩)

private def originalEvidence (scope : Telescope c n) (guards : Fin width → Dimension scope.dimensionCount) :
    EvidenceReader scope guards := by
  classical
  exact fun formation rows => if checked : SystemEvidence formation.expected.form guards rows then some ⟨checked⟩ else none

/-- Retain the receipts of the existing unified system check, with its
    original evidence test. -/
def read : Option (Packet host recognizer (decls := decls) type guards writtenRows) :=
  readWith host recognizer type guards writtenRows (originalEvidence scope guards)

theorem read_packet (packet : Packet host recognizer (decls := decls) type guards writtenRows) :
    read host recognizer type guards writtenRows = some packet := by
  have formed := (run_iff host recognizer type (.russell .formation) packet.formation).mpr packet.formed
  have checked i := (run_iff (scope := rowScope scope (guards i))
    (decls := decls.faceExtension (faces scope guards i).face) host recognizer (writtenRows i)
    (.check ⟨⟨_, rowForm packet.formation.expected.form scope (guards i)⟩, none⟩) (packet.rows i)).mpr (packet.checked i)
  have rows := allTable_complete
    (fun i => retain (run host recognizer (rowScope scope (guards i))
      (decls.faceExtension (faces scope guards i).face) (writtenRows i)
      (.check ⟨⟨_, rowForm packet.formation.expected.form scope (guards i)⟩, none⟩)))
    (fun i => ⟨packet.rows i, checked i⟩) (fun i => retain_some (checked i))
  simp only [read, readWith, retain_some formed, Option.bind_eq_bind, Option.bind_some]
  rw [rows]
  simp only [Option.bind_some, originalEvidence, dite_eq_left packet.evidence]

theorem read_complete {reading : SurfaceReading scope}
    (accepted : Derives host recognizer (_decls := decls) (.system type guards writtenRows) .synth reading) :
    ∃ packet, read host recognizer (decls := decls) type guards writtenRows = some packet ∧ packet.reading = reading := by
  obtain ⟨packet, same⟩ := accepted_packet host recognizer type guards writtenRows accepted
  exact ⟨packet, read_packet host recognizer type guards writtenRows packet, same⟩

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.SystemReceipts
