import CubicalSignatureNativeCompiledProfileTableMaps
import CubicalSignatureNativeCompiledBinaryTableExample

namespace NatCubical.Glue.Sections.SignatureNativeVaryingFiniteTableExample

open SignatureNativeCompiledProfileTables
  (Profiles Slots Coordinates GuardCoordinates q selection theory compiled firstChart arityIso guardIso guard_inclusion selectedIndex
    boundary_reads completion FiniteProfiles)
open SignatureNativeCompiledProfileTableMaps (guardedAction mappingIso)
open SignatureNativeCompiledFiniteTableTower (Discrete)
open SignatureNativeCompiledBinaryTableExample (model vertex distinct)
open SignatureNativeCompiledTableTower (Index entry)
open SignatureNativeCompiledAttachmentTower (rawSeed rawGuard)
open SignatureNativeGuardedCellFilling (faceContext pullFace inclusion)
open SignatureNativePrefixRelativeMapSpaces (snd)
open SignatureNativePrefixRecursiveCellTower (Object Algebra)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

noncomputable section

def width (profile : Bool) : Nat := if profile then 2 else 1
abbrev Branch (profile : Bool) := Fin (width profile)

theorem widths : width false = 1 ∧ width true = 2 := ⟨rfl, rfl⟩

def picked : (profile : Bool) → Branch profile
  | false => ⟨0, by decide⟩
  | true => ⟨1, by decide⟩

def face : CofibrantParameterFace Cofibrations.original (Profiles Bool Clock.{0}) :=
  pullFace clockGuard (snd (Discrete Bool) Clock)

abbrev selected := selection Branch face picked

theorem selects : selected.thenMap (q Branch) = inclusion face := rfl

abbrev rule := compiled Branch face selected selects
abbrev rawTheory := theory Branch face selected selects
abbrev seed : Object Index.{0} := rawSeed (entry := entry) model
abbrev chart := firstChart Branch face selected selects model
abbrev action := guardedAction Branch face selected selects

def profile (wide side : Bool) : (faceContext face).At 0 :=
  ⟨(⟨wide⟩, ⟨endPosition side⟩), (clockGuard_iff.{0} _).mpr ⟨side, rfl⟩⟩

def namedTable (wide side : Bool) : (GuardCoordinates Branch face seed).At 0 :=
  ⟨⟨(profile wide side).val, fun slot => vertex (decide (slot.val ≠ 0))⟩, (profile wide side).property⟩

/-- The same compiled rule has one or two actual slots according to
    the external profile. Both profiles support the original sign. -/
def actual (wide side : Bool) : (rawGuard rule model).total.At 0 :=
  chart.guards.backward.apply ((guardIso Branch face selected selects seed).backward.apply (namedTable wide side))

theorem reads_table (wide side : Bool) :
    (guardIso Branch face selected selects seed).forward.apply (chart.guards.forward.apply (actual wide side)) =
      namedTable wide side :=
  (congrArg (guardIso Branch face selected selects seed).forward.apply (chart.guards.forward_backward _)).trans
    ((guardIso Branch face selected selects seed).forward_backward _)

private theorem selected_slot {d : Nat} (point : (GuardCoordinates Branch face seed).At d) :
    selectedIndex Branch face selected selects seed point = picked point.val.1.1.down := rfl

/-- On either signed clock the narrow profile returns its sole slot
    and the wide profile returns its second, different, member. -/
theorem reads_boundary (wide side : Bool) :
    (rule.boundary.map model).apply (actual wide side) = vertex wide := by
  let raw := chart.guards.forward.apply (actual wide side)
  have original := congrArg (fun map => map.apply (actual wide side)) chart.onBoundary
  have read := boundary_reads Branch face selected selects seed raw
  rw [selected_slot] at read
  have data := congrArg (fun table : (GuardCoordinates Branch face seed).At 0 =>
    table.val.2 (picked table.val.1.1.down)) (reads_table wide side)
  have exactValue : (namedTable wide side).val.2 (picked (namedTable wide side).val.1.1.down) = vertex wide := by
    cases wide <;> rfl
  exact original.trans (read.trans (data.trans exactValue))

theorem different_profiles (side : Bool) :
    (rule.boundary.map model).apply (actual false side) ≠ (rule.boundary.map model).apply (actual true side) := by
  rw [reads_boundary, reads_boundary]
  exact distinct

private def evaluation : Map (rawTheory.input.obj seed).total seed.total where
  apply point :=
    let observed := (arityIso Branch face selected selects seed).forward.apply point
    observed.2 (picked observed.1.1.down)
  natural point sub := congrArg (fun table : (Coordinates Branch Clock.{0} seed.total).At _ =>
    table.2 (picked table.1.1.down)) ((arityIso Branch face selected selects seed).forward.natural point sub)

/-- The profile-dependent coordinate evaluation is a literal algebra
    of the single varying raw signature. -/
def evaluated : Algebra rawTheory where
  carrier := seed
  operation := ⟨evaluation, Map.equal_of_apply_eq fun point => by
    cases seed.project.apply (evaluation.apply point)
    cases (rawTheory.input.obj seed).project.apply point
    rfl⟩
  agrees := Map.equal_of_apply_eq fun point => by
    have exactAt := congrArg (fun table : (Coordinates Branch Clock.{0} seed.total).At _ =>
      table.2 (picked table.1.1.down)) (guard_inclusion Branch face selected selects seed point)
    exact exactAt.trans ((boundary_reads Branch face selected selects seed point).trans
      (congrArg ((guardIso Branch face selected selects seed).forward.apply point).val.2
        (selected_slot ((guardIso Branch face selected selects seed).forward.apply point)))).symm

theorem finite : FiniteProfiles Branch :=
  fun profile => ⟨width profile, id, fun slot => ⟨slot, rfl⟩⟩

variable {O : OrdinalShape.{0}} {start : O.Index}
  (noLast : ∀ stage, ∃ later, O.before stage later) (least : ∀ stage, O.atOrBefore start stage)

/-- The same genuinely varying rule uses the completed compiled
    attachment comparison in every exterior cubical rank. -/
def allRanks : Iso (StrictMaps action.input (completion Branch face selected selects model start noLast finite).algebra evaluated)
    (chart.AttachmentCubes action evaluated) :=
  mappingIso Branch face selected selects model noLast least finite evaluated

end
end NatCubical.Glue.Sections.SignatureNativeVaryingFiniteTableExample
