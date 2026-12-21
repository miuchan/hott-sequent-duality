import CubicalSignatureNativeRaisedRecursiveKanRoofs
import CubicalSignatureNativeDisplayedTableSupport

namespace NatCubical.Glue.Sections.SignatureNativeUniversalTableRaisedExample

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureNativeDisplayedTableSupport (typeNames universalSlots table_not_supported)
open SignatureNativeRaisedTableSupport (WrittenTable)
open SignatureNativeRaisedRecursiveKanRoofs (selected selectedKan selectedOutgoing)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRawAritySmallSupport (Supported)

universe u

noncomputable section

private abbrev unitType : Type u := PUnit.{u+1}

private def writtenFace {d : Nat} (name : typeNames.{u}.At d) : Dimension d := by
  classical
  exact if name = unitType.{u} then .top else .bottom

/-- The written guard exposes the unit parameter. Every other type
remains an unrestricted external argument of the same table. -/
def face : CofibrantParameterFace Cofibrations.original typeNames.{u} where
  extent name := Extent.formula (writtenFace name)
  pull {d e} name sub := by
    classical
    change (Extent.formula (writtenFace (d := d) name)).pull sub = Extent.formula (writtenFace (d := e) name)
    rw [Extent.formula_pull]
    by_cases same : name = unitType.{u}
    · have left : writtenFace (d := d) name = .top := ite_eq_left same
      have right : writtenFace (d := e) name = .top := ite_eq_left same
      rw [left, right]
      rfl
    · have left : writtenFace (d := d) name = .bottom := ite_eq_right same
      have right : writtenFace (d := e) name = .bottom := ite_eq_right same
      rw [left, right]
      rfl
  allows name := ⟨writtenFace name, rfl⟩
  test _ _ := Classical.propDecidable _

theorem active_iff {d : Nat} (name : typeNames.{u}.At d) : face.Holds name ↔ name = unitType.{u} := by
  classical
  by_cases same : name = unitType.{u}
  · have active : face.Holds name := by
      change (Extent.formula (writtenFace name)).holds CubeSub.identity
      simp only [writtenFace, ite_eq_left same]
      rfl
    exact ⟨fun _ => same, fun _ => active⟩
  · have hidden : ¬ face.Holds name := by
      change ¬ (Extent.formula (writtenFace name)).holds CubeSub.identity
      simp only [writtenFace, ite_eq_right same]
      intro absurd
      cases absurd
    exact ⟨fun h => (hidden h).elim, fun h => (same h).elim⟩

/-- At the genuinely inhabited original guard the selected external
argument is the only inhabitant of that original unit fibre. -/
def selection : Map (faceContext face.{u}) universalSlots.{u}.total where
  apply point := ⟨point.val, cast ((active_iff point.val).mp point.property).symm PUnit.unit⟩
  natural _ _ := rfl

def written : WrittenTable.{u} where
  K := typeNames
  Q := universalSlots.total
  projection := universalSlots.projection
  face := face
  select := selection
  selects := rfl

theorem guard_inhabited : Nonempty ((faceContext face.{u}).At 0) :=
  ⟨⟨unitType, (active_iff unitType).mpr rfl⟩⟩

theorem guard_proper : ∃ parameter : typeNames.{u}.At 0, ¬ face.Holds parameter := by
  refine ⟨PEmpty.{u+1}, fun active => ?_⟩
  exact (cast ((active_iff PEmpty.{u+1}).mp active).symm PUnit.unit : PEmpty.{u+1}).elim

theorem no_original_support (A : Context.{u}) (S : Type u) : ¬ Supported S (written.originalGenerated A) :=
  table_not_supported A S

private abbrev label := PUnit.{u+2}
private abbrev rules : label.{u} → WrittenTable.{u} := fun _ => written

variable {A : Context.{u}} (seed : Object A)

/-- The very table whose same-universe support is impossible now has a
recursive Kan completion from the original seed after one promotion. -/
abbrev complete := selected rules seed

def kan := selectedKan rules seed

def markedRoofs := selectedOutgoing rules seed

abbrev originalAttachment := SignatureNativeRaisedRecursiveKanRoofs.originalAttachment rules seed PUnit.unit

abbrev compiledAttachment (model : SignatureNativeDependentSorts.Model SignatureNativeCompiledTableTower.Index.{u}) :=
  SignatureNativeRaisedRecursiveKanRoofs.compiledAttachment rules model PUnit.unit

end
end NatCubical.Glue.Sections.SignatureNativeUniversalTableRaisedExample
