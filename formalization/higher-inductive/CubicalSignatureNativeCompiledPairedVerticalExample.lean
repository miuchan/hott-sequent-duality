import CubicalSignatureNativeCompiledPairedVerticalMaps
import CubicalSignatureNativeCompiledVerticalExample

namespace NatCubical.Glue.Sections.SignatureNativeCompiledPairedVerticalExample

open BoundSides (CubeSub)
open SignatureNativeCompiledVerticalExample (base model host checkedLine moving different_faces)
open SignatureNativeCompiledVerticalTower (seedUnpack evaluated_unpack)
open SignatureNativeCompiledPairedVerticalTower (rule input cells clocks_read)
open SignatureNativeCompiledAttachmentTower (rawGuard)
open SignatureNativeCheckedPathInputRule (install install_chart operand decodedProof decodedProof_install)
open SignatureNativeDependentSortDisplays (unpack unpack_pack)
open SignatureNativePathInputRule (Clock clockGuard nameInput boundary_endpoint)
open SignatureNativeClockEndpoints (clockGuard_iff readSign readSign_end)
open RelativeMapHomotopy (endPosition)

noncomputable section

private abbrev source := install model checkedLine

private def chosen {d : Nat} (point : model.index.family.total.At d) :=
  operand model host rfl source (install_chart model checkedLine) point

/-- The compiled pullback receives the actual checked moving proof at
    two different clocks above the same result index. -/
def received {d : Nat} (point : model.index.family.total.At d) (side : Bool) : ((input base).space model).At d :=
  ⟨(nameInput (chosen point) (endPosition side), nameInput (chosen point) (endPosition (!side))), rfl⟩

def guarded {d : Nat} (point : model.index.family.total.At d) (side : Bool) : (rawGuard (rule base) model).total.At d :=
  ⟨received point side, by
    change clockGuard.{0}.Holds (⟨endPosition side⟩ : Clock.{0}.At d)
    exact (clockGuard_iff.{0} _).mpr ⟨side, rfl⟩⟩

theorem opposite_clocks {d : Nat} (point : model.index.family.total.At d) (side : Bool) :
    let raw := (cells model).forward.apply (received point side)
    raw.val.1.2 ≠ raw.val.2.2 := by
  dsimp only
  intro same
  obtain ⟨first, second⟩ := clocks_read model (received point side)
  have exactClocks : (⟨endPosition side⟩ : Clock.{0}.At d) = ⟨endPosition (!side)⟩ :=
    first.symm.trans (same.trans second)
  have signs := congrArg (fun clock : Clock.{0}.At d => readSign clock.down) exactClocks
  rw [readSign_end, readSign_end] at signs
  cases side <;> cases signs

private theorem chosen_line {d : Nat} (point : model.index.family.total.At d) :
    (chosen point).line = moving.line point := by
  change (unpack model).apply ((decodedProof model host rfl source (install_chart model checkedLine)).line point) =
    moving.line point
  exact (congrArg (fun path => (unpack model).apply (path.line point))
    (decodedProof_install model host rfl checkedLine)).trans (unpack_pack model (moving.line point))

/-- The signed boundary reads the original first endpoint even though
    the independent second clock is the opposite sign. -/
theorem reads_first {d : Nat} (point : model.index.family.total.At d) (side : Bool) :
    (seedUnpack model).val.apply ((rule base).boundary.map model |>.apply (guarded point side)) =
      model.total.family.total.restrict (moving.line point) (CubeSub.close side) := by
  let arity := nameInput (chosen point) (endPosition side)
  change (seedUnpack model).val.apply ((SignatureNativeCompiledVerticalTower.evaluated model).value.apply arity) = _
  exact (congrArg (fun map => map.apply arity) (evaluated_unpack model)).trans
    ((boundary_endpoint (chosen point) side).trans
      (((chosen point).endpoint side).symm.trans
        (congrArg (fun line => model.total.family.total.restrict line (CubeSub.close side)) (chosen_line point))))

theorem guarded_faces_differ (point : model.index.family.total.At 0) :
    ((rule base).boundary.map model).apply (guarded point false) ≠
      ((rule base).boundary.map model).apply (guarded point true) := by
  intro agrees
  exact different_faces point ((reads_first point false).symm.trans
    ((congrArg (seedUnpack model).val.apply agrees).trans (reads_first point true)))

end
end NatCubical.Glue.Sections.SignatureNativeCompiledPairedVerticalExample
