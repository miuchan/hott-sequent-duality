import CubicalSignatureNativeCheckedTorusBoundaryFamilies
import CubicalSignatureNativeSquareMappingSpans
import CubicalSignatureNativeTorusSquareDecode

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMappingSpaces

open BoundSides (CubeSub)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive)
open SignatureNativeTorusActualMotive (CheckedComposition emitted_value)
open SignatureNativeTorusCheckedFillers (data loopsAt filler ambient)
open SignatureNativeTorusSquareDecode (readLoop)
open SignatureNativeTorusCells (Cell BasedSquare)
open SignatureNativeTorusCells.SquareMappingSpans (BoundaryFamily Motion)
open SignatureNativeTorusSquareCubeChart (read_restrict)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (prefixRead : PrefixRead host scope)

def original : BoundaryFamily (data prefixRead).over (Map.identityMap scope.total) :=
  ⟨SignatureNativeCheckedTorusBoundaryFamilies.original prefixRead, SignatureNativeCheckedTorusBoundaryFamilies.original_pull prefixRead⟩

def adjacent : BoundaryFamily (data prefixRead).over (Map.identityMap scope.total) :=
  ⟨SignatureNativeCheckedTorusBoundaryFamilies.adjacent prefixRead, SignatureNativeCheckedTorusBoundaryFamilies.adjacent_pull prefixRead⟩

def globular : BoundaryFamily (data prefixRead).over (Map.identityMap scope.total) :=
  ⟨SignatureNativeCheckedTorusBoundaryFamilies.globular prefixRead, SignatureNativeCheckedTorusBoundaryFamilies.globular_pull prefixRead⟩

def collapse : Motion (original prefixRead) (adjacent prefixRead) :=
  ⟨SignatureNativeCheckedTorusBoundaryFamilies.collapse prefixRead,
    SignatureNativeCheckedTorusBoundaryFamilies.collapse_atTime_pull prefixRead⟩

def rotate : Motion (adjacent prefixRead) (globular prefixRead) :=
  ⟨SignatureNativeCheckedTorusBoundaryFamilies.rotate prefixRead,
    SignatureNativeCheckedTorusBoundaryFamilies.rotate_atTime_pull prefixRead⟩

def readCell {d : Nat} (witness : (original prefixRead).Witnesses.At d) : Cell (loopsAt prefixRead false witness.val.1) :=
  let square := (original prefixRead).readSquare witness
  ⟨square.value, square.atBase, square.k, square.j⟩

def nameCell {d : Nat} {parameter : scope.total.At d} (cell : Cell (loopsAt prefixRead false parameter)) :
    (original prefixRead).Witnesses.At d :=
  (original prefixRead).nameSquare ⟨cell.value, cell.atBase, cell.horizontal, cell.vertical⟩

theorem read_nameCell {d : Nat} {parameter : scope.total.At d} (cell : Cell (loopsAt prefixRead false parameter)) :
    readCell prefixRead (nameCell prefixRead cell) = cell :=
  Cell.ext (SignatureNativeTorusSquareCubeChart.read_name _ cell.value)

theorem name_readCell {d : Nat} (witness : (original prefixRead).Witnesses.At d) :
    nameCell prefixRead (readCell prefixRead witness) = witness := (original prefixRead).name_readSquare witness

theorem readCell_natural {d e : Nat} (witness : (original prefixRead).Witnesses.At d) (sub : CubeSub d e) :
    (data prefixRead).total.restrict (readCell prefixRead witness).value sub.lift.lift =
      (readCell prefixRead ((original prefixRead).Witnesses.restrict witness sub)).value :=
  (read_restrict (data prefixRead).total witness.val.2 sub).symm

section Written

variable {converts : Reflexive host} (lower : CheckedComposition prefixRead converts false)
  (upper : CheckedComposition prefixRead converts true)

private theorem lower_is_emitted {d : Nat} (parameter : scope.total.At d) :
    ((globular prefixRead).chart parameter).k false = readLoop prefixRead lower.output parameter :=
  (emitted_value prefixRead false converts lower.call lower.output lower.returned parameter).symm

private theorem upper_is_emitted {d : Nat} (parameter : scope.total.At d) :
    ((globular prefixRead).chart parameter).k true = readLoop prefixRead upper.output parameter :=
  (emitted_value prefixRead true converts upper.call upper.output upper.returned parameter).symm

def readRelation {d : Nat} (witness : (globular prefixRead).Witnesses.At d) :
    BasedSquare (data prefixRead).over witness.val.1 ((data prefixRead).point.apply witness.val.1)
      (readLoop prefixRead lower.output witness.val.1) (readLoop prefixRead upper.output witness.val.1) :=
  let square := (globular prefixRead).readSquare witness
  ⟨square.value, square.atBase, (square.k false).trans (lower_is_emitted prefixRead lower witness.val.1),
    (square.k true).trans (upper_is_emitted prefixRead upper witness.val.1), square.j⟩

def nameRelation {d : Nat} {parameter : scope.total.At d}
    (relation : BasedSquare (data prefixRead).over parameter ((data prefixRead).point.apply parameter)
      (readLoop prefixRead lower.output parameter) (readLoop prefixRead upper.output parameter)) :
    (globular prefixRead).Witnesses.At d :=
  (globular prefixRead).nameSquare ⟨relation.value, relation.atBase, fun sign => by
    cases sign
    · exact relation.lower.trans (lower_is_emitted prefixRead lower parameter).symm
    · exact relation.upper.trans (upper_is_emitted prefixRead upper parameter).symm, relation.side⟩

theorem read_nameRelation {d : Nat} {parameter : scope.total.At d}
    (relation : BasedSquare (data prefixRead).over parameter ((data prefixRead).point.apply parameter)
      (readLoop prefixRead lower.output parameter) (readLoop prefixRead upper.output parameter)) :
    readRelation prefixRead lower upper (nameRelation prefixRead lower upper relation) = relation :=
  BasedSquare.ext (SignatureNativeTorusSquareCubeChart.read_name _ relation.value)

theorem name_readRelation {d : Nat} (witness : (globular prefixRead).Witnesses.At d) :
    nameRelation prefixRead lower upper (readRelation prefixRead lower upper witness) = witness :=
  (globular prefixRead).name_readSquare witness

theorem readRelation_natural {d e : Nat} (witness : (globular prefixRead).Witnesses.At d) (sub : CubeSub d e) :
    (data prefixRead).total.restrict (readRelation prefixRead lower upper witness).value sub.lift.lift =
      (readRelation prefixRead lower upper ((globular prefixRead).Witnesses.restrict witness sub)).value :=
  (read_restrict (data prefixRead).total witness.val.2 sub).symm

end Written

open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureIdentityCompiler (Context)
open SignatureNativePathLiftSpans (atEnd)
open SignatureNativeGuardedCellCorners (corner)
open SignatureNativeTorusCells.SquareBoundaryChart (face)

/-- The full presheaves of four-face fillers and of globular witnesses
    are connected by two actual lift spans. All four legs have natural
    vertical contractions and are test weak equivalences. -/
theorem full_comparison {test : Tests.{u}} (laws : Laws test) :
    (test.weak (collapse prefixRead).start ∧ test.weak (collapse prefixRead).finish) ∧
    (test.weak (rotate prefixRead).start ∧ test.weak (rotate prefixRead).finish) :=
  ⟨(collapse prefixRead).weak_legs laws (ambient prefixRead), (rotate prefixRead).weak_legs laws (ambient prefixRead)⟩

/-- The same comparison after any change of the exterior parameter,
    including evaluation at a fixed cube and all its substitutions. -/
theorem full_comparison_along {test : Tests.{u}} (laws : Laws test) {Q : Context.{u}} (change : Map Q scope.total) :
    let project := corner face (data prefixRead).over
    let first := (collapse prefixRead).along change
    let next := (rotate prefixRead).along change
    (test.weak (atEnd project first false) ∧ test.weak (atEnd project first true)) ∧
    (test.weak (atEnd project next false) ∧ test.weak (atEnd project next true)) :=
  ⟨(collapse prefixRead).weak_legs_along change laws (ambient prefixRead),
    (rotate prefixRead).weak_legs_along change laws (ambient prefixRead)⟩

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMappingSpaces
