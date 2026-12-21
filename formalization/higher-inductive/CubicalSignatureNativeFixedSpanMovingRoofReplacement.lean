import CubicalSignatureNativeFixedSpanHammockEntrance
import CubicalSignatureNativeMappingPathMarkAction
import SyntacticCwFHammockMovingRoofs
import SyntacticCwFHammockHorizontalReplacement

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanMovingRoofReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeFixedSpanRelativeEquivalence (family read read_id read_comp readUniform relativeLastUniform)
open SignatureNativeFixedSpanProfileChart (install installedCover installedCover_marked installedCover_reads
  readInstalled nameInstalled read_name_installed name_read_installed write read_write read_injective write_marked)
open SignatureNativeFixedSpanMappingPaths (allWeak)
open SignatureNativeFixedSpanHammockEntrance (originalMarks)
open SignatureNativeUniverseMappingPaths (triples first last graph graph_first graph_last firstUniform)
open SignatureNativeMappingPathBaseChange (Square mapped mapped_identity mapped_trans first_reads last_reads graph_reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor Transformation)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {K : Context.{u}} {ends : Bool → Model K}

private abbrev spans := category ends
local infixr:70 " ≫ " => spans.thenDo

abbrev Arrows (ends : Bool → Model K) := UnrestrictedArrowSquares.category (allWeak ends)
private abbrev ArrowObj := (Arrows ends).Obj

variable (arrow : ArrowObj (ends := ends))

private abbrev path := triples (read arrow.value)
private abbrev back := first (read arrow.value)
private abbrev backUniform := firstUniform (read arrow.value)

/-- The selected native span retains the exact paired endpoint profile
    in the relative mapping path of the actual original arrow. -/
def selected : ReedySpan ends := install (path arrow) (back arrow) (backUniform arrow)

private abbrev openPath := readInstalled (path arrow) (back arrow) (backUniform arrow)
private abbrev closePath := nameInstalled (path arrow) (back arrow) (backUniform arrow)

private theorem close_open :
    (closePath arrow).thenFamily (openPath arrow) = FamilyMap.identityFamily (path arrow).family.projection :=
  read_name_installed _ _ _

private theorem open_close :
    (openPath arrow).thenFamily (closePath arrow) =
      FamilyMap.identityFamily (family (selected arrow)).family.projection :=
  name_read_installed _ _ _

private def openUniform : UniformFillers (over := (openPath arrow).value) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap (path arrow).family.total) {
    intoDomain := (openPath arrow).value
    backDomain := (closePath arrow).value
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := congrArg (fun map => map.value.apply point) (close_open arrow)
    domainCancel point := congrArg (fun map => map.value.apply point) (open_close arrow)
    baseCancel _ := rfl } (UniformFillers.identity _ _)

private def closeUniform : UniformFillers (over := (closePath arrow).value) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap (family (selected arrow)).family.total) {
    intoDomain := (closePath arrow).value
    backDomain := (openPath arrow).value
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := congrArg (fun map => map.value.apply point) (open_close arrow)
    domainCancel point := congrArg (fun map => map.value.apply point) (close_open arrow)
    baseCancel _ := rfl } (UniformFillers.identity _ _)

def cover : spans.Hom (selected arrow) arrow.target :=
  write ((openPath arrow).thenFamily (last (read arrow.value)))

def exit : spans.Hom (selected arrow) arrow.source :=
  installedCover (path arrow) (back arrow) (backUniform arrow)

def insert : spans.Hom arrow.source (selected arrow) :=
  write ((graph (read arrow.value)).thenFamily (closePath arrow))

theorem cover_marked : (originalMarks ends).weak (cover arrow) :=
  write_marked _ ((openUniform arrow).compose (relativeLastUniform arrow.value))

theorem exit_marked : (originalMarks ends).weak (exit arrow) :=
  installedCover_marked _ _ _

private theorem cover_read : read (cover arrow) = (openPath arrow).thenFamily (last (read arrow.value)) :=
  read_write _

private theorem exit_read : read (exit arrow) = (openPath arrow).thenFamily (first (read arrow.value)) :=
  installedCover_reads _ _ _

private theorem insert_read : read (insert arrow) = (graph (read arrow.value)).thenFamily (closePath arrow) :=
  read_write _

theorem insert_cover : insert arrow ≫ cover arrow = arrow.value := by
  apply read_injective
  exact (read_comp _ _).trans
    ((congrArg (fun m => m.thenFamily (read (cover arrow))) (insert_read arrow)).trans
      ((congrArg ((graph (read arrow.value)).thenFamily (closePath arrow)).thenFamily (cover_read arrow)).trans
        ((congrArg (fun m => ((graph (read arrow.value)).thenFamily m).thenFamily (last (read arrow.value)))
          (close_open arrow)).trans (graph_last (read arrow.value)))))

theorem insert_exit : insert arrow ≫ exit arrow = spans.id arrow.source := by
  apply read_injective
  exact (read_comp _ _).trans
    ((congrArg (fun m => m.thenFamily (read (exit arrow))) (insert_read arrow)).trans
      ((congrArg ((graph (read arrow.value)).thenFamily (closePath arrow)).thenFamily (exit_read arrow)).trans
        ((congrArg (fun m => ((graph (read arrow.value)).thenFamily m).thenFamily (first (read arrow.value)))
          (close_open arrow)).trans ((graph_first (read arrow.value)).trans (read_id arrow.source).symm))))

section Moving

variable {a b c : ArrowObj (ends := ends)} (move : (Arrows ends).Hom a b)

private def square : Square (read a.value) (read b.value) (Map.identityMap (SignatureNativeFixedSpanRelativeEquivalence.profile ends)) where
  source := read move.source
  target := read move.target
  commutes := congrArg FamilyMap.value ((read_comp move.source b.value).symm.trans
    ((congrArg read move.commutes.symm).trans (read_comp a.value move.target)))

/-- Exact functorial moving action with unrestricted strict side maps. -/
def action : spans.Hom (selected a) (selected b) :=
  write (((openPath a).thenFamily (mapped (square move))).thenFamily (closePath b))

private theorem action_read :
    read (action move) = ((openPath a).thenFamily (mapped (square move))).thenFamily (closePath b) :=
  read_write _

/-- In addition to unrestricted functoriality, the selected moving
    apex retains original marks whenever both side maps are marked. -/
theorem action_marked (left : (originalMarks ends).weak move.source)
    (right : (originalMarks ends).weak move.target) : (originalMarks ends).weak (action move) :=
  write_marked _ (((openUniform a).compose
    (SignatureNativeMappingPathMarkAction.uniform (square move)
      (readUniform move.source (Classical.choice left)) (readUniform move.target (Classical.choice right)).kan)).compose
    (closeUniform b))

private theorem action_cover_family :
    (mapped (square move)).thenFamily (last (read b.value)) =
      (last (read a.value)).thenFamily (read move.target) :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun m => m.apply point) (last_reads (square move))

private theorem action_exit_family :
    (mapped (square move)).thenFamily (first (read b.value)) =
      (first (read a.value)).thenFamily (read move.source) :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun m => m.apply point) (first_reads (square move))

private theorem action_insert_family :
    (graph (read a.value)).thenFamily (mapped (square move)) =
      (read move.source).thenFamily (graph (read b.value)) :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun m => m.apply point) (graph_reads (square move))

theorem action_cover : action move ≫ cover b = cover a ≫ move.target := by
  apply read_injective
  exact (read_comp (action move) (cover b)).trans
    ((congrArg (fun m => m.thenFamily (read (cover b))) (action_read move)).trans
      ((congrArg (fun m => (((openPath a).thenFamily (mapped (square move))).thenFamily (closePath b)).thenFamily m)
        (cover_read b)).trans
        ((congrArg (fun m => (((openPath a).thenFamily (mapped (square move))).thenFamily m).thenFamily (last (read b.value)))
          (close_open b)).trans
          ((congrArg (openPath a).thenFamily (action_cover_family move)).trans
            ((congrArg (fun m => m.thenFamily (read move.target)) (cover_read a).symm).trans (read_comp _ _).symm)))))

theorem action_exit : action move ≫ exit b = exit a ≫ move.source := by
  apply read_injective
  exact (read_comp (action move) (exit b)).trans
    ((congrArg (fun m => m.thenFamily (read (exit b))) (action_read move)).trans
      ((congrArg (fun m => (((openPath a).thenFamily (mapped (square move))).thenFamily (closePath b)).thenFamily m)
        (exit_read b)).trans
        ((congrArg (fun m => (((openPath a).thenFamily (mapped (square move))).thenFamily m).thenFamily (first (read b.value)))
          (close_open b)).trans
          ((congrArg (openPath a).thenFamily (action_exit_family move)).trans
            ((congrArg (fun m => m.thenFamily (read move.source)) (exit_read a).symm).trans (read_comp _ _).symm)))))

theorem action_insert : insert a ≫ action move = move.source ≫ insert b := by
  apply read_injective
  exact (read_comp (insert a) (action move)).trans
    ((congrArg (read (insert a)).thenFamily (action_read move)).trans
      ((congrArg (fun m => m.thenFamily (((openPath a).thenFamily (mapped (square move))).thenFamily (closePath b)))
        (insert_read a)).trans
        ((congrArg (fun m => (((graph (read a.value)).thenFamily m).thenFamily (mapped (square move))).thenFamily (closePath b))
          (close_open a)).trans
          ((congrArg (fun m => m.thenFamily (closePath b)) (action_insert_family move)).trans
            ((congrArg (read move.source).thenFamily (insert_read b).symm).trans (read_comp _ _).symm)))))

private theorem action_id_family (a : ArrowObj (ends := ends)) :
    mapped (square ((Arrows ends).id a)) = FamilyMap.identityFamily (path a).family.projection :=
  FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun m => m.apply point) (mapped_identity (square ((Arrows ends).id a))
      (congrArg FamilyMap.value (read_id a.source)) (congrArg FamilyMap.value (read_id a.target)))

private theorem action_comp_family (next : (Arrows ends).Hom b c) :
    mapped (square ((Arrows ends).thenDo move next)) = (mapped (square move)).thenFamily (mapped (square next)) :=
  FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun m => m.apply point) (mapped_trans (square move) (square next) (square ((Arrows ends).thenDo move next))
      (congrArg FamilyMap.value (read_comp move.source next.source)) (congrArg FamilyMap.value (read_comp move.target next.target)))

theorem action_id (a : ArrowObj (ends := ends)) : action ((Arrows ends).id a) = spans.id (selected a) := by
  apply read_injective
  exact (action_read ((Arrows ends).id a)).trans
    ((congrArg (fun m => ((openPath a).thenFamily m).thenFamily (closePath a)) (action_id_family a)).trans
      ((open_close a).trans (read_id (selected a)).symm))

theorem action_comp (next : (Arrows ends).Hom b c) :
    action ((Arrows ends).thenDo move next) = action move ≫ action next := by
  apply read_injective
  exact (action_read ((Arrows ends).thenDo move next)).trans
    ((congrArg (fun m => ((openPath a).thenFamily m).thenFamily (closePath c)) (action_comp_family move next)).trans
      ((congrArg (fun m => ((((openPath a).thenFamily (mapped (square move))).thenFamily m).thenFamily
        (mapped (square next))).thenFamily (closePath c)) (close_open b).symm).trans
        ((congrArg (fun m => m.thenFamily (((openPath b).thenFamily (mapped (square next))).thenFamily (closePath c)))
          (action_read move).symm).trans
          ((congrArg (read (action move)).thenFamily (action_read next).symm).trans (read_comp _ _).symm))))

end Moving

/-- A native fixed-span replacement in the unrestricted moving-roof
    grammar, with exact graph and original marked projections. -/
def replacement (ends : Bool → Model K) : MovingRoofs.Replacement (originalMarks ends) (allWeak ends) where
  selected := ⟨selected, action, action_id, action_comp⟩
  cover := ⟨cover, action_cover⟩
  exit := ⟨exit, action_exit⟩
  graph := ⟨insert, fun move => (action_insert move).symm⟩
  coverMarked := cover_marked
  exitMarked := exit_marked
  graph_cover := insert_cover
  graph_exit := insert_exit

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanMovingRoofReplacement
