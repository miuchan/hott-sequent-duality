import SyntacticCwFHammockCompressionPolygonBinaryLeft
import SyntacticCwFHammockCompressionPolygonBinaryRight

namespace SyntacticCwF.Hammock.CompressionCriticalPair

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (compose)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialHorn (omitVertex)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)
open MovingSixColumns (marks node Position)
open TripleCompressionPolygon (stages)
open CompressionPolygonSideReads (data leftSide rightSide keepsPhase)
open CompressionPolygonFaces (render faceInput leftTriangle centralTriangle rightTriangle)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V M : Marking C) (K : Marking J)
  (covers : HypercoverSystem (D := C) V.weak) {A B D E : Functor J C}
private abbrev Selected := @(marks (J := J) V).weak
variable (a : Cocycle (Selected V) A B) (b : Cocycle (Selected V) B D) (c : Cocycle (Selected V) D E)
  (keep : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  (keepsRow : ∀ (i : stages.{u}.Obj) (s : Position) {X Y}, (f : J.Hom X Y) → K.weak f →
    M.weak ((node V s ((data V covers a b c).obj i)).map f))
  (beforeMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (A.map f))
  (afterMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (E.map f))
  (X Y : C.Obj)

abbrev frames := MovingRoofComparisons.contexts V A E K M beforeMarked afterMarked X Y
abbrev into := (HorizontalReplacement.horizontalSubcomplex M V X Y).domain

abbrev polygon := MovingSixColumns.framed V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow
  beforeMarked afterMarked X Y

abbrev leftSweep : Simplicial.Map
    (simplicialProduct (frames V M K beforeMarked afterMarked X Y) (representable 1)) (into V M X Y) :=
  MovingBinaryCompression.framed V M K covers (compose (DiagramHypercovers.system V.weak covers) a b) c keep
    (CompressionPolygonBinaryLeft.chosenMarks V M K covers a b c keepsRow beforeMarked afterMarked) X Y

abbrev rightSweep : Simplicial.Map
    (simplicialProduct (frames V M K beforeMarked afterMarked X Y) (representable 1)) (into V M X Y) :=
  MovingBinaryCompression.framed V M K covers a (compose (DiagramHypercovers.system V.weak covers) b c) keep
    (CompressionPolygonBinaryRight.chosenMarks V M K covers a b c keepsRow beforeMarked afterMarked) X Y

theorem frame_congr {n : Nat}
    (frame : MovingRoofComparisons.Context V A E K M beforeMarked afterMarked X Y n)
    {old next : Word (Column.marking M n) (Column.mapColumn M A beforeMarked frame.core) (Column.mapColumn M E afterMarked frame.core)}
    (same : Word.reduce old = Word.reduce next) :
    Word.reduce (MovingRoofComparisons.framedWord V A E K M beforeMarked afterMarked X Y frame old) =
    Word.reduce (MovingRoofComparisons.framedWord V A E K M beforeMarked afterMarked X Y frame next) := by
  let tail : Word (Column.marking M n) (Column.mapColumn M E afterMarked frame.core) (Column.constant M n Y) := frame.following
  have inside := (Word.reduce_append_left old tail).symm.trans
    ((congrArg (fun w => Word.reduce (w.val.append tail)) same).trans (Word.reduce_append_left next tail))
  exact (Word.reduce_append_right frame.preceding (old.append tail)).symm.trans
    ((congrArg (fun w => Word.reduce (frame.preceding.append w.val)) inside).trans
      (Word.reduce_append_right frame.preceding (next.append tail)))

/-- The genuine left polygon side is the independent binary
    compression as a simplicial map of all moving exterior frames. -/
theorem left_side : render (polygon V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) leftSide =
    leftSweep V M K covers a b c keep keepsRow beforeMarked afterMarked X Y := by
  apply Simplicial.Map.ext
  intro n x
  exact Subtype.ext (frame_congr V M K beforeMarked afterMarked X Y x.1
    (CompressionPolygonBinaryLeft.reduced_word V M K covers a b c keep keepsRow beforeMarked afterMarked x.1.core x.2.down))

/-- The genuine right polygon side is the other independent binary
    compression, in the same simplicial framed mapping space. -/
theorem right_side : render (polygon V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) rightSide =
    rightSweep V M K covers a b c keep keepsRow beforeMarked afterMarked X Y := by
  apply Simplicial.Map.ext
  intro n x
  exact Subtype.ext (frame_congr V M K beforeMarked afterMarked X Y x.1
    (CompressionPolygonBinaryRight.reduced_word V M K covers a b c keep keepsRow beforeMarked afterMarked x.1.core x.2.down))

/-- The three actual overlap triangles, before choosing any further
    homotopies in the target mapping space. -/
abbrev fillLeft := render (polygon V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) leftTriangle
abbrev fillCenter := render (polygon V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) centralTriangle
abbrev fillRight := render (polygon V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) rightTriangle

theorem left_boundary : (faceInput (X := frames V M K beforeMarked afterMarked X Y) (omitVertex (2 : Fin 3))).thenMap
    (fillLeft V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) =
      leftSweep V M K covers a b c keep keepsRow beforeMarked afterMarked X Y :=
  (congrArg (render (polygon V M K covers a b c keep keepsRow beforeMarked afterMarked X Y))
    (CompressionPolygonFaces.triangle_face01 rfl rfl)).trans
    (left_side V M K covers a b c keep keepsRow beforeMarked afterMarked X Y)

theorem right_boundary : (faceInput (X := frames V M K beforeMarked afterMarked X Y) (omitVertex (0 : Fin 3))).thenMap
    (fillCenter V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) =
      rightSweep V M K covers a b c keep keepsRow beforeMarked afterMarked X Y :=
  (congrArg (render (polygon V M K covers a b c keep keepsRow beforeMarked afterMarked X Y))
    (CompressionPolygonFaces.triangle_face12 rfl rfl)).trans
    (right_side V M K covers a b c keep keepsRow beforeMarked afterMarked X Y)

theorem inner_face : (faceInput (X := frames V M K beforeMarked afterMarked X Y) (omitVertex (1 : Fin 3))).thenMap
    (fillCenter V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) =
    (faceInput (X := frames V M K beforeMarked afterMarked X Y) (omitVertex (2 : Fin 3))).thenMap
      (fillRight V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) :=
  CompressionPolygonFaces.rendered_inner (polygon V M K covers a b c keep keepsRow beforeMarked afterMarked X Y)

theorem outer_face : (faceInput (X := frames V M K beforeMarked afterMarked X Y) (omitVertex (1 : Fin 3))).thenMap
    (fillLeft V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) =
    (faceInput (X := frames V M K beforeMarked afterMarked X Y) (omitVertex (1 : Fin 3))).thenMap
      (fillRight V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) :=
  CompressionPolygonFaces.rendered_outer (polygon V M K covers a b c keep keepsRow beforeMarked afterMarked X Y)

end
end SyntacticCwF.Hammock.CompressionCriticalPair
