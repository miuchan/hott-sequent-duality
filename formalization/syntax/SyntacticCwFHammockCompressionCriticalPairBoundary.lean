import SyntacticCwFHammockCompressionPolygonRotation

namespace SyntacticCwF.Hammock.CompressionCriticalPairBoundary

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialHorn (omitVertex)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)
open MovingSixColumns (marks node Position)
open TripleCompressionPolygon (stages)
open CompressionPolygonSideReads (data rotateSide keepsPhase)
open CompressionPolygonFaces (render faceInput)
open CompressionCriticalPair (frames into polygon fillLeft fillCenter fillRight)
open CompressionPolygonOuterEdges (unstitchFirst unstitchSecond firstThenLast firstThenSecond)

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

private abbrev source := simplicialProduct (frames V M K beforeMarked afterMarked X Y) (representable 1)
private abbrev target := into V M X Y
private abbrev usual := polygon V M K covers a b c keep keepsRow beforeMarked afterMarked X Y

private abbrev wordFrame := @MovingRoofComparisons.framedWord J C V A E K M beforeMarked afterMarked X Y

private def fromWord (phase : Nerve.Simplex stages.{u} 1)
    (draw : ∀ {n}, (input : Column K n) → Nerve.OrdinalMap n 1 →
      Word (Column.marking M n) (Column.mapColumn M A beforeMarked input) (Column.mapColumn M E afterMarked input))
    (same : ∀ {n} (input : Column K n) (time : Nerve.OrdinalMap n 1),
      MovingSixColumns.word V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow beforeMarked afterMarked
        input (Nerve.restrict phase time) = draw input time) :
    Simplicial.Map (source V M K beforeMarked afterMarked X Y) (target V M X Y) where
  apply x := ⟨Word.reduce (wordFrame V M K beforeMarked afterMarked X Y x.1 (draw x.1.core x.2.down)),
    (congrArg (fun word => Word.reduce (wordFrame V M K beforeMarked afterMarked X Y x.1 word)) (same x.1.core x.2.down)) ▸
      ((render (usual V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) phase).apply x).property⟩
  natural shape x := by
    let r := render (usual V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) phase
    have agree {n} (x : (source V M K beforeMarked afterMarked X Y).grade n) : r.apply x =
        (⟨Word.reduce (wordFrame V M K beforeMarked afterMarked X Y x.1 (draw x.1.core x.2.down)),
          (congrArg (fun word => Word.reduce (wordFrame V M K beforeMarked afterMarked X Y x.1 word)) (same x.1.core x.2.down)) ▸
            (r.apply x).property⟩ : (target V M X Y).grade n) :=
      Subtype.ext (congrArg (fun word => Word.reduce (wordFrame V M K beforeMarked afterMarked X Y x.1 word)) (same x.1.core x.2.down))
    exact (agree _).symm.trans ((r.natural shape x).trans (congrArg ((target V M X Y).restrict shape) (agree x)))

/-- Apply the independent first binary compression and keep the
    third roof, over every original moving exterior frame. -/
def finishFirst : Simplicial.Map (source V M K beforeMarked afterMarked X Y) (target V M X Y) :=
  fromWord V M K covers a b c keep keepsRow beforeMarked afterMarked X Y unstitchFirst
    (firstThenLast V M K covers a b c keep keepsRow beforeMarked afterMarked)
    (CompressionPolygonOuterEdges.first_word V M K covers a b c keep keepsRow beforeMarked afterMarked)

/-- Keep the first whole roof and apply the other independent
    binary compression. -/
def finishSecond : Simplicial.Map (source V M K beforeMarked afterMarked X Y) (target V M X Y) :=
  fromWord V M K covers a b c keep keepsRow beforeMarked afterMarked X Y unstitchSecond
    (firstThenSecond V M K covers a b c keep keepsRow beforeMarked afterMarked)
    (CompressionPolygonOuterEdges.second_word V M K covers a b c keep keepsRow beforeMarked afterMarked)

private theorem first_finish_side : render (usual V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) unstitchFirst =
    finishFirst V M K covers a b c keep keepsRow beforeMarked afterMarked X Y :=
  Simplicial.Map.ext fun x => Subtype.ext (congrArg
    (fun w => Word.reduce (wordFrame V M K beforeMarked afterMarked X Y x.1 w))
    (CompressionPolygonOuterEdges.first_word V M K covers a b c keep keepsRow beforeMarked afterMarked x.1.core x.2.down))

private theorem second_finish_side : render (usual V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) unstitchSecond =
    finishSecond V M K covers a b c keep keepsRow beforeMarked afterMarked X Y :=
  Simplicial.Map.ext fun x => Subtype.ext (congrArg
    (fun w => Word.reduce (wordFrame V M K beforeMarked afterMarked X Y x.1 w))
    (CompressionPolygonOuterEdges.second_word V M K covers a b c keep keepsRow beforeMarked afterMarked x.1.core x.2.down))

/-- The remaining left edge of the filled polygon is the independent
    first-pair compression with the third roof fixed. -/
theorem finishFirst_boundary : (faceInput (X := frames V M K beforeMarked afterMarked X Y) (omitVertex (0 : Fin 3))).thenMap
    (fillLeft V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) =
      finishFirst V M K covers a b c keep keepsRow beforeMarked afterMarked X Y :=
  (congrArg (render (usual V M K covers a b c keep keepsRow beforeMarked afterMarked X Y))
    (CompressionPolygonFaces.triangle_face12 rfl rfl)).trans
    (first_finish_side V M K covers a b c keep keepsRow beforeMarked afterMarked X Y)

/-- The remaining right edge is the independent second-pair
    compression with the first roof fixed. -/
theorem finishSecond_boundary : (faceInput (X := frames V M K beforeMarked afterMarked X Y) (omitVertex (0 : Fin 3))).thenMap
    (fillRight V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) =
      finishSecond V M K covers a b c keep keepsRow beforeMarked afterMarked X Y :=
  (congrArg (render (usual V M K covers a b c keep keepsRow beforeMarked afterMarked X Y))
    (CompressionPolygonFaces.triangle_face12 rfl rfl)).trans
    (second_finish_side V M K covers a b c keep keepsRow beforeMarked afterMarked X Y)

variable (cancel : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), M.weak g → M.weak (C.thenDo f g) → M.weak f)

/-- Use the existing independently rendered moving roof associator
    on the original product of frames with the simplicial interval. -/
def rotation : Simplicial.Map (source V M K beforeMarked afterMarked X Y) (target V M X Y) where
  apply x := (MovingRoofTripod.framedAssociator V covers a b c K M keep cancel beforeMarked afterMarked X Y).value x.1 x.2.down
  natural shape x := (MovingRoofTripod.framedAssociator V covers a b c K M keep cancel beforeMarked afterMarked X Y).natural shape x.1 x.2.down

private theorem rotate_side : render (usual V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) rotateSide =
    rotation V M K covers a b c keep beforeMarked afterMarked X Y cancel := by
  apply Simplicial.Map.ext
  intro n x
  exact Subtype.ext (CompressionCriticalPair.frame_congr V M K beforeMarked afterMarked X Y x.1
    (CompressionPolygonRotation.reduced_agrees V M K covers a b c keep keepsRow beforeMarked afterMarked x.1.core x.2.down cancel))

/-- The associativity edge reads the original moving roof associator
    exactly. With the two central and two terminal binary sides, all
    five outer edges of the overlap filler now have independent reads. -/
theorem rotate_boundary : (faceInput (X := frames V M K beforeMarked afterMarked X Y) (omitVertex (2 : Fin 3))).thenMap
    (fillCenter V M K covers a b c keep keepsRow beforeMarked afterMarked X Y) =
      rotation V M K covers a b c keep beforeMarked afterMarked X Y cancel :=
  (congrArg (render (usual V M K covers a b c keep keepsRow beforeMarked afterMarked X Y))
    (CompressionPolygonFaces.triangle_face01 rfl rfl)).trans
    (rotate_side V M K covers a b c keep keepsRow beforeMarked afterMarked X Y cancel)

end
end SyntacticCwF.Hammock.CompressionCriticalPairBoundary
