import CubicalRussellConnectionPresentation

namespace NatCubical.Glue.Sections.Russell

open BoundSides (CubeSub)

universe u

namespace CodeSquare

variable {d : Nat} {A B : RussellCode.{u} d}

abbrev CodePath := (pathOfCodes A B).Member (genericCube d)

private def namedPath (endpoint : CodePath (A := A) (B := B)) :
    Map (representable d) (pathOfCodes A B).displayed.total :=
  nameMap (⟨genericCube d, endpoint⟩ : (pathOfCodes A B).displayed.total.At d)

private theorem namedPath_over (endpoint : CodePath (A := A) (B := B))
    {e : Nat} (parameter : (representable d).At e) :
    ((namedPath endpoint).apply parameter).1 = parameter := by
  let data := pathOfCodes A B
  let initial : data.displayed.total.At d := ⟨genericCube d, endpoint⟩
  have names : (namedPath endpoint).thenMap data.displayed.projection = Map.identityMap (representable d) :=
    (nameMap_natural data.displayed.projection initial).trans (cubeMap_identity d)
  exact congrArg (fun map => map.apply parameter) names

def between (lower upper : CodePath (A := A) (B := B)) :
    PathLine (representable d) (pathOfCodes A B).displayed.projection :=
  PathLine.homogeneous (fun side => namedPath (if side then upper else lower))
    (fun side parameter => namedPath_over (if side then upper else lower) parameter)

abbrev Homotopy (lower upper : CodePath (A := A) (B := B)) := (between lower upper).Member (genericCube d)

private def swappedPath (square : RussellCode.{u} ((d+1)+1))
    (vertical : ∀ side, russellUniverse.restrict square ((CubeSub.close side : CubeSub (d+1) d).lift) =
      (if side then B else A).reindex (uaExterior d)) :
    (pathOfCodes A B).Member ((representable d).restrict (genericCube d) CubeSub.weaken) where
  value := russellUniverse.restrict square (SquareAxes.swapFresh d)
  atLine := rfl
  endpoint side := by
    let family : RussellCode.{u} d := if side then B else A
    refine (russellUniverse.compose square (SquareAxes.swapFresh d) (CubeSub.close side)).trans ?_
    rw [SquareAxes.swap_close]
    exact (vertical side).trans
      ((congrArg (fun member => russellUniverse.restrict member CubeSub.weaken) family.classify_generic.symm).trans
        (family.classify.natural (genericCube d) CubeSub.weaken))

/-- A code square with constant vertical endpoints is an actual path in
    the existing path presheaf. -/
def asPath (lower upper : CodePath (A := A) (B := B)) (square : RussellCode.{u} ((d+1)+1))
    (horizontal : ∀ side, russellUniverse.restrict square (CubeSub.close side) = (if side then upper else lower).value)
    (vertical : ∀ side, russellUniverse.restrict square ((CubeSub.close side : CubeSub (d+1) d).lift) =
      (if side then B else A).reindex (uaExterior d)) :
    Homotopy lower upper where
  value := ⟨(representable d).restrict (genericCube d) CubeSub.weaken, swappedPath square vertical⟩
  atLine := rfl
  endpoint side := by
    let first := (representable d).restrict (genericCube d) CubeSub.weaken
    let finish := if side then upper else lower
    let value : (pathOfCodes A B).displayed.total.At (d+1) := ⟨first, swappedPath square vertical⟩
    change (pathOfCodes A B).displayed.total.restrict value (CubeSub.close side) =
      (namedPath finish).apply (genericCube d)
    have atGeneric : (namedPath finish).apply (genericCube d) =
        (⟨genericCube d, finish⟩ : (pathOfCodes A B).displayed.total.At d) :=
      nameMap_generic (context := (pathOfCodes A B).displayed.total) ⟨genericCube d, finish⟩
    refine Eq.trans ?_ atGeneric.symm
    have position := restrict_weaken_close (representable d) (genericCube d) side
    refine Sigma.ext position (PathLine.Member.heq_value position ?_)
    change russellUniverse.restrict (russellUniverse.restrict square (SquareAxes.swapFresh d))
      (CubeSub.close side).lift = finish.value
    refine (russellUniverse.compose square (SquareAxes.swapFresh d) (CubeSub.close side).lift).trans ?_
    rw [SquareAxes.swap_close_lift]
    exact horizontal side

def reverse {lower upper : CodePath (A := A) (B := B)} (comparison : Homotopy lower upper) :
    Homotopy upper lower where
  value := (pathOfCodes A B).displayed.total.restrict comparison.value (reverseLineSub d)
  atLine := by
    let family := (pathOfCodes A B).displayed
    refine (family.projection.natural comparison.value (reverseLineSub d)).symm.trans ?_
    refine (congrArg (fun site => (representable d).restrict site (reverseLineSub d)) comparison.atLine).trans ?_
    change (representable d).restrict ((representable d).restrict (genericCube d) CubeSub.weaken) (reverseLineSub d) = _
    rw [(representable d).compose, reverseLine_weaken]
    rfl
  endpoint side := by
    refine (restrict_reverseLine_close (pathOfCodes A B).displayed.total comparison.value side).trans ?_
    cases side
    · exact comparison.endpoint true
    · exact comparison.endpoint false

noncomputable def concat {first middle last : CodePath (A := A) (B := B)}
    (firstLeg : Homotopy first middle) (lastLeg : Homotopy middle last) :
    Homotopy first last := by
  let base := representable d
  let point := genericCube d
  let family := (pathOfCodes A B).displayed
  let contextLine := base.restrict point CubeSub.weaken
  let degenerate := family.total.restrict ((namedPath first).apply point) CubeSub.weaken
  let kan := (fibrantPathOfCodes A B).kan
  let box : TwoWallBox family.projection d := {
    line := contextLine
    cap := firstLeg.value
    capAt := firstLeg.atLine.trans
      (congrArg (fun name => base.restrict name CubeSub.weaken) (restrict_weaken_close base point false).symm)
    walls := fun side => if side then lastLeg.value else degenerate
    wallAt := by
      intro side
      cases side
      · exact (family.projection.natural ((namedPath first).apply point) CubeSub.weaken).symm.trans
          (congrArg (fun name => base.restrict name CubeSub.weaken) (namedPath_over first point))
      · exact lastLeg.atLine
    wallLower := by
      intro side
      cases side
      · exact (restrict_weaken_close family.total ((namedPath first).apply point) false).trans (firstLeg.endpoint false).symm
      · exact (lastLeg.endpoint false).trans (firstLeg.endpoint true).symm
  }
  let filled := box.fill kan
  refine ⟨family.total.restrict filled (CubeSub.close true), ?_, ?_⟩
  · refine (family.projection.natural filled (CubeSub.close true)).symm.trans ?_
    refine (congrArg (fun name => base.restrict name (CubeSub.close true)) (box.fill_at kan)).trans ?_
    refine (Box.end_restrict contextLine CubeSub.weaken true).symm.trans ?_
    exact congrArg (fun name => base.restrict name CubeSub.weaken) (restrict_weaken_close base point true)
  · intro side
    refine (Box.end_restrict filled (CubeSub.close side) true).trans ?_
    refine (congrArg (fun value => family.total.restrict value (CubeSub.close true)) (box.fill_wall kan side)).trans ?_
    cases side
    · exact restrict_weaken_close family.total ((namedPath first).apply point) true
    · exact lastLeg.endpoint true

end CodeSquare

namespace StrictJoinSquare

variable {d : Nat} (A B : RussellCode.{u} d)
variable (path : (pathOfCodes A B).Member (genericCube d))

private def bottomTest (sub : CubeSub (d+1) e) : Decidable ((uaExtent d).holds sub) :=
  @instDecidableOr _ _ (Extent.newestDecidable false sub) (Extent.newestDecidable true sub)

private theorem bottomAllowed : Cofibrations.original.allows (uaExtent d) :=
  Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true)

private theorem bottom_input_matches :
    bottomInput A B path =
      NaturalTypeLine.reversedComposition (JoinLine.naturalLine d) path.value (uaBase B)
        (JoinLine.targetType A B path) (uaExtent d) (bottomAllowed (d := d)) bottomTest := by
  apply CompositionInput.equal_components rfl rfl
  intros
  rfl

/-- The separately encoded two-face Glue with the connected line's
    equivalence and the pointwise displayed readback. -/
abbrev directBottomCode : RussellCode.{u} (d+1) :=
  NaturalTypeLine.directCode (JoinLine.naturalLine d) path.value (uaBase B)
    (JoinLine.targetType A B path) (uaExtent d) bottomAllowed bottomTest path.value (JoinLine.sourceType A B path)

theorem directBottom_endpoint (side : Bool) :
    russellUniverse.restrict (directBottomCode A B path) (CubeSub.close side) = if side then B else A := by
  have active : (uaExtent d).holds (CubeSub.close side) := by
    cases side
    · exact Or.inl (Extent.newest_close_active d false)
    · exact Or.inr (Extent.newest_close_active d true)
  exact (NaturalTypeLine.directCode_onSide (JoinLine.naturalLine d) path.value (uaBase B)
    (JoinLine.targetType A B path) (uaExtent d) bottomAllowed bottomTest path.value (JoinLine.sourceType A B path)
    (CubeSub.close side) active).trans (codePath_end A B path side)

def directBottomPath : (pathOfCodes A B).Member (genericCube d) where
  value := directBottomCode A B path
  atLine := rfl
  endpoint side := (directBottom_endpoint A B path side).trans ((if side then B else A).classify_generic).symm

def bottomPresentationHomotopy : CodeSquare.Homotopy (bottomPath A B path) (directBottomPath A B path) := by
  let comparison := NaturalTypeLine.strictToDirectPath (JoinLine.naturalLine d) path.value (uaBase B)
    (JoinLine.targetType A B path) (uaExtent d) bottomAllowed bottomTest path.value (JoinLine.sourceType A B path)
  apply CodeSquare.asPath _ _ comparison.value
  · intro side
    cases side
    · exact (codePath_end _ _ comparison false).trans
        (congrArg CompositionInput.strictComposeCode (bottom_input_matches A B path).symm)
    · exact codePath_end _ _ comparison true
  · intro side
    have active : (uaExtent d).holds (CubeSub.close side) := by
      cases side
      · exact Or.inl (Extent.newest_close_active d false)
      · exact Or.inr (Extent.newest_close_active d true)
    exact (NaturalTypeLine.strictToDirectPath_onSide (JoinLine.naturalLine d) path.value (uaBase B)
      (JoinLine.targetType A B path) (uaExtent d) bottomAllowed bottomTest path.value (JoinLine.sourceType A B path)
      (CubeSub.close side) active).trans
        (congrArg (fun family : RussellCode.{u} d => family.reindex (uaExterior d)) (codePath_end A B path side))

private def strictHomotopy : CodeSquare.Homotopy (bottomPath A B path) path :=
  CodeSquare.asPath _ _ (code A B path)
    (fun side => by cases side; exact code_bottom A B path; exact code_top A B path)
    (code_i A B path)

/-- Actual comparison from the direct, transport-normalized two-face
    Glue to the original code path, with both endpoint codes fixed. -/
noncomputable def directBottomComparison : CodeSquare.Homotopy (directBottomPath A B path) path :=
  CodeSquare.concat (CodeSquare.reverse (bottomPresentationHomotopy A B path)) (strictHomotopy A B path)

end StrictJoinSquare

end NatCubical.Glue.Sections.Russell
