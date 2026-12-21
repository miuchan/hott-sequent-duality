import CubicalRussellMovingExtension

namespace NatCubical.Glue.Sections.Russell.MovingUa

open BoundSides (CubeSub)

universe u

variable {d : Nat} (A B : RussellCode.{u} d)
variable (path : (pathOfCodes A B).Member (genericCube d))

theorem closedCode_endpoint (time side : Bool) :
    russellUniverse.restrict (closedCode A B path time) (CubeSub.close side) = if side then B else A := by
  cases time
  · exact (congrArg (fun code => russellUniverse.restrict code (CubeSub.close side)) (closedCode_zero A B path)).trans
      (codePath_end A B (uaPathOfEquivalence A B (leftMap A B path) (pathToEquivalence A B path).fibreExtension) side)
  · exact (congrArg (fun code => russellUniverse.restrict code (CubeSub.close side)) (closedCode_one A B path)).trans
      (StrictJoinSquare.directBottom_endpoint A B path side)

def closedPath (side : Bool) : CodeSquare.CodePath (A := A) (B := B) where
  value := closedCode A B path side
  atLine := rfl
  endpoint edge := (closedCode_endpoint A B path side edge).trans ((if edge then B else A).classify_generic).symm

theorem closedPath_zero :
    closedPath A B path false = uaPathOfEquivalence A B (leftMap A B path) (pathToEquivalence A B path).fibreExtension :=
  eq_of_heq (PathLine.Member.heq_value rfl (closedCode_zero A B path))

theorem closedPath_one :
    closedPath A B path true = StrictJoinSquare.directBottomPath A B path :=
  eq_of_heq (PathLine.Member.heq_value rfl (closedCode_one A B path))

variable (extension : Data.FibreExtension (data := (movingInput A B path).glueData) (cof := Cofibrations.original))

private theorem pathEnd_active (side : Bool) : (uaExtent d).holds (CubeSub.close side) := by
  cases side
  · exact Or.inl (Extent.newest_close_active d false)
  · exact Or.inr (Extent.newest_close_active d true)

def movingEndPath (time : Bool) : CodeSquare.CodePath (A := A) (B := B) where
  value := russellUniverse.restrict (movingCode A B path extension) (CubeSub.close time)
  atLine := rfl
  endpoint side := (movingCode_end_active A B path extension time (CubeSub.close side) (pathEnd_active side)).trans
    ((closedCode_endpoint A B path time side).trans ((if side then B else A).classify_generic).symm)

private def centreHomotopy :
    CodeSquare.Homotopy (movingEndPath A B path extension false) (movingEndPath A B path extension true) :=
  CodeSquare.asPath _ _ (movingCode A B path extension)
    (fun side => by cases side <;> rfl)
    (movingCode_i A B path extension)

/-- The required endpoint correction compares the two selected Kan
    presentations and is the canonical member identification on the
    prescribed exterior. -/
structure EndpointIso (side : Bool) where
  iso : FibrantIso (closedCode A B path side) (movingEndPath A B path extension side).value
  fixed : ∀ {e : Nat} (site : (representable (d+1)).At e), (uaExtent d).asFace.holds site →
    ∀ (before : (closedCode A B path side).family.fibre site)
      (after : (movingEndPath A B path extension side).value.family.fibre site),
    HEq before after → iso.forward.value.apply ⟨site, before⟩ = ⟨site, after⟩

def endpointCorrection (side : Bool) (comparison : EndpointIso A B path extension side) :
    CodeSquare.Homotopy (closedPath A B path side) (movingEndPath A B path extension side) := by
  apply CodeSquare.asPath _ _ (IsoPath.code comparison.iso)
  · intro endpoint
    cases endpoint
    · exact IsoPath.code_endpoint comparison.iso false
    · exact IsoPath.code_endpoint comparison.iso true
  · intro edge
    let cube : CubeSub (d+1) d := CubeSub.close edge
    have visible : (uaExtent d).holds cube := pathEnd_active edge
    have same := (movingCode_end_active A B path extension side cube visible).symm
    refine (IsoPath.code_relative comparison.iso cube same ?_).trans ?_
    · intro e site name equality before after members
      have named : (uaExtent d).asFace.holds ((cubeMap cube).apply name) := by
        induction name using Quot.ind with
        | mk sub => exact (uaExtent d).stable visible sub
      exact comparison.fixed site (equality ▸ named) before after members
    · exact congrArg (fun family : RussellCode.{u} d => family.reindex (uaExterior d))
        ((movingCode_end_active A B path extension side cube visible).trans (closedCode_endpoint A B path side edge))

noncomputable def closedHomotopy (start : EndpointIso A B path extension false) (finish : EndpointIso A B path extension true) :
    CodeSquare.Homotopy (closedPath A B path false) (closedPath A B path true) :=
  CodeSquare.concat (endpointCorrection A B path extension false start)
    (CodeSquare.concat (centreHomotopy A B path extension) (CodeSquare.reverse (endpointCorrection A B path extension true finish)))

/-- Once the endpoint choices have been prescribed and compared in their
    displayed presentations, the identity-right ua of path transport is
    connected to the original P with its literal endpoint codes fixed. -/
noncomputable def identityRightComparison (start : EndpointIso A B path extension false)
    (finish : EndpointIso A B path extension true) :
    CodeSquare.Homotopy (uaPathOfEquivalence A B (leftMap A B path) (pathToEquivalence A B path).fibreExtension) path := by
  have comparison : CodeSquare.Homotopy
      (uaPathOfEquivalence A B (leftMap A B path) (pathToEquivalence A B path).fibreExtension)
      (StrictJoinSquare.directBottomPath A B path) := by
    rw [← closedPath_zero A B path, ← closedPath_one A B path]
    exact closedHomotopy A B path extension start finish
  exact CodeSquare.concat comparison (StrictJoinSquare.directBottomComparison A B path)

end NatCubical.Glue.Sections.Russell.MovingUa
