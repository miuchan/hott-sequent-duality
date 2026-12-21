import CubicalGlueFibreExtension

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

namespace Data

variable {context : Presheaf.{u}} {face : Face context} {data : Data.{u,v} context face}
variable {new : Presheaf.{w}} (change : Map new context)

namespace FibreBoundary

theorem pieceAt {base : data.Base.At d} {extent : Extent d}
    (boundary : FibreBoundary (data := data) base extent)
    (sub : CubeSub d e) (active : extent.holds sub) :
    data.partOver.apply (boundary.piece.value sub active) =
      context.restrict (data.baseOver.apply base) sub := by
  calc
    _ = data.baseOver.apply ((boundary.path.endpoint true).value sub active) :=
      (data.over _).symm.trans (congrArg data.baseOver.apply (boundary.upper sub active).symm)
    _ = context.restrict (data.baseOver.apply (boundary.path.value sub active)) (CubeSub.close true) :=
      (data.baseOver.natural _ _).symm
    _ = _ := by
      rw [boundary.pathAt, context.compose, cube_compose, weaken_close, cube_right_identity]

/-- Project an actual partial fibre section to the original data. The
    extent has not changed, and both fields simply forget the new name. -/
def forgetChange {base : (data.pull change).Base.At d} {extent : Extent d}
    (boundary : FibreBoundary (data := data.pull change) base extent) :
    FibreBoundary (data := data) base.val.2 extent where
  piece :=
    { value := fun sub active => (boundary.piece.value sub active).val.2
      natural := fun sub next active after =>
        congrArg (fun value => value.val.2) (boundary.piece.natural sub next active after)
      congruent := fun same active after =>
        congrArg (fun value => value.val.2) (boundary.piece.congruent same active after) }
  path :=
    { value := fun sub active => (boundary.path.value sub active).val.2
      natural := fun sub next active after =>
        congrArg (fun value => value.val.2) (boundary.path.natural sub next active after)
      congruent := fun same active after =>
        congrArg (fun value => value.val.2) (boundary.path.congruent same active after) }
  pathAt sub active := by
    have named : (boundary.path.value sub active).val.1 =
        new.restrict base.val.1 (sub.thenDo CubeSub.weaken) := boundary.pathAt sub active
    exact (boundary.path.value sub active).property.trans
      ((congrArg change.apply named).trans
        ((change.natural base.val.1 (sub.thenDo CubeSub.weaken)).symm.trans
          (congrArg (fun parameter => context.restrict parameter (sub.thenDo CubeSub.weaken))
            base.property.symm)))
  lower sub active := congrArg (fun value => value.val.2) (boundary.lower sub active)
  upper sub active := congrArg (fun value => value.val.2) (boundary.upper sub active)

theorem forgetChange_pull {base : (data.pull change).Base.At d} {extent : Extent d}
    (boundary : FibreBoundary (data := data.pull change) base extent) (sub : CubeSub d e) :
    (boundary.pull sub).forgetChange change = (boundary.forgetChange change).pull sub := by
  exact eq_of_heq (FibreBoundary.heq_fields rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl))

end FibreBoundary

namespace FibrePoint

theorem pieceAt {base : data.Base.At d} (point : FibrePoint (data := data) base) :
    data.partOver.apply point.piece = data.baseOver.apply base := by
  calc
    _ = data.baseOver.apply (data.Base.restrict point.path (CubeSub.close true)) :=
      (data.over _).symm.trans (congrArg data.baseOver.apply point.upper.symm)
    _ = context.restrict (data.baseOver.apply point.path) (CubeSub.close true) :=
      (data.baseOver.natural _ _).symm
    _ = _ := by rw [point.pathAt, restrict_weaken_close]

/-- Reattach the fixed new parameter to the partial term and its path. -/
def liftChange {base : (data.pull change).Base.At d}
    (point : FibrePoint (data := data) base.val.2) :
    FibrePoint (data := data.pull change) base where
  piece := ⟨(base.val.1, point.piece), point.pieceAt.trans base.property⟩
  path := ⟨(new.restrict base.val.1 CubeSub.weaken, point.path), by
    exact point.pathAt.trans
      ((congrArg (fun parameter => context.restrict parameter CubeSub.weaken) base.property).trans
        (change.natural base.val.1 CubeSub.weaken))⟩
  pathAt := rfl
  lower := Subtype.ext (Prod.ext (restrict_weaken_close new base.val.1 false) point.lower)
  upper := Subtype.ext (Prod.ext (restrict_weaken_close new base.val.1 true) point.upper)

end FibrePoint

namespace FibreExtension

variable {cof : Cofibrations}

private theorem forgetActive {base : (data.pull change).Base.At d}
    (active : (face.pull change).holds ((data.pull change).baseOver.apply base)) :
    face.holds (data.baseOver.apply base.val.2) :=
  base.property.symm ▸ active

/-- Pull back the chosen fibre extension, retaining the same extents and
    the same projected choices at the old parameter. -/
def pullChange (extension : FibreExtension (data := data) (cof := cof)) :
    FibreExtension (data := data.pull change) (cof := cof) where
  extend base extent active allowed boundary :=
    (extension.extend base.val.2 extent (forgetActive change active) allowed
      (boundary.forgetChange change)).liftChange change
  pieceBoundary base extent active allowed boundary sub visible := by
    apply Subtype.ext
    apply Prod.ext
    · exact (boundary.pieceAt sub visible).symm
    · exact extension.pieceBoundary base.val.2 extent (forgetActive change active) allowed
        (boundary.forgetChange change) sub visible
  pathBoundary base extent active allowed boundary sub visible := by
    apply Subtype.ext
    apply Prod.ext
    · change new.restrict (new.restrict base.val.1 CubeSub.weaken) sub.lift =
        (boundary.path.value sub visible).val.1
      rw [restrict_weaken_lift, new.compose]
      exact (boundary.pathAt sub visible).symm
    · exact extension.pathBoundary base.val.2 extent (forgetActive change active) allowed
        (boundary.forgetChange change) sub visible
  pieceNatural base extent active allowed boundary sub after := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have natural := extension.pieceNatural base.val.2 extent (forgetActive change active) allowed
        (boundary.forgetChange change) sub (forgetActive change after)
      exact natural.trans (congrArg
        (fun sectionData => (extension.extend (data.Base.restrict base.val.2 sub) (extent.pull sub)
          (forgetActive change after) (cof.pull allowed sub) sectionData).piece)
        (FibreBoundary.forgetChange_pull change boundary sub).symm)
  pathNatural base extent active allowed boundary sub after := by
    apply Subtype.ext
    apply Prod.ext
    · exact restrict_weaken_lift new base.val.1 sub
    · have natural := extension.pathNatural base.val.2 extent (forgetActive change active) allowed
        (boundary.forgetChange change) sub (forgetActive change after)
      exact natural.trans (congrArg
        (fun sectionData => (extension.extend (data.Base.restrict base.val.2 sub) (extent.pull sub)
          (forgetActive change after) (cof.pull allowed sub) sectionData).path)
        (FibreBoundary.forgetChange_pull change boundary sub).symm)

theorem pullChange_piece (extension : FibreExtension (data := data) (cof := cof))
    (base : (data.pull change).Base.At d) (extent : Extent d)
    (active : (face.pull change).holds ((data.pull change).baseOver.apply base))
    (oldActive : face.holds (data.baseOver.apply base.val.2)) (allowed : cof.allows extent)
    (boundary : FibreBoundary (data := data.pull change) base extent) :
    ((extension.pullChange change).extend base extent active allowed boundary).piece.val.2 =
      (extension.extend base.val.2 extent oldActive allowed (boundary.forgetChange change)).piece := rfl

theorem pullChange_path (extension : FibreExtension (data := data) (cof := cof))
    (base : (data.pull change).Base.At d) (extent : Extent d)
    (active : (face.pull change).holds ((data.pull change).baseOver.apply base))
    (oldActive : face.holds (data.baseOver.apply base.val.2)) (allowed : cof.allows extent)
    (boundary : FibreBoundary (data := data.pull change) base extent) :
    ((extension.pullChange change).extend base extent active allowed boundary).path.val.2 =
      (extension.extend base.val.2 extent oldActive allowed (boundary.forgetChange change)).path := rfl

end FibreExtension
end Data
end NatCubical.Glue.Sections
