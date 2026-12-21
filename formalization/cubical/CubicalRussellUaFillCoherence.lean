import CubicalRussellUaComparisonCube
import CubicalTwoWallFillComparison

namespace NatCubical.Glue.Sections.Russell.UaReindex

open BoundSides (CubeSub Dimension)

universe u

variable {d e f : Nat} (first : CubeSub d e) (next : CubeSub e f)
variable (A B : RussellCode.{u} d) (equivalence : RelativeEquivalence A B)

abbrev finalA := onceA first next A
abbrev finalB := onceB first next B
private abbrev family := (pathOfCodes (finalA first next A) (finalB first next B)).displayed

private theorem stagedEnd (side : Bool) :
    (if side then twiceB first next B else twiceA first next A) =
      (if side then finalB first next B else finalA first next A) := by
  cases side
  · exact russellUniverse.compose A first next
  · exact russellUniverse.compose B first next

def initialPath : CodeSquare.CodePath (A := finalA first next A) (B := finalB first next B) where
  value := innerCode first next A B equivalence
  atLine := rfl
  endpoint side :=
    (codePath_end _ _ (path (twiceA first next A) (twiceB first next B)
      (twiceEquivalence first next A B equivalence)) side).trans
        ((stagedEnd first next A B side).trans ((if side then finalB first next B else finalA first next A).classify_generic).symm)

def middlePath : CodeSquare.CodePath (A := finalA first next A) (B := finalB first next B) where
  value := midCode first next A B equivalence
  atLine := rfl
  endpoint side :=
    (codePath_end _ _ (restrictCodePath (midA first A) (midB first B)
      (path (midA first A) (midB first B) (midEquivalence first A B equivalence)) next) side).trans
        ((stagedEnd first next A B side).trans ((if side then finalB first next B else finalA first next A).classify_generic).symm)

abbrev finalPath := restrictCodePath A B (path A B equivalence) (first.thenDo next)

private def isoHomotopy {a b : CodeSquare.CodePath (A := finalA first next A) (B := finalB first next B)}
    (iso : FibrantIso a.value b.value)
    (marks : ∀ side, IsoPath.FixedOn iso (CubeSub.close side : CubeSub (f+1) f)) :
    CodeSquare.Homotopy a b :=
  CodeSquare.asPath a b (IsoPath.code iso) (fun side => by cases side; exact IsoPath.code_endpoint iso false; exact IsoPath.code_endpoint iso true)
    (fun side =>
      let fixed := codePath_end _ _ b side
      (IsoPath.code_relative iso (CubeSub.close side) ((codePath_end _ _ a side).trans fixed.symm) (marks side)).trans
        (congrArg (fun (type : RussellCode.{u} f) => type.reindex (uaExterior f)) fixed))

def nearPath : CodeSquare.Homotopy (initialPath first next A B equivalence) (middlePath first next A B equivalence) :=
  isoHomotopy first next A B (near first next A B equivalence) (near_fixed first next A B equivalence)

def farPath : CodeSquare.Homotopy (middlePath first next A B equivalence) (finalPath first next A B equivalence) :=
  isoHomotopy first next A B (far first next A B equivalence) (far_fixed first next A B equivalence)

private theorem active_end {k : Nat} (side : Bool) (name : (representable f).At k) :
    (uaExtent f).asFace.holds ((cubeMap (CubeSub.close side)).apply name) := by
  induction name using Quot.ind with
  | mk sub =>
    have active := (Extent.newest f side).stable (Extent.newest_close_active f side) sub
    cases side
    · exact Or.inl active
    · exact Or.inr active

def directPath : CodeSquare.Homotopy (initialPath first next A B equivalence) (finalPath first next A B equivalence) := by
  let a := initialPath first next A B equivalence
  let b := finalPath first next A B equivalence
  let iso := uaReindexIso A B equivalence (first.thenDo next)
  let code := IsoPath.code iso
  refine CodeSquare.asPath a b code ?_ ?_
  · intro side
    cases side
    · exact (IsoPath.code_endpoint iso false).trans (ua_code_compose first next A B equivalence).symm
    · exact IsoPath.code_endpoint iso true
  · intro side
    let closer : CubeSub (f+1) f := CubeSub.close side
    have right := codePath_end _ _ b side
    have left := codePath_end _ _ (path (onceA first next A) (onceB first next B) (onceEquivalence first next A B equivalence)) side
    refine (IsoPath.code_relative iso closer (left.trans right.symm) ?_).trans ?_
    · intro k actual name equality before after same
      exact uaReindexIso_active A B equivalence (first.thenDo next) actual (equality ▸ active_end (f := f) side name) before after same
    · exact congrArg (fun (type : RussellCode.{u} f) => type.reindex (uaExterior f)) right

private def rotate (n : Nat) : CubeSub (((n+1)+1)+1) (((n+1)+1)+1) :=
  Fin.cases (.literal 1 true) (Fin.cases (.literal 2 true) (Fin.cases (.literal 0 true)
    (fun old => .literal old.succ.succ.succ true)))

private theorem rotate_path (side : Bool) :
    (rotate f).thenDo (CubeSub.close side) = (CubeSub.close side : CubeSub (f+1) f).lift.lift := by
  funext index
  refine Fin.cases rfl (fun other => ?_) index
  refine Fin.cases rfl (fun last => ?_) other
  exact Fin.cases (by cases side <;> rfl) (fun _ => rfl) last

private theorem rotate_time (side : Bool) :
    (rotate f).thenDo (CubeSub.close side : CubeSub ((f+1)+1) (f+1)).lift =
      (CubeSub.close side).thenDo (SquareAxes.swapFresh f) := by
  funext index
  refine Fin.cases ?_ (fun other => ?_) index
  · cases side <;> rfl
  · exact Fin.cases rfl (fun last => Fin.cases rfl (fun _ => rfl) last) other

private theorem rotate_leg (side : Bool) :
    (rotate f).thenDo ((CubeSub.close side : CubeSub (f+1) f).lift).lift =
      (CubeSub.close side : CubeSub ((f+1)+1) (f+1)).lift.thenDo (SquareAxes.swapFresh f) := by
  funext index
  refine Fin.cases rfl (fun other => ?_) index
  refine Fin.cases ?_ (fun last => ?_) other
  · cases side <;> rfl
  · exact Fin.cases rfl (fun _ => rfl) last

private abbrev root := genericCube f
private abbrev point := (representable f).restrict (genericCube f) CubeSub.weaken
private abbrev doubled := (representable f).restrict (point (f := f)) CubeSub.weaken

private theorem const_classify (X : RussellCode.{u} f) :
    (X.reindex (uaExterior f)).reindex (uaExterior (f+1)) = X.classify.apply (doubled (f := f)) := by
  refine Eq.symm ?_
  exact (X.classify.natural ((representable f).restrict (genericCube f) CubeSub.weaken) CubeSub.weaken).symm.trans
    (congrArg (fun type => russellUniverse.restrict type CubeSub.weaken)
      ((X.classify.natural (genericCube f) CubeSub.weaken).symm.trans
        (congrArg (fun type => russellUniverse.restrict type CubeSub.weaken) X.classify_generic)))

private def suppliedMember : (pathOfCodes (finalA first next A) (finalB first next B)).Member (doubled (f := f)) where
  value := russellUniverse.restrict (comparisonCube first next A B equivalence) (rotate f)
  atLine := rfl
  endpoint side := by
    refine (russellUniverse.compose (comparisonCube first next A B equivalence) (rotate f) (CubeSub.close side)).trans ?_
    rw [rotate_path]
    exact (comparisonCube_marked first next A B equivalence side).trans (const_classify (if side then finalB first next B else finalA first next A))

def supplied : (family first next A B).total.At ((f+1)+1) :=
  ⟨doubled (f := f), suppliedMember first next A B equivalence⟩

theorem supplied_at :
    (family first next A B).projection.apply (supplied first next A B equivalence) =
      (representable f).restrict (point (f := f)) CubeSub.weaken.lift :=
  (restrict_weaken_lift (representable f) (root (f := f)) CubeSub.weaken).symm

private theorem supplied_close (side : Bool) :
    ((family first next A B).total.restrict (supplied first next A B equivalence) (CubeSub.close side)).2.value =
      russellUniverse.restrict (russellUniverse.restrict (comparisonCube first next A B equivalence) (CubeSub.close side))
        (SquareAxes.swapFresh f) := by
  change russellUniverse.restrict (russellUniverse.restrict (comparisonCube first next A B equivalence) (rotate f))
    (CubeSub.close side : CubeSub ((f+1)+1) (f+1)).lift = _
  refine (russellUniverse.compose _ _ _).trans ?_
  rw [rotate_time]
  exact (russellUniverse.compose _ _ _).symm

theorem supplied_lower :
    (family first next A B).total.restrict (supplied first next A B equivalence) (CubeSub.close false) =
      (nearPath first next A B equivalence).value := by
  have site := restrict_weaken_close (representable f) (point (f := f)) false
  exact Sigma.ext site (PathLine.Member.heq_value site
    ((supplied_close first next A B equivalence false).trans
      (congrArg (fun code => russellUniverse.restrict code (SquareAxes.swapFresh f))
        (comparisonCube_bottom first next A B equivalence))))

theorem supplied_upper :
    (family first next A B).total.restrict (supplied first next A B equivalence) (CubeSub.close true) =
      (directPath first next A B equivalence).value := by
  have site := restrict_weaken_close (representable f) (point (f := f)) true
  exact Sigma.ext site (PathLine.Member.heq_value site
    ((supplied_close first next A B equivalence true).trans
      (congrArg (fun code => russellUniverse.restrict code (SquareAxes.swapFresh f))
        (comparisonCube_top first next A B equivalence))))

private theorem supplied_leg (side : Bool) :
    ((family first next A B).total.restrict (supplied first next A B equivalence)
        (CubeSub.close side : CubeSub (f+1) f).lift).2.value =
      russellUniverse.restrict (russellUniverse.restrict (comparisonCube first next A B equivalence)
        (CubeSub.close side : CubeSub ((f+1)+1) (f+1)).lift) (SquareAxes.swapFresh f) := by
  change russellUniverse.restrict (russellUniverse.restrict (comparisonCube first next A B equivalence) (rotate f))
    ((CubeSub.close side : CubeSub (f+1) f).lift).lift = _
  refine (russellUniverse.compose _ _ _).trans ?_
  rw [rotate_leg]
  exact (russellUniverse.compose _ _ _).symm

private theorem doubled_leg (side : Bool) :
    (representable f).restrict (doubled (f := f)) (CubeSub.close side : CubeSub (f+1) f).lift = point (f := f) :=
  (restrict_weaken_lift (representable f) (point (f := f)) (CubeSub.close side)).trans
    (congrArg (fun site => (representable f).restrict site CubeSub.weaken)
      (restrict_weaken_close (representable f) (root (f := f)) side))

private def rootInitial : (family first next A B).total.At f :=
  ⟨root (f := f), initialPath first next A B equivalence⟩

private def initialSection : Map (representable f) (family first next A B).total :=
  nameMap (rootInitial first next A B equivalence)

private theorem initial_section_generic :
    (initialSection first next A B equivalence).apply (root (f := f)) = rootInitial first next A B equivalence :=
  nameMap_generic (rootInitial first next A B equivalence)

private def degenerate : (family first next A B).total.At (f+1) :=
  (family first next A B).total.restrict ((initialSection first next A B equivalence).apply (root (f := f))) CubeSub.weaken

private theorem degenerate_at : (degenerate first next A B equivalence).1 = point (f := f) :=
  congrArg (fun value : (family first next A B).total.At f =>
    (representable f).restrict value.1 CubeSub.weaken) (initial_section_generic first next A B equivalence)

theorem supplied_wall (side : Bool) :
    (family first next A B).total.restrict (supplied first next A B equivalence)
      (CubeSub.close side : CubeSub (f+1) f).lift =
      if side then (farPath first next A B equivalence).value else degenerate first next A B equivalence := by
  have site := doubled_leg (f := f) side
  cases side
  · have names := site.trans (degenerate_at first next A B equivalence).symm
    refine Sigma.ext names (PathLine.Member.heq_value names ?_)
    have fixed : (CubeSub.weaken : CubeSub (f+1) ((f+1)+1)).thenDo (SquareAxes.swapFresh f) =
        (CubeSub.weaken : CubeSub f (f+1)).lift := by
      funext name
      exact Fin.cases rfl (fun _ => rfl) name
    refine (supplied_leg first next A B equivalence false).trans ?_
    refine (congrArg (fun code => russellUniverse.restrict code (SquareAxes.swapFresh f))
      (comparisonCube_left first next A B equivalence)).trans ?_
    refine (russellUniverse.compose (innerCode first next A B equivalence) CubeSub.weaken (SquareAxes.swapFresh f)).trans ?_
    rw [fixed]
    exact (congrArg (fun value : (family first next A B).total.At f =>
      russellUniverse.restrict value.2.value (CubeSub.weaken : CubeSub f (f+1)).lift)
        (initial_section_generic first next A B equivalence)).symm
  · exact Sigma.ext site (PathLine.Member.heq_value site
      ((supplied_leg first next A B equivalence true).trans
        (congrArg (fun code => russellUniverse.restrict code (SquareAxes.swapFresh f))
          (IsoPath.compositionSquare_right (near first next A B equivalence) (far first next A B equivalence)))))

private noncomputable abbrev pathKan :=
  (fibrantPathOfCodes (finalA first next A) (finalB first next B)).kan

private def chosenBox : TwoWallBox (family first next A B).projection f where
  line := point (f := f)
  cap := (nearPath first next A B equivalence).value
  capAt := (nearPath first next A B equivalence).atLine.trans
    (congrArg (fun name => (representable f).restrict name CubeSub.weaken)
      (restrict_weaken_close (representable f) (root (f := f)) false).symm)
  walls side := if side then (farPath first next A B equivalence).value else degenerate first next A B equivalence
  wallAt side := by
    cases side
    · exact degenerate_at first next A B equivalence
    · exact (farPath first next A B equivalence).atLine
  wallLower side := by
    cases side
    · exact (restrict_weaken_close (family first next A B).total
        ((initialSection first next A B equivalence).apply (root (f := f))) false).trans
          ((nearPath first next A B equivalence).endpoint false).symm
    · exact ((farPath first next A B equivalence).endpoint false).trans ((nearPath first next A B equivalence).endpoint true).symm

/-- Compare the chosen concatenation fill with the supplied composition
    cube inside the presheaf of paths with the original endpoints fixed. -/
noncomputable def compositionComparison :
    (family first next A B).total.At ((f+1)+1) :=
  (chosenBox first next A B equivalence).compareFiller (pathKan first next A B)
    (supplied first next A B equivalence) (supplied_at first next A B equivalence)
    (supplied_lower first next A B equivalence) (supplied_wall first next A B equivalence)

theorem compositionComparison_at :
    (family first next A B).projection.apply (compositionComparison first next A B equivalence) = doubled (f := f) := by
  refine ((chosenBox first next A B equivalence).compareFiller_at (pathKan first next A B)
    (supplied first next A B equivalence) (supplied_at first next A B equivalence)
    (supplied_lower first next A B equivalence) (supplied_wall first next A B equivalence)).trans ?_
  refine (congrArg (fun site => (representable f).restrict site (SquareAxes.dropBoth f))
    (restrict_weaken_close (representable f) (root (f := f)) true)).trans ?_
  exact ((representable f).compose (root (f := f)) CubeSub.weaken CubeSub.weaken).symm

theorem compositionComparison_concat :
    (family first next A B).total.restrict (compositionComparison first next A B equivalence) (CubeSub.close false) =
      (CodeSquare.concat (nearPath first next A B equivalence) (farPath first next A B equivalence)).value :=
  (chosenBox first next A B equivalence).compareFiller_kZero (pathKan first next A B)
    (supplied first next A B equivalence) (supplied_at first next A B equivalence)
    (supplied_lower first next A B equivalence) (supplied_wall first next A B equivalence)

theorem compositionComparison_direct :
    (family first next A B).total.restrict (compositionComparison first next A B equivalence) (CubeSub.close true) =
      (directPath first next A B equivalence).value :=
  ((chosenBox first next A B equivalence).compareFiller_kOne (pathKan first next A B)
    (supplied first next A B equivalence) (supplied_at first next A B equivalence)
    (supplied_lower first next A B equivalence) (supplied_wall first next A B equivalence)).trans
      (supplied_upper first next A B equivalence)


private abbrev homotopyFamily := CodeSquare.between (initialPath first next A B equivalence) (finalPath first next A B equivalence)

theorem compositionComparison_fixed (side : Bool) :
    (family first next A B).total.restrict (compositionComparison first next A B equivalence) (SquareAxes.closeJ f side) =
      (family first next A B).total.restrict
        (((homotopyFamily first next A B equivalence).endpoint side).apply (root (f := f))) CubeSub.weaken := by
  refine ((chosenBox first next A B equivalence).compareFiller_j (pathKan first next A B)
    (supplied first next A B equivalence) (supplied_at first next A B equivalence)
    (supplied_lower first next A B equivalence) (supplied_wall first next A B equivalence) side).trans ?_
  apply congrArg (fun point => (family first next A B).total.restrict point CubeSub.weaken)
  cases side
  · exact restrict_weaken_close (family first next A B).total
      ((initialSection first next A B equivalence).apply (root (f := f))) true
  · exact (farPath first next A B equivalence).endpoint true

private noncomputable def swappedComparison : (homotopyFamily first next A B equivalence).Member (point (f := f)) where
  value := (family first next A B).total.restrict (compositionComparison first next A B equivalence) (SquareAxes.swapFresh f)
  atLine := by
    let project := (family first next A B).projection
    refine (project.natural (compositionComparison first next A B equivalence) (SquareAxes.swapFresh f)).symm.trans ?_
    refine (congrArg (fun location => (representable f).restrict location (SquareAxes.swapFresh f))
      (compositionComparison_at first next A B equivalence)).trans ?_
    change (representable f).restrict (doubled (f := f)) (SquareAxes.swapFresh f) = doubled (f := f)
    rw [(representable f).compose (point (f := f)) CubeSub.weaken (SquareAxes.swapFresh f),
      (representable f).compose (root (f := f)) CubeSub.weaken, ← cube_compose, SquareAxes.dropBoth_swap]
    exact ((representable f).compose (root (f := f)) CubeSub.weaken CubeSub.weaken).symm
  endpoint side := by
    let types := family first next A B
    refine (types.total.compose (compositionComparison first next A B equivalence) (SquareAxes.swapFresh f) (CubeSub.close side)).trans ?_
    rw [SquareAxes.swap_close]
    exact (compositionComparison_fixed first next A B equivalence side).trans
      (((homotopyFamily first next A B equivalence).endpoint side).natural (root (f := f)) CubeSub.weaken)

noncomputable abbrev homotopyComposite :=
  CodeSquare.concat (nearPath first next A B equivalence) (farPath first next A B equivalence)

private noncomputable def namedHomotopy (side : Bool) :
    Map (representable f) (homotopyFamily first next A B equivalence).displayed.total :=
  nameMap (⟨root (f := f), if side then directPath first next A B equivalence else homotopyComposite first next A B equivalence⟩ :
    (homotopyFamily first next A B equivalence).displayed.total.At f)

noncomputable def comparisonLine :
    PathLine (representable f) (homotopyFamily first next A B equivalence).displayed.projection := by
  refine PathLine.homogeneous (namedHomotopy first next A B equivalence) ?_
  intro k side site
  let types := (homotopyFamily first next A B equivalence).displayed
  let path := if side then directPath first next A B equivalence else homotopyComposite first next A B equivalence
  have equality : (namedHomotopy first next A B equivalence side).thenMap types.projection = Map.identityMap (representable f) :=
    (nameMap_natural types.projection (⟨root (f := f), path⟩ : types.total.At f)).trans (cubeMap_identity f)
  exact congrArg (fun map => map.apply site) equality

/-- The actual three-cell comparing the chosen concatenation of Ua
    substitution homotopies with the direct composite homotopy. The
    original endpoint codes and both path endpoints remain fixed. -/
noncomputable def compositionHigherPath : (comparisonLine first next A B equivalence).Member (root (f := f)) where
  value := ⟨point (f := f), swappedComparison first next A B equivalence⟩
  atLine := rfl
  endpoint side := by
    let types := (homotopyFamily first next A B equivalence).displayed
    let selected := if side then directPath first next A B equivalence else homotopyComposite first next A B equivalence
    have finish : (namedHomotopy first next A B equivalence side).apply (root (f := f)) = (⟨root (f := f), selected⟩ : types.total.At f) :=
      nameMap_generic (context := types.total) (⟨root (f := f), selected⟩ : types.total.At f)
    refine Eq.trans ?_ finish.symm
    have site := restrict_weaken_close (representable f) (root (f := f)) side
    refine Sigma.ext site (PathLine.Member.heq_value site ?_)
    let F := (family first next A B).total
    change F.restrict (F.restrict (compositionComparison first next A B equivalence) (SquareAxes.swapFresh f))
      (CubeSub.close side).lift = selected.value
    refine (F.compose _ _ _).trans ?_
    rw [SquareAxes.swap_close_lift]
    cases side
    · exact compositionComparison_concat first next A B equivalence
    · exact compositionComparison_direct first next A B equivalence


end NatCubical.Glue.Sections.Russell.UaReindex
