import CubicalRecursiveCircleRelativeFrames

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Dimension Profile liftProfile pullCube)
open SimpleFunctions (ChartImage ReductionPath)

mutual
  /-- Relative typing at every composition node. Boundary equations are
      checked on the actual ambient intersections and can themselves
      mention recursively relative terms. -/
  inductive HereditaryTyped : {d : Nat} → Profile d → Expr d → Prop
    | atom (chart : Profile d) (value : CircleAtom d) : HereditaryTyped chart (.atom value)
    | hcomp {chart : Profile d} {cap : Expr d} {rows : Rows d}
        (capTyped : HereditaryTyped chart cap)
        (linesTyped : ∀ row ∈ rows.entries, HereditaryTyped (liftProfile (chart ++ row.1)) row.2)
        (lower : ∀ row ∈ rows.entries, HereditaryEquation (chart ++ row.1) cap (row.2.endpoint false))
        (overlap : ∀ first ∈ rows.entries, ∀ next ∈ rows.entries,
          HereditaryEquation (liftProfile ((chart ++ first.1) ++ next.1)) first.2 next.2) :
        HereditaryTyped chart (.hcomp cap rows)

  /-- Equations for the recursively relative presentation. In particular,
      passing from a relative box to a full wall requires its full certificate. -/
  inductive HereditaryEquation : {d : Nat} → Profile d → Expr d → Expr d → Prop
    | original : ContextualEquation chart left right → HereditaryEquation chart left right
    | reflexive : HereditaryTyped chart term → HereditaryEquation chart term term
    | full {chart : Profile d} {cap : Expr d} {rows : Rows d} {row : Profile d × Expr (d+1)}
        (typed : HereditaryTyped chart (.hcomp cap rows)) (member : row ∈ rows.entries)
        (active : Covers chart row.1) :
        HereditaryEquation chart (.hcomp cap rows) (row.2.endpoint true)
    | hcomp {chart : Profile d} {leftCap rightCap : Expr d} {leftRows rightRows : Rows d}
        (leftTyped : HereditaryTyped chart (.hcomp leftCap leftRows))
        (rightTyped : HereditaryTyped chart (.hcomp rightCap rightRows))
        (cap : HereditaryEquation chart leftCap rightCap)
        (rows : HereditaryRowsEquation chart leftRows rightRows) :
        HereditaryEquation chart (.hcomp leftCap leftRows) (.hcomp rightCap rightRows)
    | empty {chart : Profile d} (impossible : ¬ CCHMGeometry.Consistent (BoundSides.signed chart))
        (leftTyped : HereditaryTyped chart left) (rightTyped : HereditaryTyped chart right) :
        HereditaryEquation chart left right
    | extensional {chart : Profile d} {leftCap rightCap : Expr d} {leftRows rightRows : Rows d}
        (leftTyped : HereditaryTyped chart (.hcomp leftCap leftRows))
        (rightTyped : HereditaryTyped chart (.hcomp rightCap rightRows))
        (cap : HereditaryEquation chart leftCap rightCap)
        (extent : SameExtent chart leftRows rightRows)
        (overlap : ∀ first ∈ leftRows.entries, ∀ next ∈ rightRows.entries,
          HereditaryEquation (liftProfile ((chart ++ first.1) ++ next.1)) first.2 next.2) :
        HereditaryEquation chart (.hcomp leftCap leftRows) (.hcomp rightCap rightRows)
    | symm : HereditaryEquation chart left right → HereditaryEquation chart right left
    | trans : HereditaryEquation chart first middle → HereditaryEquation chart middle last →
        HereditaryEquation chart first last
    | restrict {source : Profile d} {target : Profile e} {left right : Expr d}
        (equation : HereditaryEquation source left right) (sub : CubeSub d e) (forced : ChartImage sub source target) :
        HereditaryEquation target (left.reindex sub) (right.reindex sub)

  inductive HereditaryRowsEquation : {d : Nat} → Profile d → Rows d → Rows d → Prop
    | empty {chart : Profile d} : HereditaryRowsEquation chart .empty .empty
    | cons {chart : Profile d} (face : Profile d)
        (line : HereditaryEquation (liftProfile (chart ++ face)) leftLine rightLine)
        (tail : HereditaryRowsEquation chart leftTail rightTail) :
        HereditaryRowsEquation chart (.cons face leftLine leftTail) (.cons face rightLine rightTail)
end

private theorem profilePull_identity (profile : Profile d) : pullCube CubeSub.identity profile = [profile] := by
  unfold pullCube
  rw [Dimension.subst_identity]
  induction profile with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨name, side⟩
    simp [BoundSides.profileDimension, Dimension.clauses, ih]

theorem imageIdentity {source target : Profile d} (covered : Covers target source) :
    ChartImage CubeSub.identity source target :=
  ⟨source, by rw [profilePull_identity]; exact List.mem_cons_self, covered⟩

theorem HereditaryEquation.refine {source target : Profile d} {left right : Expr d}
    (equation : HereditaryEquation source left right) (covered : Covers target source) :
    HereditaryEquation target left right := by
  simpa only [Expr.reindex_identity] using equation.restrict CubeSub.identity (imageIdentity covered)

private theorem coversBoth {scope a b : Profile d} (first : Covers scope a) (next : Covers scope b) :
    Covers scope (a ++ b) := by
  intro literal member
  exact (List.mem_append.mp member).elim (first literal) (next literal)

private theorem imageClose (side : Bool) {source target : Profile d} (covered : Covers target source) :
    ChartImage (CubeSub.close side) (liftProfile source) target := by
  refine ⟨source, ?_, covered⟩
  rw [← CubeSub.close_fromBasic, BoundSides.pullCube_basic, BoundSides.pull_close_liftProfile]
  exact List.mem_cons_self

theorem Rows.reindex_origin {rows : Rows d} {sub : CubeSub d e} {row : Profile e × Expr (e+1)}
    (member : row ∈ (rows.reindex sub).entries) :
    ∃ old ∈ rows.entries, ∃ face ∈ pullCube sub old.1, (face, old.2.reindex sub.lift) = row := by
  rw [Rows.reindexed_entries] at member
  obtain ⟨old, oldMember, hit⟩ := List.mem_flatMap.mp member
  obtain ⟨face, visible, eq⟩ := List.mem_map.mp hit
  exact ⟨old, oldMember, face, visible, eq⟩

/-- The whole relative derivation survives actual signed cubical reindexing.
    In particular a replicated row receives its own lower and overlap proof. -/
theorem HereditaryTyped.reindex {source : Profile d} {term : Expr d}
    (typed : HereditaryTyped source term) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) : HereditaryTyped target (term.reindex sub) :=
  match term, typed with
  | .atom value, .atom _ _ => .atom target (value.reindex sub)
  | .hcomp cap rows, .hcomp capTyped lines lower overlap => by
    refine HereditaryTyped.hcomp (capTyped.reindex sub forced) ?_ ?_ ?_
    · intro row member
      obtain ⟨old, oldMember, face, hit, rfl⟩ := Rows.reindex_origin member
      exact (lines old oldMember).reindex sub.lift (BoundSides.pullCube_lift_coverage sub (BoundSides.pullCube_append_coverage sub forced hit))
    · intro row member
      obtain ⟨old, oldMember, face, hit, rfl⟩ := Rows.reindex_origin member
      change HereditaryEquation (target ++ face) (cap.reindex sub) ((old.2.reindex sub.lift).endpoint false)
      rw [Expr.endpoint_reindex]
      exact (lower old oldMember).restrict sub (BoundSides.pullCube_append_coverage sub forced hit)
    · intro left inLeft right inRight
      obtain ⟨first, firstMember, leftFace, leftHit, rfl⟩ := Rows.reindex_origin inLeft
      obtain ⟨next, nextMember, rightFace, rightHit, rfl⟩ := Rows.reindex_origin inRight
      exact (overlap first firstMember next nextMember).restrict sub.lift
        (BoundSides.pullCube_lift_coverage sub (BoundSides.pullCube_append_coverage sub
          (BoundSides.pullCube_append_coverage sub forced leftHit) rightHit))
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box ‹_›

theorem HereditaryTyped.refine {source target : Profile d} {term : Expr d}
    (typed : HereditaryTyped source term) (covered : Covers target source) : HereditaryTyped target term := by
  simpa only [Expr.reindex_identity] using typed.reindex CubeSub.identity (imageIdentity covered)

private theorem originalStructural {chart : Profile d} {left right : Expr d}
    (first : SystemTyped left) (next : SystemTyped right) (equal : SystemEq chart left right) :
    HereditaryEquation chart left right :=
  .original (.root (.extensional first next equal))

/-- Every original checked circle expression has the hereditary typing,
    in every ambient chart. -/
theorem systemTyped_toHereditary (chart : Profile d) (term : Expr d) (typed : SystemTyped term) :
    HereditaryTyped chart term :=
  match term with
  | .atom value => .atom chart value
  | .hcomp cap rows => by
    have old := (systemTyped_hcomp_iff cap rows).mp typed
    refine .hcomp (systemTyped_toHereditary chart cap old.1.1) ?_ ?_ ?_
    · intro row member
      exact systemTyped_toHereditary (liftProfile (chart ++ row.1)) row.2 (old.1.2 row member).1.1
    · intro row member
      have exactRow := old.1.2 row member
      exact (originalStructural old.1.1 exactRow.1.2.1 exactRow.2).refine
        (BoundSides.covers_append_right chart row.1)
    · intro left inLeft right inRight
      have leftTyped := (old.1.2 left inLeft).1.1
      have rightTyped := (old.1.2 right inRight).1.1
      exact (originalStructural leftTyped rightTyped (old.2 left inLeft right inRight)).refine
        (coversBoth ((BoundSides.covers_append_left (chart ++ left.1) right.1).trans
          (BoundSides.covers_append_right chart left.1)) (BoundSides.covers_append_right (chart ++ left.1) right.1)).lift
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box ‹_›

abbrev HereditaryLines (chart : Profile d) (rows : Rows d) : Prop :=
  ∀ row ∈ rows.entries, HereditaryTyped (liftProfile (chart ++ row.1)) row.2

private theorem HereditaryLines.head {chart : Profile d} {face : Profile d} {line : Expr (d+1)}
    {tail : Rows d} (typed : HereditaryLines chart (.cons face line tail)) :
    HereditaryTyped (liftProfile (chart ++ face)) line :=
  typed (face, line) List.mem_cons_self

private theorem HereditaryLines.tail {chart : Profile d} {face : Profile d} {line : Expr (d+1)}
    {rows : Rows d} (typed : HereditaryLines chart (.cons face line rows)) : HereditaryLines chart rows :=
  fun row member => typed row (List.mem_cons_of_mem _ member)

private theorem HereditaryLines.cons {chart : Profile d} {face : Profile d} {line : Expr (d+1)}
    {rows : Rows d} (head : HereditaryTyped (liftProfile (chart ++ face)) line)
    (tail : HereditaryLines chart rows) : HereditaryLines chart (.cons face line rows) := by
  intro row member
  simp only [Rows.entries, List.mem_cons] at member
  rcases member with rfl | member
  · exact head
  · exact tail row member

theorem HereditaryRowsEquation.refl (chart : Profile d) (rows : Rows d)
    (typed : HereditaryLines chart rows) : HereditaryRowsEquation chart rows rows :=
  match rows with
  | .empty => .empty
  | .cons face _ tail => .cons face (.reflexive typed.head) (.refl chart tail typed.tail)
termination_by structural rows

private theorem HereditaryRowsEquation.oldLine {chart : Profile d} {left right : Rows d}
    (eq : HereditaryRowsEquation chart left right) (row : Profile d × Expr (d+1))
    (member : row ∈ right.entries) :
    ∃ old, (row.1, old) ∈ left.entries ∧ HereditaryEquation (liftProfile (chart ++ row.1)) old row.2 :=
  match eq with
  | .empty => nomatch member
  | .cons face line tail => by
    simp only [Rows.entries, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨_, List.mem_cons_self, line⟩
    · obtain ⟨old, oldMember, proof⟩ := tail.oldLine row member
      exact ⟨old, List.mem_cons_of_mem _ oldMember, proof⟩
termination_by structural eq

/-- Replace an arbitrary number of fields by recursively relative terms.
    The same shell acquires relative lower and overlap equations. -/
theorem HereditaryTyped.replace {chart : Profile d} {cap nextCap : Expr d} {rows nextRows : Rows d}
    (before : HereditaryTyped chart (.hcomp cap rows)) (capTyped : HereditaryTyped chart nextCap)
    (linesTyped : HereditaryLines chart nextRows)
    (caps : HereditaryEquation chart cap nextCap) (sides : HereditaryRowsEquation chart rows nextRows) :
    HereditaryTyped chart (.hcomp nextCap nextRows) := by
  cases before with
  | hcomp _ _ lower overlap =>
    refine .hcomp capTyped linesTyped ?_ ?_
    · intro row member
      obtain ⟨old, oldMember, edit⟩ := sides.oldLine row member
      exact (caps.refine (BoundSides.covers_append_left chart row.1)).symm.trans
        ((lower (row.1, old) oldMember).trans (edit.restrict (CubeSub.close false) (imageClose false (fun _ h => h))))
    · intro left inLeft right inRight
      obtain ⟨oldLeft, leftMember, leftEdit⟩ := sides.oldLine left inLeft
      obtain ⟨oldRight, rightMember, rightEdit⟩ := sides.oldLine right inRight
      have leftCover := BoundSides.covers_append_left (chart ++ left.1) right.1
      have rightCover := coversBoth (leftCover.trans (BoundSides.covers_append_left chart left.1))
        (BoundSides.covers_append_right (chart ++ left.1) right.1)
      exact (leftEdit.refine leftCover.lift).symm.trans
        ((overlap (left.1, oldLeft) leftMember (right.1, oldRight) rightMember).trans
          (rightEdit.refine rightCover.lift))

mutual
  /-- With hereditary certificates every syntactic contextual step is
      admissible. The old global structural test is absent from the step. -/
  theorem RawContextStep.hereditary {chart : Profile d} {left right : Expr d}
      (move : RawContextStep chart left right) :
      HereditaryTyped chart left → HereditaryTyped chart right ∧ HereditaryEquation chart left right :=
    match move with
    | .atomic changed => fun _ =>
      ⟨.atom _ _, .original (.root (HeadStep.atomic changed).toEquation)⟩
    | .full (wall := row) member active => fun typed =>
      ⟨by
        cases typed with
        | hcomp _ lines _ _ =>
          exact (lines row member).reindex (CubeSub.close true) (imageClose true (coversBoth (fun _ h => h) active)),
        .full typed member active⟩
    | .cap (rows := rows) edited => fun typed => by
      cases typed with
      | hcomp capTyped lines lower overlap =>
        obtain ⟨after, equation⟩ := edited.hereditary capTyped
        let before := HereditaryTyped.hcomp capTyped lines lower overlap
        have rowEq := HereditaryRowsEquation.refl _ rows lines
        let result := before.replace after lines equation rowEq
        exact ⟨result, .hcomp before result equation rowEq⟩
    | .rows edited => fun typed => by
      cases typed with
      | hcomp capTyped lines lower overlap =>
        obtain ⟨after, equation⟩ := edited.hereditary lines
        let before := HereditaryTyped.hcomp capTyped lines lower overlap
        let capEq := HereditaryEquation.reflexive capTyped
        let result := before.replace capTyped after capEq equation
        exact ⟨result, .hcomp before result capEq equation⟩
  termination_by structural move

  theorem RawRowStep.hereditary {chart : Profile d} {left right : Rows d}
      (move : RawRowStep chart left right) :
      HereditaryLines chart left → HereditaryLines chart right ∧ HereditaryRowsEquation chart left right :=
    match move with
    | .line face edited => fun typed =>
      let next := edited.hereditary typed.head
      ⟨HereditaryLines.cons next.1 typed.tail, .cons face next.2 (.refl _ _ typed.tail)⟩
    | .tail face edited => fun typed =>
      let next := edited.hereditary typed.tail
      ⟨HereditaryLines.cons typed.head next.1, .cons face (.reflexive typed.head) next.2⟩
  termination_by structural move
end

abbrev HereditaryPath (chart : Profile d) := ReductionPath (RawContextStep chart)

theorem hereditaryPath_certificate {chart : Profile d} {left right : Expr d}
    (path : HereditaryPath chart left right) (typed : HereditaryTyped chart left) :
    HereditaryTyped chart right ∧ HereditaryEquation chart left right := by
  induction path with
  | refl => exact ⟨typed, .reflexive typed⟩
  | more move _ ih =>
    obtain ⟨middle, one⟩ := move.hereditary typed
    obtain ⟨last, rest⟩ := ih middle
    exact ⟨last, one.trans rest⟩

theorem hereditaryStep_wellFounded (chart : Profile d) :
    WellFounded (fun next current : Expr d => RawContextStep chart current next) :=
  Subrelation.wf (fun step => step.decreases) (measure Expr.contextWeight).wf

def HereditaryNormal (chart : Profile d) (term : Expr d) : Prop :=
  ∀ next, ¬ RawContextStep chart term next

/-- Executable normalization, with the recursively relative certificate
    carried by the separate preservation theorem. -/
def hereditaryNormalForm (chart : Profile d) (term : Expr d) : Expr d :=
  match hit : rawContextCandidates chart term with
  | [] => term
  | next :: _ =>
    have _smaller := ((mem_rawContextCandidates_iff chart term next).mp (hit.symm ▸ List.mem_cons_self)).decreases
    hereditaryNormalForm chart next
termination_by term.contextWeight
decreasing_by exact _smaller

theorem hereditaryNormalForm_spec (chart : Profile d) (term : Expr d) :
    HereditaryPath chart term (hereditaryNormalForm chart term) ∧
      HereditaryNormal chart (hereditaryNormalForm chart term) := by
  rw [hereditaryNormalForm.eq_def]
  split
  · rename_i noSteps
    refine ⟨.refl _, ?_⟩
    intro next move
    have member := (mem_rawContextCandidates_iff chart term next).mpr move
    rw [noSteps] at member
    cases member
  · rename_i next rest present
    have move := (mem_rawContextCandidates_iff chart term next).mp (present.symm ▸ List.mem_cons_self)
    obtain ⟨path, normal⟩ := hereditaryNormalForm_spec chart next
    exact ⟨.more move path, normal⟩
termination_by term.contextWeight
decreasing_by exact move.decreases

theorem hereditaryNormalForm_typed {chart : Profile d} {term : Expr d} (typed : HereditaryTyped chart term) :
    HereditaryTyped chart (hereditaryNormalForm chart term) ∧
      HereditaryEquation chart term (hereditaryNormalForm chart term) :=
  hereditaryPath_certificate (hereditaryNormalForm_spec chart term).1 typed

end NatCubical.DependentVectors.RecursiveCircle
