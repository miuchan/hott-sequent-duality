import NatCubical

namespace NatCubical
namespace Sides

open CCHMGeometry

/-- A side line lives in a context with a fresh composition dimension at
    name 0. Its outer dimension names are one greater than the ambient names. -/
structure Branch (variables : Nat) where
  profile : Clause
  line : Term variables

abbrev Side (variables : Nat) := List (Branch variables)

def outerImage (name : Nat) : Formula := identityImage name.succ

def endpointImage (i : Bool) : Nat → Formula
  | 0 => if i then .top else .bottom
  | n + 1 => identityImage n

def openMask (mask : Formula) : Formula :=
  mask.subst (dimensionImage outerImage)

def openOuter (term : Term variables) : Term variables :=
  substitute ⟨outerImage, Term.var⟩ term

def closeAt (i : Bool) (line : Term variables) : Term variables :=
  substitute ⟨endpointImage i, Term.var⟩ line

private theorem open_close_image (i : Bool) (name : Nat) :
    composeImage outerImage (endpointImage i) name = identityImage name := rfl

theorem open_close_mask (i : Bool) (mask : Formula) :
    (openMask mask).subst (dimensionImage (endpointImage i)) = mask := by
  have composeMap (literal : Literal) :
      ((dimensionImage outerImage literal).subst (dimensionImage (endpointImage i))) =
        dimensionImage identityImage literal := by
    have images : (fun name => (outerImage name).subst (dimensionImage (endpointImage i))) =
        identityImage := funext (open_close_image i)
    rw [dimensionImage_comp, images]
  unfold openMask
  rw [subst_subst]
  simp only [composeMap, subst_identityImage]

theorem close_open_outer (i : Bool) (term : Term variables) :
    closeAt i (openOuter term) = term := by
  unfold closeAt openOuter
  rw [substitute_composition]
  calc
    substitute ((⟨outerImage, Term.var⟩ : MixedSubstitution variables variables).thenDo
        ⟨endpointImage i, Term.var⟩) term = substitute (MixedSubstitution.identity variables) term := by
      apply substitute_congr
      · intro name valuation
        change (composeImage outerImage (endpointImage i) name).eval valuation =
          (identityImage name).eval valuation
        rw [open_close_image]
      · intro k
        rfl
    _ = term := substitute_identity term

theorem close_local {left right : Term variables} {mask : Formula}
    (localEq : LocalConversion (openMask mask) left right) (i : Bool) :
    LocalConversion mask (closeAt i left) (closeAt i right) := by
  have factor : faceImplies mask ((openMask mask).subst (dimensionImage (endpointImage i))) = true := by
    rw [open_close_mask]
    exact (faceImplies_iff _ _).mpr (fun _ _ h => h)
  exact local_substitute ⟨endpointImage i, Term.var⟩ factor localEq

def Branch.mask (branch : Branch variables) : Formula := clauseFormula branch.profile

def extent (side : Side variables) : Formula := fromClauses (side.map Branch.profile)

def mapLines (apply : Term variables → Term variables) : Side variables → Side variables :=
  List.map fun branch => ⟨branch.profile, apply branch.line⟩

def intersection (left right : Branch variables) : Formula :=
  .meet left.mask right.mask

def LowerEdge (cap : Term variables) (side : Side variables) : Prop :=
  ∀ branch ∈ side, LocalConversion branch.mask cap (closeAt false branch.line)

def Overlaps (side : Side variables) : Prop :=
  ∀ left ∈ side, ∀ right ∈ side,
    LocalConversion (openMask (intersection left right)) left.line right.line

/-- A certificate checks the entire side on overlaps before selecting an
    endpoint. The lower-edge check uses the actual start of each side line. -/
structure Valid (cap : Term variables) (side : Side variables) : Prop where
  profiles : ∀ branch ∈ side, Consistent branch.profile
  lower : LowerEdge cap side
  overlaps : Overlaps side

def check (cap : Term variables) (side : Side variables) : Bool :=
  (side.all fun branch =>
    consistentB branch.profile && checkLocal branch.mask cap (closeAt false branch.line)) &&
  (side.all fun left => side.all fun right =>
    checkLocal (openMask (intersection left right)) left.line right.line)

theorem check_iff (cap : Term variables) (side : Side variables) :
    check cap side = true ↔ Valid cap side := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, consistentB_iff, checkLocal_iff]
  constructor
  · intro h
    exact ⟨fun b hb => (h.left b hb).left, fun b hb => (h.left b hb).right, h.right⟩
  · intro valid
    exact ⟨fun b hb => ⟨valid.profiles b hb, valid.lower b hb⟩, valid.overlaps⟩

instance (cap : Term variables) (side : Side variables) : Decidable (Valid cap side) :=
  decidable_of_iff (check cap side = true) (check_iff cap side)

theorem Valid.endpoints_overlap {cap : Term variables} {side : Side variables}
    (valid : Valid cap side) {left right : Branch variables}
    (leftMember : left ∈ side) (rightMember : right ∈ side) (i : Bool) :
    LocalConversion (intersection left right) (closeAt i left.line) (closeAt i right.line) :=
  close_local (valid.overlaps left leftMember right rightMember) i

def fullBranch (side : Side variables) : Option (Branch variables) :=
  side.find? fun branch => branch.profile.isEmpty

theorem fullBranch_sound {side : Side variables} {branch : Branch variables}
    (found : fullBranch side = some branch) : branch ∈ side ∧ branch.profile = [] := by
  have empty : (fun (b : Branch variables) => b.profile.isEmpty) branch = true :=
    @List.find?_some (Branch variables) (fun b => b.profile.isEmpty) branch side found
  exact ⟨List.mem_of_find?_eq_some found, List.isEmpty_iff.mp empty⟩

theorem extent_holds (side : Side variables) (profile : Clause) :
    (extent side).holds profile = true ↔
      ∃ branch ∈ side, ∀ lit ∈ branch.profile, lit ∈ profile := by
  simp only [extent, Formula.holds, eval_fromClauses, List.mem_map, List.contains_iff_mem]
  constructor
  · rintro ⟨clause, ⟨branch, member, rfl⟩, included⟩
    exact ⟨branch, member, included⟩
  · rintro ⟨branch, member, included⟩
    exact ⟨branch.profile, ⟨branch, member, rfl⟩, included⟩

theorem extent_full_iff (side : Side variables) :
    faceEqual (extent side) .top = true ↔ ∃ branch, fullBranch side = some branch := by
  constructor
  · intro eq
    have holds : (extent side).holds [] = true :=
      (faceEqual_iff _ _).mp eq [] (by simp [Consistent])
    obtain ⟨witness, member, included⟩ := (extent_holds side []).mp holds
    have empty : witness.profile = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun l hl => List.not_mem_nil (included l hl))
    cases search : fullBranch side with
    | some branch => exact ⟨branch, rfl⟩
    | none =>
      have missing := List.find?_eq_none.mp search witness member
      simp [empty] at missing
  · rintro ⟨branch, found⟩
    obtain ⟨member, empty⟩ := fullBranch_sound found
    apply (faceEqual_iff _ _).mpr
    intro profile _
    apply (extent_holds side _).mpr
    exact ⟨branch, member, by simp [empty]⟩

/-- An exterior-full choice evaluates to the correct upper side on every
    chart. In particular any two empty-profile entries agree globally. -/
theorem Valid.fullBranch_upper {cap : Term variables} {side : Side variables}
    (valid : Valid cap side) {chosen branch : Branch variables}
    (found : fullBranch side = some chosen) (member : branch ∈ side) :
    LocalConversion branch.mask (closeAt true chosen.line) (closeAt true branch.line) := by
  obtain ⟨inSide, empty⟩ := fullBranch_sound found
  apply local_restrict (wide := intersection chosen branch)
  · apply (faceImplies_iff _ _).mpr
    intro p _ hb
    simpa [intersection, Branch.mask, empty, clauseFormula, Formula.holds, Formula.eval] using hb
  · exact valid.endpoints_overlap inSide member true

def liftProfile (profile : Clause) : Clause :=
  profile.map fun literal => (literal.1.succ, literal.2)

theorem openMask_clause (profile : Clause) :
    openMask (clauseFormula profile) = clauseFormula (liftProfile profile) := by
  induction profile with
  | nil => rfl
  | cons literal rest ih =>
    rcases literal with ⟨name, value⟩
    change Formula.meet (dimensionImage outerImage (name, value)) (openMask (clauseFormula rest)) =
      Formula.meet (.atom (name.succ, value)) (clauseFormula (liftProfile rest))
    rw [ih]
    cases value <;> rfl

def Branch.prepare (branch : Branch variables) : Branch variables :=
  ⟨branch.profile, readback (normalize (onChart (liftProfile branch.profile) branch.line))⟩

def prepare (side : Side variables) : Side variables :=
  side.map Branch.prepare

theorem Branch.prepare_agrees (branch : Branch variables) :
    LocalConversion (openMask branch.mask) branch.line branch.prepare.line := by
  intro profile member _
  change profile ∈ (openMask (clauseFormula branch.profile)).clauses at member
  rw [openMask_clause, clauseFormula_clauses, List.mem_singleton] at member
  subst profile
  have eq := substitute_preserves_conversion (chart variables (liftProfile branch.profile))
    (normalize_sound (onChart (liftProfile branch.profile) branch.line))
  change Conversion (onChart (liftProfile branch.profile)
    (onChart (liftProfile branch.profile) branch.line))
    (onChart (liftProfile branch.profile) branch.prepare.line) at eq
  rw [onChart_idempotent] at eq
  exact eq

theorem Branch.prepare_end (branch : Branch variables) (i : Bool) :
    LocalConversion branch.mask (closeAt i branch.line) (closeAt i branch.prepare.line) :=
  close_local branch.prepare_agrees i

theorem localConversion_trans {mask : Formula} {a b c : Term variables}
    (left : LocalConversion mask a b) (right : LocalConversion mask b c) : LocalConversion mask a c :=
  fun p member valid => (left p member valid).trans (right p member valid)

theorem localConversion_symm {mask : Formula} {a b : Term variables}
    (equal : LocalConversion mask a b) : LocalConversion mask b a :=
  fun p member valid => (equal p member valid).symm

private theorem meet_implies_left (a b : Formula) : faceImplies (.meet a b) a = true := by
  apply (faceImplies_iff _ _).mpr
  intro profile _ both
  change (a.holds profile && b.holds profile) = true at both
  rw [Bool.and_eq_true] at both
  exact both.left

private theorem meet_implies_right (a b : Formula) : faceImplies (.meet a b) b = true := by
  apply (faceImplies_iff _ _).mpr
  intro profile _ both
  change (a.holds profile && b.holds profile) = true at both
  rw [Bool.and_eq_true] at both
  exact both.right

theorem Valid.prepare {cap : Term variables} {side : Side variables}
    (valid : Valid cap side) : Valid cap (prepare side) := by
  constructor
  · intro branch member
    obtain ⟨old, source, rfl⟩ := List.mem_map.mp member
    exact valid.profiles old source
  · intro branch member
    obtain ⟨old, source, rfl⟩ := List.mem_map.mp member
    exact localConversion_trans (valid.lower old source) (old.prepare_end false)
  · intro l lMem r rMem
    obtain ⟨left, leftMem, rfl⟩ := List.mem_map.mp lMem
    obtain ⟨right, rightMem, rfl⟩ := List.mem_map.mp rMem
    have leftEq := local_restrict (meet_implies_left (openMask left.mask) (openMask right.mask))
      left.prepare_agrees
    have rightEq := local_restrict (meet_implies_right (openMask left.mask) (openMask right.mask))
      right.prepare_agrees
    exact localConversion_trans (localConversion_symm leftEq) (localConversion_trans
      (valid.overlaps left leftMem right rightMem) rightEq)

theorem extent_prepare (side : Side variables) : extent (prepare side) = extent side := by
  simp [extent, prepare, List.map_map, Function.comp_def, Branch.prepare]

theorem prepare_map_succ (side : Side variables) :
    prepare (mapLines Term.succ side) = mapLines Term.succ (prepare side) := by
  induction side with
  | nil => rfl
  | cons branch tail ih =>
    have lineEq :
        readback (normalize (onChart (liftProfile branch.profile) (.succ branch.line))) =
          .succ (readback (normalize (onChart (liftProfile branch.profile) branch.line))) :=
      readback_succ _
    change (⟨branch.profile, _⟩ : Branch variables) :: prepare (mapLines Term.succ tail) =
      ⟨branch.profile, _⟩ :: mapLines Term.succ (prepare tail)
    rw [ih, lineEq]
    rfl

private theorem normal_succ_injective {a b : Normal variables} (eq : a.succ = b.succ) :
    a = b := by
  cases a <;> cases b <;> simp_all [Normal.succ]

theorem conversion_succ_injective {a b : Term variables}
    (eq : Conversion (.succ a) (.succ b)) : Conversion a b :=
  (conversion_iff a b).mpr (normal_succ_injective (normalize_equal eq))

theorem local_succ_injective {mask : Formula} {a b : Term variables}
    (equal : LocalConversion mask (.succ a) (.succ b)) : LocalConversion mask a b :=
  fun p member consistent => conversion_succ_injective (equal p member consistent)

/-- Successor stripping preserves compatibility of the cap with the
    lower end of each whole line and all open-line overlaps. -/
theorem Valid.predecessors {cap : Term variables} {side : Side variables}
    (valid : Valid (.succ cap) (mapLines Term.succ side)) : Valid cap side := by
  constructor
  · intro branch hb
    exact valid.profiles ⟨branch.profile, .succ branch.line⟩
      (List.mem_map.mpr ⟨branch, hb, rfl⟩)
  · intro branch hb
    exact local_succ_injective (valid.lower ⟨branch.profile, .succ branch.line⟩
      (List.mem_map.mpr ⟨branch, hb, rfl⟩))
  · intro left hl right hr
    exact local_succ_injective (valid.overlaps
      ⟨left.profile, .succ left.line⟩ (List.mem_map.mpr ⟨left, hl, rfl⟩)
      ⟨right.profile, .succ right.line⟩ (List.mem_map.mpr ⟨right, hr, rfl⟩))

private def isZero : Term variables → Bool
  | .zero => true
  | _ => false

private theorem isZero_iff (term : Term variables) : isZero term = true ↔ term = .zero := by
  cases term <;> simp [isZero]

def zeroOnly (side : Side variables) : Bool := side.all fun branch => isZero branch.line

theorem zeroOnly_iff (side : Side variables) :
    zeroOnly side = true ↔ ∀ branch ∈ side, branch.line = .zero := by
  simp only [zeroOnly, List.all_eq_true, isZero_iff]

private def Branch.predecessor (branch : Branch variables) : Option (Branch variables) :=
  match branch.line with
  | .succ t => some ⟨branch.profile, t⟩
  | _ => none

def predecessors : Side variables → Option (Side variables)
  | [] => some []
  | first :: tail => do
    let previous ← first.predecessor
    let remaining ← predecessors tail
    pure (previous :: remaining)

private theorem Branch.predecessor_sound {branch target : Branch variables}
    (observed : branch.predecessor = some target) :
    branch = ⟨target.profile, .succ target.line⟩ := by
  rcases branch with ⟨mask, line⟩
  cases line <;> simp [Branch.predecessor] at observed
  subst target
  rfl

theorem predecessors_sound {side earlier : Side variables}
    (observed : predecessors side = some earlier) : side = mapLines Term.succ earlier := by
  induction side generalizing earlier with
  | nil =>
    simp [predecessors] at observed
    subst earlier
    rfl
  | cons first tail ih =>
    cases firstState : first.predecessor <;> cases tailState : predecessors tail <;>
      simp [predecessors, firstState, tailState] at observed
    subst earlier
    change first :: tail = _ :: mapLines Term.succ _
    rw [Branch.predecessor_sound firstState, ih tailState]

theorem predecessors_map_succ (side : Side variables) :
    predecessors (mapLines Term.succ side) = some side := by
  induction side with
  | nil => rfl
  | cons branch tail ih =>
    have observation : Branch.predecessor ⟨branch.profile, .succ branch.line⟩ = some branch := by
      cases branch
      rfl
    change (do
      let previous ← Branch.predecessor ⟨branch.profile, .succ branch.line⟩
      let rest ← predecessors (mapLines Term.succ tail)
      pure (previous :: rest)) = some (branch :: tail)
    rw [observation, ih]
    rfl

theorem Valid.of_predecessors {cap : Term variables} {side earlier : Side variables}
    (valid : Valid (.succ cap) side) (observed : Sides.predecessors side = some earlier) :
    Valid cap earlier := by
  rw [predecessors_sound observed] at valid
  exact valid.predecessors

theorem predecessors_iff (side : Side variables) :
    (∃ earlier, predecessors side = some earlier) ↔
      ∀ branch ∈ side, ∃ body, branch.line = .succ body := by
  constructor
  · rintro ⟨earlier, observed⟩ branch member
    rw [predecessors_sound observed] at member
    obtain ⟨prior, _, rfl⟩ := List.mem_map.mp member
    exact ⟨prior.line, rfl⟩
  · induction side with
    | nil =>
      intro _
      exact ⟨[], rfl⟩
    | cons first tail ih =>
      intro supplied
      obtain ⟨body, line⟩ := supplied first (List.mem_cons_self)
      obtain ⟨rest, found⟩ := ih (fun b hb => supplied b (List.mem_cons_of_mem _ hb))
      have chosen : first.predecessor = some ⟨first.profile, body⟩ := by
        simp [Branch.predecessor, line]
      exact ⟨⟨first.profile, body⟩ :: rest, by simp [predecessors, chosen, found]⟩

/-- The zero guard tests the whole prepared line at its chart, not the
    two specialized endpoints. -/
theorem prepared_zero_iff (side : Side variables) :
    zeroOnly (prepare side) = true ↔ ∀ branch ∈ side,
      Conversion (onChart (liftProfile branch.profile) branch.line) .zero := by
  constructor
  · intro accepted branch hb
    have preparedZero := (zeroOnly_iff _).mp accepted branch.prepare
      (List.mem_map.mpr ⟨branch, hb, rfl⟩)
    have sound := normalize_sound (onChart (liftProfile branch.profile) branch.line)
    change Conversion _ branch.prepare.line at sound
    rw [preparedZero] at sound
    exact sound
  · intro check
    apply (zeroOnly_iff _).mpr
    intro candidate inPrepared
    obtain ⟨origin, member, rfl⟩ := List.mem_map.mp inPrepared
    change readback (normalize (onChart (liftProfile origin.profile) origin.line)) = .zero
    rw [normalize_equal (check origin member)]
    rfl

/-- Predecessor extraction succeeds exactly when every scoped line has
    a successor in the generic composition dimension. -/
theorem prepared_successors_iff (side : Side variables) :
    (∃ earlier, predecessors (prepare side) = some earlier) ↔
    ∀ branch ∈ side, ∃ body,
      Conversion (onChart (liftProfile branch.profile) branch.line) (.succ body) := by
  rw [predecessors_iff]
  constructor
  · intro tests branch hb
    obtain ⟨body, line⟩ := tests branch.prepare (List.mem_map.mpr ⟨branch, hb, rfl⟩)
    refine ⟨body, ?_⟩
    have sound := normalize_sound (onChart (liftProfile branch.profile) branch.line)
    change Conversion _ branch.prepare.line at sound
    rw [line] at sound
    exact sound
  · intro tests branch hb
    obtain ⟨origin, member, rfl⟩ := List.mem_map.mp hb
    obtain ⟨body, eq⟩ := tests origin member
    refine ⟨readback (normalize body), ?_⟩
    change readback (normalize (onChart (liftProfile origin.profile) origin.line)) = _
    rw [normalize_equal eq]
    exact readback_succ _

/-- A mixed substitution in the outer context leaves the fresh line name
    fixed and weakens its term replacements into the line context. -/
def liftDimensions (image : Nat → Formula) : Nat → Formula
  | 0 => identityImage 0
  | name + 1 => openMask (image name)

def liftThrough (sub : MixedSubstitution source target) : MixedSubstitution source target :=
  ⟨liftDimensions sub.dimension, fun x => openOuter (sub.value x)⟩

theorem closeAt_lift (i : Bool) (sub : MixedSubstitution source target) (line : Term source) :
    closeAt i (substitute (liftThrough sub) line) = substitute sub (closeAt i line) := by
  unfold closeAt
  rw [substitute_composition, substitute_composition]
  apply substitute_congr
  · intro name valuation
    have imageEq : composeImage (liftDimensions sub.dimension) (endpointImage i) name =
        composeImage (endpointImage i) sub.dimension name := by
      cases name with
      | zero => cases i <;> rfl
      | succ name => exact open_close_mask i (sub.dimension name)
    exact congrArg (fun image => image.eval valuation) imageEq
  · intro x
    exact close_open_outer i (sub.value x)

theorem openMask_substitution (mask : Formula) (image : Nat → Formula) :
    (openMask mask).subst (dimensionImage (liftDimensions image)) =
      openMask (mask.subst (dimensionImage image)) := by
  unfold openMask
  simp only [subst_subst, dimensionImage_comp]
  rfl

theorem openOuter_substitution (sub : MixedSubstitution source target) (term : Term source) :
    substitute (liftThrough sub) (openOuter term) = openOuter (substitute sub term) := by
  unfold openOuter
  rw [substitute_composition, substitute_composition]
  apply substitute_congr
  · intro name valuation
    rfl
  · intro x
    rfl

theorem substitute_lift_comp (first : MixedSubstitution source middle)
    (second : MixedSubstitution middle target) (line : Term source) :
    substitute (liftThrough second) (substitute (liftThrough first) line) =
      substitute (liftThrough (first.thenDo second)) line := by
  rw [substitute_composition]
  apply substitute_congr
  · intro name valuation
    cases name with
    | zero => rfl
    | succ name =>
      change ((openMask (first.dimension name)).subst
          (dimensionImage (liftDimensions second.dimension))).eval valuation =
        (openMask ((first.dimension name).subst (dimensionImage second.dimension))).eval valuation
      rw [openMask_substitution]
  · intro x
    exact openOuter_substitution second (first.value x)

private theorem implies_refl (mask : Formula) : faceImplies mask mask = true :=
  (faceImplies_iff mask mask).mpr (fun _ _ h => h)

theorem clause_implies (mask : Formula) {profile : Clause} (occurs : profile ∈ mask.clauses) :
    faceImplies (clauseFormula profile) mask = true := by
  apply (faceImplies_iff _ _).mpr
  intro target _ holds
  exact (holds_iff_clause mask target).mpr ⟨profile, occurs, fun l h =>
    List.contains_iff_mem.mp ((eval_clauseFormula target.contains profile).mp holds l h)⟩

private theorem subsumes_intersection {left right a b : Formula}
    (leftImplies : faceImplies left a = true) (rightImplies : faceImplies right b = true) :
    faceImplies (.meet left right) (.meet a b) = true := by
  apply (faceImplies_iff _ _).mpr
  intro profile consistent both
  change (left.holds profile && right.holds profile) = true at both
  rw [Bool.and_eq_true] at both
  change (a.holds profile && b.holds profile) = true
  rw [Bool.and_eq_true]
  exact ⟨(faceImplies_iff _ _).mp leftImplies profile consistent both.left,
    (faceImplies_iff _ _).mp rightImplies profile consistent both.right⟩

theorem openMask_mono {a b : Formula} (included : faceImplies a b = true) :
    faceImplies (openMask a) (openMask b) = true :=
  faceImplies_subst outerImage included

def Branch.imageMask (sub : MixedSubstitution source target)
    (branch : Branch source) : Formula :=
  branch.mask.subst (dimensionImage sub.dimension)

def Branch.reindex (sub : MixedSubstitution source target) (branch : Branch source) : Side target :=
  ((branch.imageMask sub).clauses.filter consistentB).map fun profile =>
    ⟨profile, substitute (liftThrough sub) branch.line⟩

def reindex (sub : MixedSubstitution source target) (side : Side source) : Side target :=
  side.flatMap (Branch.reindex sub)

theorem reindex_entry {sub : MixedSubstitution source target} {side : Side source}
    {branch : Branch target} (inNew : branch ∈ reindex sub side) :
    ∃ old ∈ side, ∃ profile ∈ (old.imageMask sub).clauses, Consistent profile ∧
      branch = ⟨profile, substitute (liftThrough sub) old.line⟩ := by
  obtain ⟨old, member, inReindexed⟩ := List.mem_flatMap.mp inNew
  obtain ⟨profile, inFiltered, rfl⟩ := List.mem_map.mp inReindexed
  obtain ⟨inClauses, consistent⟩ := List.mem_filter.mp inFiltered
  exact ⟨old, member, profile, inClauses, (consistentB_iff _).mp consistent, rfl⟩

theorem reindex_map_succ (sub : MixedSubstitution source target) (side : Side source) :
    reindex sub (mapLines Term.succ side) = mapLines Term.succ (reindex sub side) := by
  induction side with
  | nil => rfl
  | cons branch rest ih =>
    change Branch.reindex sub ⟨branch.profile, .succ branch.line⟩ ++
      reindex sub (mapLines Term.succ rest) =
        mapLines Term.succ (Branch.reindex sub branch ++ reindex sub rest)
    rw [ih]
    simp only [mapLines, List.map_append, Branch.reindex, Branch.imageMask, Branch.mask, List.map_map]
    rfl

theorem reindex_full_entry (sub : MixedSubstitution source target) {side : Side source}
    {branch : Branch source} (member : branch ∈ side) (full : branch.profile = []) :
    (⟨[], substitute (liftThrough sub) branch.line⟩ : Branch target) ∈ reindex sub side := by
  apply List.mem_flatMap.mpr
  refine ⟨branch, member, List.mem_map.mpr ⟨[], ?_, rfl⟩⟩
  simp [Branch.imageMask, Branch.mask, full, clauseFormula, Formula.subst, Formula.clauses, consistentB]

theorem reindex_identity (side : Side variables)
    (profiles : ∀ branch ∈ side, Consistent branch.profile) :
    reindex (MixedSubstitution.identity variables) side = side := by
  have identityLine (line : Term variables) :
      substitute (liftThrough (MixedSubstitution.identity variables)) line = line := by
    calc
      substitute (liftThrough (MixedSubstitution.identity variables)) line =
          substitute (MixedSubstitution.identity variables) line := by
        apply substitute_congr
        · intro name valuation
          cases name <;> rfl
        · intro x
          rfl
      _ = line := substitute_identity line
  induction side with
  | nil => rfl
  | cons branch rest ih =>
    have consistent := (consistentB_iff branch.profile).mpr (profiles branch List.mem_cons_self)
    change Branch.reindex (MixedSubstitution.identity variables) branch ++
      reindex (MixedSubstitution.identity variables) rest = branch :: rest
    rw [ih (fun b member => profiles b (List.mem_cons_of_mem _ member))]
    simp only [Branch.reindex, Branch.imageMask, Branch.mask, MixedSubstitution.identity,
      subst_identityImage, clauseFormula_clauses, List.filter_cons, consistent,
      ite_true, List.filter_nil, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
    have lineEq := identityLine branch.line
    change substitute (liftThrough ⟨identityImage, Term.var⟩) branch.line = branch.line at lineEq
    rw [lineEq]

theorem reindex_consistent (sub : MixedSubstitution source target) (side : Side source) :
    ∀ branch ∈ reindex sub side, Consistent branch.profile := by
  intro branch member
  obtain ⟨_, _, _, _, consistent, rfl⟩ := reindex_entry member
  exact consistent

theorem reindex_overlaps (sub : MixedSubstitution source target) {side : Side source}
    (overlaps : Overlaps side) : Overlaps (reindex sub side) := by
  intro left leftMem right rightMem
  obtain ⟨oldLeft, inLeft, p, pInside, _, rfl⟩ := reindex_entry leftMem
  obtain ⟨oldRight, inRight, q, qInside, _, rfl⟩ := reindex_entry rightMem
  have whole := local_substitute (liftThrough sub)
    (newMask := (openMask (intersection oldLeft oldRight)).subst
      (dimensionImage (liftDimensions sub.dimension))) (implies_refl _) (overlaps oldLeft inLeft oldRight inRight)
  rw [openMask_substitution] at whole
  exact local_restrict (openMask_mono (subsumes_intersection
    (clause_implies (oldLeft.imageMask sub) pInside)
    (clause_implies (oldRight.imageMask sub) qInside))) whole

theorem Valid.reindex {sub : MixedSubstitution source target} {cap : Term source} {side : Side source}
    (valid : Valid cap side) : Valid (substitute sub cap) (Sides.reindex sub side) := by
  refine ⟨reindex_consistent sub side, ?_, reindex_overlaps sub valid.overlaps⟩
  intro branch member
  obtain ⟨old, inSide, profile, contained, _, rfl⟩ := reindex_entry member
  have whole := local_substitute sub (oldMask := old.mask) (newMask := old.imageMask sub)
    (implies_refl _) (valid.lower old inSide)
  rw [← closeAt_lift] at whole
  exact local_restrict (clause_implies (old.imageMask sub) contained) whole

private theorem extent_subst_holds (sub : MixedSubstitution source target) (side : Side source)
    (profile : Clause) :
    ((extent side).subst (dimensionImage sub.dimension)).holds profile = true ↔
      ∃ branch ∈ side, (branch.imageMask sub).holds profile = true := by
  induction side with
  | nil => simp [extent, fromClauses, Formula.holds, Formula.subst, Formula.eval]
  | cons branch tail ih =>
    change ((branch.imageMask sub).holds profile ||
      ((extent tail).subst (dimensionImage sub.dimension)).holds profile) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (here | ⟨other, member, there⟩)
      · exact ⟨branch, List.mem_cons_self, here⟩
      · exact ⟨other, List.mem_cons_of_mem _ member, there⟩
    · rintro ⟨other, member, there⟩
      rcases List.mem_cons.mp member with equal | later
      · subst other
        exact .inl there
      · exact .inr ⟨other, later, there⟩

/-- Expanding a reindexed branch into its DNF clauses and discarding
    contradictory clauses preserves its exterior face. -/
theorem extent_reindex (sub : MixedSubstitution source target) (side : Side source) :
    faceEqual (extent (reindex sub side)) ((extent side).subst (dimensionImage sub.dimension)) =
      true := by
  apply (faceEqual_iff _ _).mpr
  intro profile consistent
  have same :
      (extent (reindex sub side)).holds profile = true ↔
        ((extent side).subst (dimensionImage sub.dimension)).holds profile = true := by
    rw [extent_holds, extent_subst_holds]
    constructor
    · rintro ⟨branch, member, restricted⟩
      obtain ⟨old, inSide, clause, inClauses, _, rfl⟩ := reindex_entry member
      exact ⟨old, inSide, (holds_iff_clause _ _).mpr ⟨clause, inClauses, restricted⟩⟩
    · rintro ⟨branch, member, holds⟩
      obtain ⟨clause, inClauses, below⟩ := (holds_iff_clause _ _).mp holds
      have clauseConsistent : Consistent clause :=
        fun lit hl opposite => consistent lit (below lit hl) (below _ opposite)
      refine ⟨⟨clause, substitute (liftThrough sub) branch.line⟩, ?_, below⟩
      apply List.mem_flatMap.mpr
      refine ⟨branch, member, List.mem_map.mpr ⟨clause, ?_, rfl⟩⟩
      exact List.mem_filter.mpr ⟨inClauses, (consistentB_iff _).mpr clauseConsistent⟩
  cases left : (extent (reindex sub side)).holds profile <;>
    cases right : ((extent side).subst (dimensionImage sub.dimension)).holds profile <;>
    simp_all

/-- Two chart presentations of a side have the same extent and agree as
    open lines on every cross-intersection. Their lists need not match. -/
structure CoverEq (left right : Side variables) : Prop where
  face : faceEqual (extent left) (extent right) = true
  lines : ∀ a ∈ left, ∀ b ∈ right, LocalConversion (openMask (intersection a b)) a.line b.line

def checkCoverEq (left right : Side variables) : Bool :=
  faceEqual (extent left) (extent right) &&
    left.all (fun a => right.all (fun b => checkLocal (openMask (intersection a b)) a.line b.line))

theorem checkCoverEq_iff (left right : Side variables) :
    checkCoverEq left right = true ↔ CoverEq left right := by
  simp only [checkCoverEq, Bool.and_eq_true, List.all_eq_true, checkLocal_iff]
  exact ⟨fun h => ⟨h.left, h.right⟩, fun h => ⟨h.face, h.lines⟩⟩

theorem CoverEq.refl {cap : Term variables} {side : Side variables} (valid : Valid cap side) :
    CoverEq side side :=
  ⟨(faceEqual_iff _ _).mpr (fun _ _ => rfl), valid.overlaps⟩

theorem CoverEq.symm {left right : Side variables} (equal : CoverEq left right) :
    CoverEq right left := by
  refine ⟨(faceEqual_iff _ _).mpr (fun p valid => ((faceEqual_iff _ _).mp equal.face p valid).symm), ?_⟩
  intro b hb a ha
  apply local_restrict (wide := openMask (intersection a b))
  · apply openMask_mono
    apply (faceImplies_iff _ _).mpr
    intro p _ inside
    change (b.mask.holds p && a.mask.holds p) = true at inside
    change (a.mask.holds p && b.mask.holds p) = true
    simpa only [Bool.and_comm] using inside
  · exact localConversion_symm (equal.lines a ha b hb)

private theorem open_extent_holds (side : Side variables) (profile : Clause) :
    (openMask (extent side)).holds profile = true ↔
      ∃ branch ∈ side, (openMask branch.mask).holds profile = true :=
  extent_subst_holds ⟨outerImage, Term.var⟩ side profile

theorem CoverEq.trans {left middle right : Side variables}
    (first : CoverEq left middle) (second : CoverEq middle right) : CoverEq left right := by
  constructor
  · apply (faceEqual_iff _ _).mpr
    intro p hp
    exact ((faceEqual_iff _ _).mp first.face p hp).trans ((faceEqual_iff _ _).mp second.face p hp)
  · intro a ha c hc p chartMember valid
    have inside : (openMask (intersection a c)).holds p = true :=
      (holds_iff_clause _ _).mpr ⟨p, chartMember, fun _ member => member⟩
    change ((openMask a.mask).holds p && (openMask c.mask).holds p) = true at inside
    rw [Bool.and_eq_true] at inside
    have covered : (openMask (extent left)).holds p = true :=
      (open_extent_holds _ _).mpr ⟨a, ha, inside.1⟩
    have sameMask := (faceEqual_iff _ _).mp (faceEqual_subst outerImage first.face) p valid
    obtain ⟨b, hb, insideB⟩ := (open_extent_holds middle p).mp (sameMask.symm.trans covered)
    have overlapAB : (openMask (intersection a b)).holds p = true := by
      change ((openMask a.mask).holds p && (openMask b.mask).holds p) = true
      rw [Bool.and_eq_true]
      exact ⟨inside.1, insideB⟩
    have overlapBC : (openMask (intersection b c)).holds p = true := by
      change ((openMask b.mask).holds p && (openMask c.mask).holds p) = true
      rw [Bool.and_eq_true]
      exact ⟨insideB, inside.2⟩
    exact .trans (local_at_profile (first.lines a ha b hb) valid overlapAB)
      (local_at_profile (second.lines b hb c hc) valid overlapBC)

theorem CoverEq.reindex {left right : Side source}
    (equal : CoverEq left right) (sub : MixedSubstitution source target) :
    CoverEq (Sides.reindex sub left) (Sides.reindex sub right) := by
  constructor
  · apply (faceEqual_iff _ _).mpr
    intro p hp
    exact ((faceEqual_iff _ _).mp (extent_reindex sub left) p hp).trans
      (((faceEqual_iff _ _).mp (faceEqual_subst sub.dimension equal.face) p hp).trans
        ((faceEqual_iff _ _).mp (extent_reindex sub right) p hp).symm)
  · intro a ha b hb
    obtain ⟨oldA, inA, ap, apInside, _, rfl⟩ := reindex_entry ha
    obtain ⟨oldB, inB, bp, bpInside, _, rfl⟩ := reindex_entry hb
    have whole := local_substitute (liftThrough sub)
      (newMask := (openMask (intersection oldA oldB)).subst
        (dimensionImage (liftDimensions sub.dimension)))
      (implies_refl _) (equal.lines oldA inA oldB inB)
    rw [openMask_substitution] at whole
    exact local_restrict (openMask_mono (subsumes_intersection
      (clause_implies (oldA.imageMask sub) apInside)
      (clause_implies (oldB.imageMask sub) bpInside))) whole

private theorem mask_subst_comp (mask : Formula) (first second : Nat → Formula) :
    (mask.subst (dimensionImage first)).subst (dimensionImage second) =
      mask.subst (dimensionImage (composeImage first second)) := by
  rw [subst_subst]
  congr 1
  funext literal
  exact dimensionImage_comp first second literal

private theorem implies_trans {a b c : Formula}
    (left : faceImplies a b = true) (right : faceImplies b c = true) :
    faceImplies a c = true := by
  apply (faceImplies_iff _ _).mpr
  intro profile valid holds
  exact (faceImplies_iff _ _).mp right profile valid
    ((faceImplies_iff _ _).mp left profile valid holds)

/-- The second subdivision can replace a chart by several charts, or
    duplicate a chart. Its coverage and its open side values agree with
    the direct subdivision. -/
theorem reindex_comp_cover_of_overlaps {side : Side source} (overlaps : Overlaps side)
    (first : MixedSubstitution source middle) (second : MixedSubstitution middle target) :
    CoverEq (reindex second (reindex first side)) (reindex (first.thenDo second) side) := by
  let merged := first.thenDo second
  constructor
  · apply (faceEqual_iff _ _).mpr
    intro p hp
    have middle := faceEqual_subst second.dimension (extent_reindex first side)
    rw [mask_subst_comp] at middle
    exact ((faceEqual_iff _ _).mp (extent_reindex second (reindex first side)) p hp).trans
      (((faceEqual_iff _ _).mp middle p hp).trans
        ((faceEqual_iff _ _).mp (extent_reindex merged side) p hp).symm)
  · intro a ha b hb
    obtain ⟨intermediate, inIntermediate, ap, apInside, _, rfl⟩ := reindex_entry ha
    obtain ⟨oldA, inA, ip, ipInside, _, rfl⟩ := reindex_entry inIntermediate
    obtain ⟨oldB, inB, bp, bpInside, _, rfl⟩ := reindex_entry hb
    have firstStage := clause_implies (oldA.imageMask first) ipInside
    have projected := faceImplies_subst second.dimension firstStage
    unfold Branch.imageMask at projected
    rw [mask_subst_comp] at projected
    have leftIncluded : faceImplies (clauseFormula ap) (oldA.imageMask merged) = true :=
      implies_trans (clause_implies _ apInside) projected
    have rightIncluded : faceImplies (clauseFormula bp) (oldB.imageMask merged) = true :=
      clause_implies _ bpInside
    have whole := local_substitute (liftThrough merged)
      (newMask := (openMask (intersection oldA oldB)).subst
        (dimensionImage (liftDimensions merged.dimension)))
      (implies_refl _) (overlaps oldA inA oldB inB)
    rw [openMask_substitution] at whole
    change LocalConversion _ (substitute (liftThrough second) (substitute (liftThrough first) oldA.line))
      (substitute (liftThrough merged) oldB.line)
    rw [substitute_lift_comp]
    exact local_restrict (openMask_mono (subsumes_intersection leftIncluded rightIncluded)) whole

theorem reindex_comp_cover {cap : Term source} {side : Side source} (valid : Valid cap side)
    (first : MixedSubstitution source middle) (second : MixedSubstitution middle target) :
    CoverEq (reindex second (reindex first side)) (reindex (first.thenDo second) side) :=
  reindex_comp_cover_of_overlaps valid.overlaps first second

section Examples

private def sampleVar : Term 1 := .var 0

-- The box is blocked unless both the composition dimension and an outer
-- dimension are upper. Closing the bound dimension leaves the outer test.
private def twoDimensionLine : Term 1 :=
  .box (Face.ofFormula (.meet (.atom (0, true)) (.atom (1, true)))) sampleVar

example : check (closeAt false twoDimensionLine) [⟨[], twoDimensionLine⟩] = true := by
  decide

example : normalize (onChart [(0, true)] (closeAt true twoDimensionLine)) = .neutral 0 0 [] := by
  decide

example : ¬Conversion (onChart [(0, true)] (closeAt false twoDimensionLine))
    (onChart [(0, true)] (closeAt true twoDimensionLine)) := by
  decide

example : ¬Conversion (onChart [(0, false)] (closeAt true twoDimensionLine))
    (onChart [(0, true)] (closeAt true twoDimensionLine)) := by
  decide

private def boundaryLine : Term 1 :=
  .box (Face.ofFormula (.join (.atom (0, false)) (.atom (0, true)))) sampleVar

-- These two full side entries have equal endpoints but fail their
-- overlap check in the open composition dimension.
example (i : Bool) : Conversion (closeAt i boundaryLine) sampleVar := by
  cases i <;> decide

example : check sampleVar [⟨[], sampleVar⟩, ⟨[], boundaryLine⟩] = false := by
  decide

end Examples

end Sides
end NatCubical
