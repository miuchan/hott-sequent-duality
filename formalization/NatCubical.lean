import CCHMGeometry
import ReadyCuts

namespace CCHMGeometry

def faceSetoid : Setoid Formula where
  r a b := faceEqual a b = true
  iseqv := by
    constructor
    · intro a
      exact (faceEqual_iff a a).mpr (fun _ _ => rfl)
    · intro a b h
      exact (faceEqual_iff b a).mpr (fun p hp => ((faceEqual_iff a b).mp h p hp).symm)
    · intro a b c first second
      exact (faceEqual_iff a c).mpr (fun p hp =>
        ((faceEqual_iff a b).mp first p hp).trans ((faceEqual_iff b c).mp second p hp))

instance (left right : Formula) : Decidable (@Setoid.r Formula faceSetoid left right) :=
  inferInstanceAs (Decidable (faceEqual left right = true))

/-- A face is stored as a formula, with equality decided by the verified
    lattice test. Quotient elimination keeps the tests executable. -/
abbrev Face := Quotient faceSetoid

def Face.ofFormula (formula : Formula) : Face :=
  Quotient.mk faceSetoid formula

theorem Face.ofFormula_eq_iff (left right : Formula) :
    Face.ofFormula left = Face.ofFormula right ↔ faceEqual left right = true :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := faceSetoid) h⟩

def Face.full : Face :=
  Face.ofFormula .top

def Face.reindex (image : Nat → Formula) (face : Face) : Face :=
  Quotient.liftOn face
    (fun formula => Face.ofFormula (formula.subst (dimensionImage image)))
    (fun _ _ equal => Quotient.sound (faceEqual_subst image equal))

@[simp] theorem Face.reindex_full (image : Nat → Formula) :
    Face.full.reindex image = Face.full := rfl

def identityImage (name : Nat) : Formula :=
  .atom (name, true)

def composeImage (first second : Nat → Formula) (name : Nat) : Formula :=
  (first name).subst (dimensionImage second)

@[simp] theorem subst_identityImage (formula : Formula) :
    formula.subst (dimensionImage identityImage) = formula := by
  have identity_map (l : Literal) : dimensionImage identityImage l = .atom l := by
    rcases l with ⟨name, value⟩
    cases value <;> rfl
  induction formula <;> simp [Formula.subst, *]

@[simp] theorem Face.reindex_id (face : Face) : face.reindex identityImage = face := by
  induction face using Quotient.ind with
  | _ formula =>
    change Face.ofFormula (formula.subst (dimensionImage identityImage)) = Face.ofFormula formula
    rw [subst_identityImage]

theorem Face.reindex_comp (face : Face) (first second : Nat → Formula) :
    (face.reindex first).reindex second = face.reindex (composeImage first second) := by
  induction face using Quotient.ind with
  | _ formula =>
    change Face.ofFormula ((formula.subst (dimensionImage first)).subst (dimensionImage second)) =
      Face.ofFormula (formula.subst (dimensionImage (composeImage first second)))
    rw [subst_subst]
    apply congrArg Face.ofFormula
    congr 1
    funext l
    exact dimensionImage_comp first second l

theorem Face.reindex_congr (face : Face) {first second : Nat → Formula}
    (equal : ∀ name valuation, (first name).eval valuation = (second name).eval valuation) :
    face.reindex first = face.reindex second := by
  induction face using Quotient.ind with
  | _ formula =>
    apply Quotient.sound (s := faceSetoid)
    apply (faceEqual_iff _ _).mpr
    intro profile _
    simp only [Formula.holds, eval_subst]
    congr 1
    funext literal
    rcases literal with ⟨name, value⟩
    cases value
    · change (first name).neg.eval profile.contains = (second name).neg.eval profile.contains
      simp only [eval_neg, equal]
    · exact equal name profile.contains

def profileImage (profile : Clause) (name : Nat) : Formula :=
  if profile.contains (name, true) then .top
  else if profile.contains (name, false) then .bottom
  else identityImage name

theorem profile_subst (profile : Clause) (valid : Consistent profile) (formula : Formula) :
    formula.subst (dimensionImage (profileImage profile)) = specialize profile formula := by
  simp only [specialize]
  congr 1
  funext literal
  rcases literal with ⟨name, sign⟩
  cases positive : profile.contains (name, true) <;> cases negative : profile.contains (name, false)
  · cases sign <;> simp only [dimensionImage, profileImage, opposite, endpoint,
      positive, negative, ite_true, ite_false, Bool.false_eq_true, Bool.not_false, Bool.not_true] <;> rfl
  · cases sign <;> simp only [dimensionImage, profileImage, opposite, endpoint,
      positive, negative, ite_true, ite_false, Bool.false_eq_true, Bool.not_false, Bool.not_true] <;> rfl
  · cases sign <;> simp only [dimensionImage, profileImage, opposite, endpoint,
      positive, negative, ite_true, ite_false, Bool.false_eq_true, Bool.not_false, Bool.not_true] <;> rfl
  · exact (valid (name, true) (List.contains_iff_mem.mp positive) (List.contains_iff_mem.mp negative)).elim

end CCHMGeometry

namespace NatCubical

open CCHMGeometry

/-- Open Nat expressions with any finite set of outer dimensions. A box's
    side is the restriction of its cap, constant along the composition line. -/
inductive Term (variables : Nat) where
  | zero
  | var (name : Fin variables)
  | succ (argument : Term variables)
  | box (extent : Face) (cap : Term variables)

/-- Congruence generated by the full-face, zero and successor equations
    in the cap-derived presentation. Face equality is in the type Face. -/
inductive Conversion : Term n → Term n → Prop
  | refl (t) : Conversion t t
  | symm : Conversion s t → Conversion t s
  | trans : Conversion r s → Conversion s t → Conversion r t
  | succ : Conversion s t → Conversion (.succ s) (.succ t)
  | box (extent) : Conversion s t → Conversion (.box extent s) (.box extent t)
  | full (cap) : Conversion (.box Face.full cap) cap
  | zero (extent) : Conversion (.box extent .zero) .zero
  | successor (extent) (cap) :
      Conversion (.box extent (.succ cap)) (.succ (.box extent cap))

abbrev Guard := { extent : Face // extent ≠ Face.full }

/-- The normal form is a numeral or a variable with an outer-first spine of
    blocked boxes under a finite number of successors. -/
inductive Normal (variables : Nat) where
  | numeral (value : Nat)
  | neutral (successors : Nat) (name : Fin variables) (boxes : List Guard)
  deriving DecidableEq

def Normal.succ : Normal variables → Normal variables
  | .numeral n => .numeral (n + 1)
  | .neutral k x boxes => .neutral (k + 1) x boxes

def Normal.box (extent : Face) : Normal variables → Normal variables
  | .numeral n => .numeral n
  | .neutral k x boxes =>
    if full : extent = Face.full then .neutral k x boxes
    else .neutral k x (⟨extent, full⟩ :: boxes)

@[simp] theorem Normal.box_full (normal : Normal variables) :
    normal.box Face.full = normal := by
  cases normal <;> simp [Normal.box]

theorem Normal.box_succ (extent : Face) (normal : Normal variables) :
    (normal.succ).box extent = (normal.box extent).succ := by
  cases normal <;> by_cases full : extent = Face.full <;> simp [Normal.box, Normal.succ, full]

def normalize : Term variables → Normal variables
  | .zero => .numeral 0
  | .var x => .neutral 0 x []
  | .succ t => (normalize t).succ
  | .box extent t => (normalize t).box extent

def iterateSucc (t : Term variables) : Nat → Term variables
  | 0 => t
  | k + 1 => .succ (iterateSucc t k)

def readSpine (x : Fin variables) : List Guard → Term variables
  | [] => .var x
  | guard :: rest => .box guard.val (readSpine x rest)

def readback : Normal variables → Term variables
  | .numeral n => iterateSucc .zero n
  | .neutral k x boxes => iterateSucc (readSpine x boxes) k

@[simp] theorem readback_succ (normal : Normal variables) :
    readback normal.succ = .succ (readback normal) := by
  cases normal <;> rfl

theorem box_iterateSucc (extent : Face) (t : Term variables) (k : Nat) :
    Conversion (.box extent (iterateSucc t k)) (iterateSucc (.box extent t) k) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    exact .trans (.successor extent (iterateSucc t k)) (.succ ih)

theorem readback_box (extent : Face) (normal : Normal variables) :
    Conversion (.box extent (readback normal)) (readback (normal.box extent)) := by
  cases normal with
  | numeral k =>
    refine .trans (box_iterateSucc extent .zero k) ?_
    induction k with
    | zero => exact .zero extent
    | succ k ih => exact .succ ih
  | neutral k x boxes =>
    by_cases full : extent = Face.full
    · subst extent
      rw [Normal.box_full]
      exact .full _
    · simpa only [Normal.box, full, dite_false, readback, readSpine] using
        box_iterateSucc extent (readSpine x boxes) k

theorem normalize_sound (term : Term variables) :
    Conversion term (readback (normalize term)) := by
  induction term with
  | zero => exact .refl _
  | var _ => exact .refl _
  | succ t ih => simpa only [normalize, readback_succ] using Conversion.succ ih
  | box extent t ih => exact .trans (.box extent ih) (readback_box extent (normalize t))

theorem normalize_equal (conv : Conversion s t) : normalize s = normalize t := by
  induction conv with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second
  | succ _ ih => exact congrArg Normal.succ ih
  | box extent _ ih => exact congrArg (Normal.box extent) ih
  | full cap => exact Normal.box_full (normalize cap)
  | zero _ => rfl
  | successor extent cap => exact Normal.box_succ extent (normalize cap)

theorem conversion_iff (s t : Term variables) : Conversion s t ↔ normalize s = normalize t := by
  refine ⟨normalize_equal, ?_⟩
  intro equal
  have left := normalize_sound s
  rw [equal] at left
  exact .trans left (.symm (normalize_sound t))

instance (s t : Term variables) : Decidable (Conversion s t) :=
  decidable_of_iff (normalize s = normalize t) (conversion_iff s t).symm

theorem normalize_spine (x : Fin variables) (boxes : List Guard) :
    normalize (readSpine x boxes) = .neutral 0 x boxes := by
  induction boxes with
  | nil => rfl
  | cons guard boxes ih =>
    change (normalize (readSpine x boxes)).box guard.val = _
    rw [ih]
    simp only [Normal.box, guard.property, dite_false, Subtype.eta]

theorem normalize_iterateSucc (term : Term variables) (k : Nat) :
    normalize (iterateSucc term k) =
      match normalize term with
      | .numeral n => .numeral (n + k)
      | .neutral j x boxes => .neutral (j + k) x boxes := by
  induction k with
  | zero =>
    simp only [iterateSucc]
    cases normalize term <;> rfl
  | succ k ih =>
    rw [iterateSucc, normalize, ih]
    cases normalize term <;> rfl

@[simp] theorem replay (normal : Normal variables) : normalize (readback normal) = normal := by
  cases normal with
  | numeral n =>
    change normalize (iterateSucc .zero n) = _
    rw [normalize_iterateSucc]
    simp [normalize]
  | neutral k x boxes =>
    change normalize (iterateSucc (readSpine x boxes) k) = _
    rw [normalize_iterateSucc, normalize_spine]
    simp

structure MixedSubstitution (source target : Nat) where
  dimension : Nat → Formula
  value : Fin source → Term target

def substitute (sub : MixedSubstitution source target) : Term source → Term target
  | .zero => .zero
  | .var x => sub.value x
  | .succ t => .succ (substitute sub t)
  | .box extent t => .box (extent.reindex sub.dimension) (substitute sub t)

def MixedSubstitution.identity (variables : Nat) : MixedSubstitution variables variables :=
  ⟨identityImage, Term.var⟩

def MixedSubstitution.thenDo (first : MixedSubstitution source middle)
    (second : MixedSubstitution middle target) : MixedSubstitution source target :=
  ⟨composeImage first.dimension second.dimension, fun x => substitute second (first.value x)⟩

theorem substitute_identity (term : Term variables) :
    substitute (MixedSubstitution.identity variables) term = term := by
  induction term with
  | zero => rfl
  | var _ => rfl
  | succ t ih => simp only [substitute, ih]
  | box extent t ih =>
    change Term.box (extent.reindex identityImage) (substitute (MixedSubstitution.identity variables) t) =
      Term.box extent t
    rw [Face.reindex_id, ih]

theorem substitute_composition (first : MixedSubstitution source middle)
    (second : MixedSubstitution middle target) (term : Term source) :
    substitute second (substitute first term) = substitute (first.thenDo second) term := by
  induction term <;> simp [substitute, MixedSubstitution.thenDo, Face.reindex_comp, *]

theorem substitute_preserves_conversion (sub : MixedSubstitution source target)
    (conv : Conversion t u) : Conversion (substitute sub t) (substitute sub u) := by
  induction conv with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ first second => exact .trans first second
  | succ _ ih => exact .succ ih
  | box _ _ ih => exact .box _ ih
  | full _ => simpa only [substitute, Face.reindex_full] using Conversion.full (substitute sub _)
  | zero _ => exact .zero _
  | successor _ _ => exact .successor _ _

def hereditary (sub : MixedSubstitution source target) (normal : Normal source) : Normal target :=
  normalize (substitute sub (readback normal))

theorem hereditary_sound (sub : MixedSubstitution source target) (normal : Normal source) :
    Conversion (substitute sub (readback normal)) (readback (hereditary sub normal)) :=
  normalize_sound _

theorem hereditary_identity (normal : Normal variables) :
    hereditary (MixedSubstitution.identity variables) normal = normal := by
  simp [hereditary, substitute_identity]

theorem hereditary_composition (first : MixedSubstitution source middle)
    (second : MixedSubstitution middle target) (normal : Normal source) :
    hereditary second (hereditary first normal) = hereditary (first.thenDo second) normal := by
  have preservation := normalize_equal
    (substitute_preserves_conversion second (hereditary_sound first normal))
  simp only [hereditary, ← substitute_composition]
  exact preservation.symm

/-- Replay of a normal code before substitution does not change its result. -/
theorem hereditary_normalize (sub : MixedSubstitution source target) (term : Term source) :
    hereditary sub (normalize term) = normalize (substitute sub term) :=
  (normalize_equal (substitute_preserves_conversion sub (normalize_sound term))).symm

theorem substitute_congr {first second : MixedSubstitution source target}
    (dimensions : ∀ name valuation, (first.dimension name).eval valuation = (second.dimension name).eval valuation)
    (values : ∀ x, first.value x = second.value x) (term : Term source) :
    substitute first term = substitute second term := by
  induction term with
  | zero => rfl
  | var x => exact values x
  | succ t ih => exact congrArg Term.succ ih
  | box extent t ih =>
    simp only [substitute, extent.reindex_congr dimensions, ih]

def chart (variables : Nat) (profile : Clause) : MixedSubstitution variables variables :=
  ⟨profileImage profile, Term.var⟩

def onChart (profile : Clause) (term : Term variables) : Term variables :=
  substitute (chart variables profile) term

theorem onChart_idempotent (profile : Clause) (term : Term variables) :
    onChart profile (onChart profile term) = onChart profile term := by
  unfold onChart
  rw [substitute_composition]
  apply substitute_congr
  · intro name valuation
    change ((profileImage profile name).subst (dimensionImage (profileImage profile))).eval valuation =
      (profileImage profile name).eval valuation
    cases yes : profile.contains (name, true) <;> cases no : profile.contains (name, false) <;>
      simp only [profileImage, yes, no, ite_true, ite_false, Bool.false_eq_true, Formula.subst]
    change (profileImage profile name).eval valuation = (identityImage name).eval valuation
    simp only [profileImage, yes, no, Bool.false_eq_true, ite_false]
  · intro _
    rfl

/-- Equality in the chart presentation of a masked judgment. The zero mask
    has no consistent chart and requires no equalities. -/
def LocalConversion (mask : Formula) (left right : Term variables) : Prop :=
  ∀ profile ∈ mask.clauses, Consistent profile →
    Conversion (onChart profile left) (onChart profile right)

def checkLocal (mask : Formula) (left right : Term variables) : Bool :=
  mask.clauses.all fun p => !consistentB p || decide (Conversion (onChart p left) (onChart p right))

theorem checkLocal_iff (mask : Formula) (left right : Term variables) :
    checkLocal mask left right = true ↔ LocalConversion mask left right := by
  simp only [checkLocal, LocalConversion, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro check profile member valid
    rcases check profile member with impossible | eq
    · rw [(consistentB_iff profile).mpr valid] at impossible
      contradiction
    · exact eq
  · intro check profile member
    cases tested : consistentB profile with
    | false => exact .inl rfl
    | true => exact .inr (check profile member ((consistentB_iff profile).mp tested))

theorem local_substitute (sub : MixedSubstitution source target) {oldMask newMask : Formula}
    (factor : faceImplies newMask (oldMask.subst (dimensionImage sub.dimension)) = true)
    {left right : Term source} (equal : LocalConversion oldMask left right) :
    LocalConversion newMask (substitute sub left) (substitute sub right) := by
  intro profile member valid
  have holdsNew : newMask.holds profile = true :=
    (holds_iff_clause _ _).mpr ⟨profile, member, fun _ h => h⟩
  obtain ⟨old, inOld, oldValid, forced⟩ := select_target_clause sub.dimension oldMask profile valid
    ((faceImplies_iff _ _).mp factor profile valid holdsNew)
  let residual := sub.thenDo (chart target profile)
  have evals (name : Nat) (valuation : Literal → Bool) :
      (residual.dimension name).eval valuation = (specialize profile (sub.dimension name)).eval valuation := by
    change ((sub.dimension name).subst (dimensionImage (profileImage profile))).eval valuation = _
    rw [profile_subst profile valid]
  have dimensions (name : Nat) (valuation : Literal → Bool) :
      (((chart source old).thenDo residual).dimension name).eval valuation =
        (residual.dimension name).eval valuation := by
    change ((profileImage old name).subst (dimensionImage residual.dimension)).eval valuation = _
    cases positive : old.contains (name, true) with
    | true =>
      have endpointValue := forced (name, true) (List.contains_iff_mem.mp positive) valuation
      simp only [profileImage, positive, ite_true, Formula.subst, Formula.eval]
      exact ((evals name valuation).trans endpointValue).symm
    | false =>
      cases negative : old.contains (name, false) with
      | true =>
        have endpointValue := forced (name, false) (List.contains_iff_mem.mp negative) valuation
        simp only [profileImage, positive, negative, Bool.false_eq_true, ite_false, ite_true,
          Formula.subst, Formula.eval]
        exact ((evals name valuation).trans endpointValue).symm
      | false =>
        simp only [profileImage, positive, negative, Bool.false_eq_true, ite_false]
        rfl
  have oldEquality := substitute_preserves_conversion residual (equal old inOld oldValid)
  change Conversion (substitute residual (substitute (chart source old) left))
    (substitute residual (substitute (chart source old) right)) at oldEquality
  rw [substitute_composition, substitute_composition,
    substitute_congr dimensions (fun _ => rfl) left,
    substitute_congr dimensions (fun _ => rfl) right] at oldEquality
  simpa only [onChart, substitute_composition] using oldEquality

theorem local_restrict {wide narrow : Formula}
    (included : faceImplies narrow wide = true) {left right : Term variables}
    (equal : LocalConversion wide left right) : LocalConversion narrow left right := by
  have restriction := local_substitute (MixedSubstitution.identity variables)
    (oldMask := wide) (newMask := narrow) (by
      change faceImplies narrow (wide.subst (dimensionImage identityImage)) = true
      simpa only [subst_identityImage] using included) equal
  simpa only [substitute_identity] using restriction

theorem local_change_cover {first second : Formula} (same : faceEqual first second = true)
    (left right : Term variables) :
    LocalConversion first left right ↔ LocalConversion second left right := by
  obtain ⟨forward, reverse⟩ : faceImplies first second = true ∧ faceImplies second first = true := by
    simpa only [faceEqual, Bool.and_eq_true] using same
  exact ⟨local_restrict reverse, local_restrict forward⟩

theorem local_full (left right : Term variables) :
    LocalConversion .top left right ↔ Conversion left right := by
  have emptyChart : chart variables [] = MixedSubstitution.identity variables := rfl
  simp [LocalConversion, Formula.clauses, Consistent, onChart, emptyChart, substitute_identity]

theorem local_empty (left right : Term variables) : LocalConversion .bottom left right := by
  simp [LocalConversion, Formula.clauses]

theorem clauseFormula_clauses (profile : Clause) : (clauseFormula profile).clauses = [profile] := by
  induction profile with
  | nil => rfl
  | cons literal rest ih =>
    simp [clauseFormula, Formula.clauses, ih]

/-- Local equality can be evaluated at a more specific profile than the
    clauses used to present its mask. -/
theorem local_at_profile {mask : Formula} {left right : Term variables}
    (equal : LocalConversion mask left right) {profile : Clause}
    (valid : Consistent profile) (inside : mask.holds profile = true) :
    Conversion (onChart profile left) (onChart profile right) := by
  have refinement : faceImplies (clauseFormula profile) mask = true := by
    apply (faceImplies_iff _ _).mpr
    intro target _ satisfies
    have contains : ∀ l ∈ profile, l ∈ target := by
      have holds := (eval_clauseFormula target.contains profile).mp satisfies
      exact fun l member => List.contains_iff_mem.mp (holds l member)
    obtain ⟨clause, member, included⟩ := (holds_iff_clause mask profile).mp inside
    exact (holds_iff_clause mask target).mpr
      ⟨clause, member, fun l hl => contains l (included l hl)⟩
  exact local_restrict refinement equal profile (by simp [clauseFormula_clauses]) valid

def union (pieces : List Formula) : Formula :=
  pieces.foldr Formula.join .bottom

theorem holds_union (profile : Clause) (pieces : List Formula) :
    (union pieces).holds profile = true ↔ ∃ piece ∈ pieces, piece.holds profile = true := by
  induction pieces with
  | nil => simp [union, Formula.holds, Formula.eval]
  | cons piece rest ih =>
    change (piece.holds profile || (union rest).holds profile) = true ↔ _
    rw [Bool.or_eq_true, ih]
    simp

/-- Equality glues over arbitrary finite covers, not only a fixed DNF. -/
theorem local_by_cover (mask : Formula) (pieces : List Formula) {left right : Term variables}
    (cover : faceImplies mask (union pieces) = true)
    (equal : ∀ piece ∈ pieces, LocalConversion (.meet mask piece) left right) :
    LocalConversion mask left right := by
  intro profile member valid
  have inside : mask.holds profile = true :=
    (holds_iff_clause mask profile).mpr ⟨profile, member, fun _ h => h⟩
  obtain ⟨piece, inPieces, there⟩ := (holds_union profile pieces).mp
    ((faceImplies_iff _ _).mp cover profile valid inside)
  apply local_at_profile (equal piece inPieces) valid
  change (mask.holds profile && piece.holds profile) = true
  rw [Bool.and_eq_true]
  exact ⟨inside, there⟩

def instructions : Term variables → Normal variables × List (Normal variables → Normal variables)
  | .zero => (.numeral 0, [])
  | .var x => (.neutral 0 x [], [])
  | .succ t =>
    let (start, handlers) := instructions t
    (start, handlers ++ [Normal.succ])
  | .box extent t =>
    let (start, handlers) := instructions t
    (start, handlers ++ [Normal.box extent])

theorem instructions_normalize (term : Term variables) :
    (instructions term).2.foldl (fun state next => next state) (instructions term).1 =
      normalize term := by
  induction term with
  | zero => rfl
  | var _ => rfl
  | succ t ih =>
    cases tape : instructions t
    simp [tape, instructions, normalize, ← ih]
  | box extent t ih =>
    cases tape : instructions t
    simp [tape, instructions, normalize, ← ih]

def compile (term : Term variables) : ReadyCuts.Program :=
  ReadyCuts.Tape.program (instructions term).1 (instructions term).2

def root (term : Term variables) : Fin (compile term).count :=
  ⟨(instructions term).2.length, by simp [compile, ReadyCuts.Tape.program]⟩

theorem compiled_normalizes (term : Term variables) :
    ReadyCuts.canonical (compile term) (root term) = normalize term := by
  have result := ReadyCuts.Tape.value_at (instructions term).1 (instructions term).2 (root term)
  change ReadyCuts.canonical (compile term) (root term) =
    ((instructions term).2.take (instructions term).2.length).foldl
      (fun state next => next state) (instructions term).1 at result
  rw [List.take_length] at result
  exact result.trans (instructions_normalize term)

theorem compiled_ready_cuts (term : Term variables) :
    (∃ terminal, ReadyCuts.Reaches (ReadyCuts.initial (compile term)) terminal ∧
      ReadyCuts.Terminal terminal) ∧
    (∀ result, ReadyCuts.Reaches (ReadyCuts.initial (compile term)) result →
      ReadyCuts.Terminal result → result.values (root term) = some (normalize term)) := by
  refine ⟨ReadyCuts.reaches_terminal _, ?_⟩
  intro result reachable terminal
  exact (ReadyCuts.final_values reachable terminal (root term)).trans
    (congrArg some (compiled_normalizes term))

end NatCubical
