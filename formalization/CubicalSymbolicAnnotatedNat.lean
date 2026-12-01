import CubicalRecursiveAnnotatedNat

namespace NatCubical.Glue.Sections.RecursiveAnnotatedNat

open BoundSides (CubeSub Dimension)

/-- Readback in this successor-only fragment is a constant or one
variable with a nonnegative additive offset. -/
inductive Affine (variables : Nat)
  | constant : Nat → Affine variables
  | shifted : Fin variables → Nat → Affine variables
  deriving DecidableEq

def Affine.eval (form : Affine variables) (env : Environment variables) : Nat :=
  match form with
  | .constant value => value
  | .shifted index offset => env index + offset

def Affine.next : Affine variables → Affine variables
  | .constant value => .constant (value+1)
  | .shifted index offset => .shifted index (offset+1)

theorem Affine.eval_next (form : Affine variables) (env : Environment variables) :
    form.next.eval env = form.eval env + 1 := by
  cases form <;> simp [Affine.next, Affine.eval, Nat.add_assoc]

/-- The default probe assigns zero to every variable. A named probe
assigns one to exactly that variable. -/
def probe (point : Option (Fin variables)) : Environment variables :=
  match point with
  | none => fun _ => 0
  | some index => fun name => if name = index then 1 else 0

theorem Affine.probes_separate (left right : Affine variables)
    (equal : ∀ point, left.eval (probe point) = right.eval (probe point)) : left = right := by
  cases left with
  | constant n =>
    cases right with
    | constant m => exact congrArg Affine.constant (equal none)
    | shifted index m =>
      have offsets : n = m := by simpa [Affine.eval, probe] using equal none
      have different := equal (some index)
      simp [Affine.eval, probe, offsets] at different
  | shifted i n =>
    cases right with
    | constant m =>
      have offsets : n = m := by simpa [Affine.eval, probe] using equal none
      have different := equal (some i)
      simp [Affine.eval, probe, offsets] at different
    | shifted j m =>
      have offsets : n = m := by simpa [Affine.eval, probe] using equal none
      subst m
      by_cases names : i = j
      · subst j
        rfl
      · have different := equal (some i)
        simp [Affine.eval, probe, Ne.symm names] at different

theorem Affine.eq_iff_all (left right : Affine variables) :
    left = right ↔ ∀ env, left.eval env = right.eval env :=
  ⟨fun same env => congrArg (fun form : Affine variables => form.eval env) same,
    fun same => Affine.probes_separate left right (fun point => same (probe point))⟩

def Term.affineRead : Term variables d → Affine variables
  | .var index => .shifted index 0
  | .numeral n => .constant n
  | .next previous => previous.affineRead.next
  | .comp cap _ => cap.affineRead

theorem Term.affineRead_eval : ∀ {d} (term : Term variables d) (env : Environment variables),
    term.affineRead.eval env = term.read env
  | _, .var _, _ => by simp [Term.affineRead, Term.read, Affine.eval]
  | _, .numeral _, _ => rfl
  | _, .next previous, env => by
    rw [Term.affineRead, Term.read, Affine.eval_next, Term.affineRead_eval previous env]
  | _, .comp cap _, env => Term.affineRead_eval cap env
termination_by _ term _ => sizeOf term

def masksAgree (guard : Dimension d) (side cap : Affine variables) : Bool :=
  (FaceCharts.canonical guard).isEmpty || decide (side = cap)

private theorem masksAgree_iff (guard : Dimension d) (side cap : Affine variables)
    (envs : α → Environment variables)
    (separates : ∀ left right : Affine variables, (∀ i, left.eval (envs i) = right.eval (envs i)) → left = right) :
    masksAgree guard side cap = true ↔ ∀ i, ActiveAgreement guard (side.eval (envs i)) (cap.eval (envs i)) := by
  rw [masksAgree, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro accepted i e sub active
    rcases accepted with empty | same
    · obtain ⟨chart, member, _⟩ := (FaceCharts.covers_iff guard sub).mp active
      rw [List.isEmpty_iff.mp empty] at member
      exact (List.not_mem_nil member).elim
    · exact congrArg (fun form => form.eval (envs i)) same
  · intro known
    cases cover : FaceCharts.canonical guard with
    | nil => exact .inl rfl
    | cons head rest =>
      have member : head ∈ FaceCharts.canonical guard := cover ▸ List.mem_cons_self
      exact .inr (separates side cap (fun i => known i _ (FaceCharts.canonical_active member)))

def Rows.symbolicBoundaries (cap : Affine variables) : Rows variables d → Bool
  | .nil => true
  | .cons guard line rest => masksAgree guard line.affineRead cap && rest.symbolicBoundaries cap

mutual

/-- Check all recursive fields before checking their affine boundary
readbacks on the canonical live charts. -/
def Term.symbolicCheck : Term variables d → Bool
  | .var _ | .numeral _ => true
  | .next previous => previous.symbolicCheck
  | .comp cap sides =>
    cap.symbolicCheck && sides.symbolicCheck && sides.symbolicBoundaries cap.affineRead

def Rows.symbolicCheck : Rows variables d → Bool
  | .nil => true
  | .cons _ line rest => line.symbolicCheck && rest.symbolicCheck

end

private theorem Rows.symbolicBoundaries_iff
    (envs : α → Environment variables)
    (separates : ∀ left right : Affine variables, (∀ i, left.eval (envs i) = right.eval (envs i)) → left = right)
    (cap : Affine variables) : ∀ {d} (rows : Rows variables d),
    rows.symbolicBoundaries cap = true ↔ ∀ i, rows.boundaries (envs i) (cap.eval (envs i))
  | _, .nil => by simp [Rows.symbolicBoundaries, Rows.boundaries]
  | _, .cons guard line rest => by
    rw [Rows.symbolicBoundaries, Bool.and_eq_true, masksAgree_iff guard _ _ envs separates,
      Rows.symbolicBoundaries_iff envs separates cap rest]
    simp only [Rows.boundaries, forall_and, line.affineRead_eval]
termination_by _ rows => sizeOf rows

mutual

private theorem Term.symbolicCheck_valid (envs : α → Environment variables)
    (separates : ∀ left right : Affine variables, (∀ i, left.eval (envs i) = right.eval (envs i)) → left = right) :
    ∀ {d} (term : Term variables d), term.symbolicCheck = true ↔ ∀ i, term.Valid (envs i)
  | _, .var _ | _, .numeral _ => by simp [Term.symbolicCheck, Term.Valid]
  | _, .next previous => by
    rw [Term.symbolicCheck]
    exact Term.symbolicCheck_valid envs separates previous
  | _, .comp cap sides => by
    rw [Term.symbolicCheck, Bool.and_eq_true, Bool.and_eq_true,
      Term.symbolicCheck_valid envs separates cap, Rows.symbolicCheck_valid envs separates sides,
      Rows.symbolicBoundaries_iff envs separates cap.affineRead sides]
    simp only [Term.Valid, forall_and, cap.affineRead_eval, and_assoc]
termination_by _ term => sizeOf term

private theorem Rows.symbolicCheck_valid (envs : α → Environment variables)
    (separates : ∀ left right : Affine variables, (∀ i, left.eval (envs i) = right.eval (envs i)) → left = right) :
    ∀ {d} (rows : Rows variables d), rows.symbolicCheck = true ↔ ∀ i, rows.Valid (envs i)
  | _, .nil => by simp [Rows.symbolicCheck, Rows.Valid]
  | _, .cons _ line rest => by
    rw [Rows.symbolicCheck, Bool.and_eq_true, Term.symbolicCheck_valid envs separates line,
      Rows.symbolicCheck_valid envs separates rest]
    simp only [Rows.Valid, forall_and]
termination_by _ rows => sizeOf rows

end

/-- Symbolic acceptance is exactly success of the existing checker at
every numeral valuation. -/
theorem Term.symbolicCheck_iff (term : Term variables d) :
    term.symbolicCheck = true ↔ ∀ env, (term.check env).isSome = true := by
  simp only [Term.check_accepted]
  exact Term.symbolicCheck_valid id (fun left right => (Affine.eq_iff_all left right).mpr) term

/-- A finite independent test suite characterizes symbolic acceptance. -/
theorem Term.symbolicCheck_iff_probes (term : Term variables d) :
    term.symbolicCheck = true ↔ ∀ point, (term.check (probe point)).isSome = true := by
  simp only [Term.check_accepted]
  exact Term.symbolicCheck_valid probe Affine.probes_separate term

theorem Term.symbolicCheck_reindex (term : Term variables d) (sub : CubeSub d e)
    (good : term.symbolicCheck = true) : (term.reindex sub).symbolicCheck = true :=
  ((term.reindex sub).symbolicCheck_iff).mpr fun env =>
    term.check_reindex env sub (term.symbolicCheck_iff.mp good env)

/-- Construct the actual checked derivation at any valuation of a
symbolically accepted term. Its compilation uses the recursive checker. -/
def Term.symbolicDerivation (term : Term variables d) (good : term.symbolicCheck = true)
    (env : Environment variables) : CheckedValue d (term.read env) :=
  (term.check env).get (term.symbolicCheck_iff.mp good env)

private def probes (variables : Nat) : List (Option (Fin variables)) :=
  none :: (List.finRange variables).map some

private theorem mem_probes (point : Option (Fin variables)) : point ∈ probes variables := by
  cases point <;> simp [probes]

/-- Find a numeral valuation rejected by the existing checked compiler.
The outer option records whether a counterexample was found. -/
def Term.counterexample (term : Term variables d) : Option (Option (Fin variables)) :=
  (probes variables).find? fun point => (term.check (probe point)).isNone

theorem Term.counterexample_rejects (term : Term variables d) {point : Option (Fin variables)}
    (found : term.counterexample = some point) : term.check (probe point) = none := by
  have rejected := List.find?_some
    (p := fun current : Option (Fin variables) => (term.check (probe current)).isNone) found
  exact Option.isNone_iff_eq_none.mp rejected

theorem Term.counterexample_none (term : Term variables d) :
    term.counterexample = none ↔ term.symbolicCheck = true := by
  rw [Term.counterexample, List.find?_eq_none, Term.symbolicCheck_iff_probes]
  simp only [Bool.not_eq_true, Option.isNone_eq_false_iff]
  exact ⟨fun good point => good point (mem_probes point), fun good point _ => good point⟩

namespace SymbolicExamples

private def leftGuard : Dimension 2 := .literal 0 true
private def rightGuard : Dimension 2 := .literal 1 true

private def side (name : Fin 2) : Term 2 3 :=
  .comp (.next (.var name)) (.cons (.literal 0 false) (.next (.var name)) .nil)

/-- The first two guards intersect. The third row has contradictory
guard and can carry a different numeral. -/
private def uniformBox : Term 2 2 := .comp (.next (.var 0))
  (.cons leftGuard (side 0) (.cons rightGuard (side 0)
    (.cons (.meet leftGuard leftGuard.neg) (.numeral 7) .nil)))

private def nonuniformBox : Term 2 2 := .comp (.next (.var 0))
  (.cons leftGuard (side 0) (.cons rightGuard (side 1) .nil))

private def intersection : CubeSub 2 0 := fun _ => .top

theorem intersection_active :
    (Extent.formula leftGuard).holds intersection ∧ (Extent.formula rightGuard).holds intersection :=
  ⟨rfl, rfl⟩

/-- Both rows are active. A single sample assigns equal side values
and misses the rejected open overlap. -/
theorem overlap_hidden :
    (side 0).read (probe none) = (side 1).read (probe none) ∧
      (side 0).read (probe (some 0)) ≠ (side 1).read (probe (some 0)) :=
  ⟨rfl, by decide⟩

#guard uniformBox.symbolicCheck
#guard uniformBox.counterexample == none
#guard uniformBox.run (probe (some 0)) == some 2
#guard nonuniformBox.run (probe none) == some 1
#guard !nonuniformBox.symbolicCheck
#guard nonuniformBox.counterexample == some (some 0)
#guard nonuniformBox.run (probe (some 0)) == none

end SymbolicExamples

end NatCubical.Glue.Sections.RecursiveAnnotatedNat
