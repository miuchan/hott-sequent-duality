import CubicalSymbolicAnnotatedNat

namespace NatCubical.Glue.Sections.RecursiveAnnotatedNat

open BoundSides (CubeSub Dimension)

abbrev Substitution (source target d : Nat) := Fin source → Term target d

def Substitution.lift (replace : Substitution source target d) : Substitution source target (d+1) :=
  fun index => (replace index).reindex CubeSub.weaken

def Substitution.reindex (replace : Substitution source target d) (sub : CubeSub d e) :
    Substitution source target e := fun index => (replace index).reindex sub

def Substitution.evaluate (replace : Substitution source target d) (env : Environment target) :
    Environment source := fun index => (replace index).read env

theorem Substitution.evaluate_lift (replace : Substitution source target d) (env : Environment target) :
    replace.lift.evaluate env = replace.evaluate env :=
  funext fun index => Term.read_reindex env CubeSub.weaken (replace index)

mutual

/-- Substitute in the cap and every whole side. A replacement entering a
side is weakened so that it cannot refer to the fresh bound dimension. -/
def Term.substitute (replace : Substitution source target d) : Term source d → Term target d
  | .var index => replace index
  | .numeral value => .numeral value
  | .next term => .next (term.substitute replace)
  | .comp cap sides => .comp (cap.substitute replace) (sides.substitute replace)

def Rows.substitute (replace : Substitution source target d) : Rows source d → Rows target d
  | .nil => .nil
  | .cons guard line rest => .cons guard (line.substitute replace.lift) (rest.substitute replace)

end

theorem Term.read_substitute : ∀ {d} (term : Term source d)
    (replace : Substitution source target d) (env : Environment target),
    (term.substitute replace).read env = term.read (replace.evaluate env)
  | _, .var _, _, _ => rfl
  | _, .numeral _, _, _ => rfl
  | _, .next previous, replace, env => congrArg Nat.succ (Term.read_substitute previous replace env)
  | _, .comp cap _, replace, env => Term.read_substitute cap replace env
termination_by _ term _ _ => sizeOf term

/-- Ordinary substitution on affine readback adds the written offset
to the supplied form of the selected variable. -/
def Affine.substitute (forms : Fin source → Affine target) : Affine source → Affine target
  | .constant number => .constant number
  | .shifted index offset =>
    match forms index with
    | .constant number => .constant (number+offset)
    | .shifted name number => .shifted name (number+offset)

theorem Affine.eval_substitute (form : Affine source) (forms : Fin source → Affine target)
    (env : Environment target) :
    (form.substitute forms).eval env = form.eval (fun index => (forms index).eval env) := by
  cases form with
  | constant _ => rfl
  | shifted index offset =>
    cases shape : forms index <;> simp [Affine.substitute, Affine.eval, shape, Nat.add_assoc]

theorem Term.affineRead_substitute (term : Term source d) (replace : Substitution source target d) :
    (term.substitute replace).affineRead = term.affineRead.substitute (fun index => (replace index).affineRead) := by
  apply (Affine.eq_iff_all _ _).mpr
  intro env
  rw [Term.affineRead_eval, Term.read_substitute, Affine.eval_substitute]
  simp only [Term.affineRead_eval]
  rfl

mutual

theorem Term.reindex_compose : ∀ {d e f} (term : Term variables d)
    (first : CubeSub d e) (next : CubeSub e f),
    (term.reindex first).reindex next = term.reindex (first.thenDo next)
  | _, _, _, .var _, _, _ => rfl
  | _, _, _, .numeral _, _, _ => rfl
  | _, _, _, .next previous, first, next =>
    congrArg Term.next (Term.reindex_compose previous first next)
  | _, _, _, .comp cap rows, first, next => by
    simp only [Term.reindex, Term.reindex_compose cap first next, Rows.reindex_compose rows first next]
termination_by _ _ _ term _ _ => sizeOf term

theorem Rows.reindex_compose : ∀ {d e f} (rows : Rows variables d)
    (first : CubeSub d e) (next : CubeSub e f),
    (rows.reindex first).reindex next = rows.reindex (first.thenDo next)
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons guard line rest, first, next => by
    simp only [Rows.reindex, Dimension.subst_compose, Term.reindex_compose line first.lift next.lift,
      CubeSub.lift_compose, Rows.reindex_compose rest first next]
termination_by _ _ _ rows _ _ => sizeOf rows

end

theorem Term.weaken_reindex (term : Term variables d) (sub : CubeSub d e) :
    (term.reindex CubeSub.weaken).reindex sub.lift =
      (term.reindex sub).reindex CubeSub.weaken := by
  rw [Term.reindex_compose, Term.reindex_compose]
  rfl

theorem Substitution.lift_reindex (replace : Substitution source target d) (sub : CubeSub d e) :
    replace.lift.reindex sub.lift = (replace.reindex sub).lift :=
  funext fun index => (replace index).weaken_reindex sub

mutual

theorem Term.substitute_reindex : ∀ {d e} (term : Term source d)
    (replace : Substitution source target d) (sub : CubeSub d e),
    (term.substitute replace).reindex sub = (term.reindex sub).substitute (replace.reindex sub)
  | _, _, .var _, _, _ => rfl
  | _, _, .numeral _, _, _ => rfl
  | _, _, .next previous, replace, sub =>
    congrArg Term.next (Term.substitute_reindex previous replace sub)
  | _, _, .comp cap sides, replace, sub => by
    simp only [Term.substitute, Term.reindex, Term.substitute_reindex cap replace sub,
      Rows.substitute_reindex sides replace sub]
termination_by _ _ term _ _ => sizeOf term

theorem Rows.substitute_reindex : ∀ {d e} (rows : Rows source d)
    (replace : Substitution source target d) (sub : CubeSub d e),
    (rows.substitute replace).reindex sub = (rows.reindex sub).substitute (replace.reindex sub)
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ line rest, replace, sub => by
    simp only [Rows.substitute, Rows.reindex, Term.substitute_reindex line replace.lift sub.lift,
      Rows.substitute_reindex rest replace sub, Substitution.lift_reindex]
termination_by _ _ rows _ _ => sizeOf rows

end

theorem Rows.boundaries_substitute (env : Environment target) (cap : Nat) :
    ∀ {d} (rows : Rows source d) (replace : Substitution source target d),
      rows.boundaries (replace.evaluate env) cap → (rows.substitute replace).boundaries env cap
  | _, .nil, _, _ => trivial
  | _, .cons guard line rest, replace, checked => by
    rw [Rows.substitute, Rows.boundaries, Term.read_substitute, Substitution.evaluate_lift]
    exact ⟨checked.1, Rows.boundaries_substitute env cap rest replace checked.2⟩
termination_by _ rows _ _ => sizeOf rows

mutual

theorem Term.Valid.substitute (env : Environment target) :
    ∀ {d} (term : Term source d) (replace : Substitution source target d),
      term.Valid (replace.evaluate env) → (∀ index, (replace index).Valid env) →
      (term.substitute replace).Valid env
  | _, .var name, _, _, supplied => supplied name
  | _, .numeral _, _, _, _ => trivial
  | _, .next previous, replace, checked, supplied =>
    Term.Valid.substitute env previous replace checked supplied
  | _, .comp cap rows, replace, checked, supplied => by
    rw [Term.substitute, Term.Valid, Term.read_substitute]
    exact ⟨Term.Valid.substitute env cap replace checked.1 supplied,
      Rows.Valid.substitute env rows replace checked.2.1 supplied,
      Rows.boundaries_substitute env (cap.read (replace.evaluate env)) rows replace checked.2.2⟩
termination_by _ term _ _ _ => sizeOf term

theorem Rows.Valid.substitute (env : Environment target) :
    ∀ {d} (rows : Rows source d) (replace : Substitution source target d),
      rows.Valid (replace.evaluate env) → (∀ index, (replace index).Valid env) →
      (rows.substitute replace).Valid env
  | _, .nil, _, _, _ => trivial
  | _, .cons _ line rest, replace, checked, supplied => by
    refine ⟨Term.Valid.substitute env line replace.lift ?_ ?_,
      Rows.Valid.substitute env rest replace checked.2 supplied⟩
    · rw [Substitution.evaluate_lift]
      exact checked.1
    · exact fun index => Term.Valid.reindex env (replace index) CubeSub.weaken (supplied index)
termination_by _ rows _ _ _ => sizeOf rows

end

theorem Term.symbolicCheck_substitute (term : Term source d) (replace : Substitution source target d)
    (checked : term.symbolicCheck = true) (supplied : ∀ index, (replace index).symbolicCheck = true) :
    (term.substitute replace).symbolicCheck = true :=
  ((term.substitute replace).symbolicCheck_iff).mpr fun env =>
    ((term.substitute replace).check_accepted env).mpr (Term.Valid.substitute env term replace
      ((term.check_accepted (replace.evaluate env)).mp (term.symbolicCheck_iff.mp checked _))
      (fun index => ((replace index).check_accepted env).mp ((replace index).symbolicCheck_iff.mp (supplied index) env)))

def Substitution.thenDo (first : Substitution source target d) (next : Substitution target final d) :
    Substitution source final d := fun index => (first index).substitute next

theorem Substitution.evaluate_compose (first : Substitution source target d)
    (next : Substitution target final d) (env : Environment final) :
    (first.thenDo next).evaluate env = first.evaluate (next.evaluate env) :=
  funext fun index => Term.read_substitute (first index) next env

theorem Substitution.lift_compose (first : Substitution source target d)
    (next : Substitution target final d) :
    first.lift.thenDo next.lift = (first.thenDo next).lift :=
  funext fun index => (Term.substitute_reindex (first index) next CubeSub.weaken).symm

mutual

theorem Term.substitute_compose : ∀ {d} (term : Term source d)
    (first : Substitution source target d) (next : Substitution target final d),
    (term.substitute first).substitute next = term.substitute (first.thenDo next)
  | _, .var _, _, _ => rfl
  | _, .numeral _, _, _ => rfl
  | _, .next previous, first, next =>
    congrArg Term.next (Term.substitute_compose previous first next)
  | _, .comp cap sides, first, next => by
    simp only [Term.substitute, Term.substitute_compose cap first next,
      Rows.substitute_compose sides first next]
termination_by _ term _ _ => sizeOf term

theorem Rows.substitute_compose : ∀ {d} (rows : Rows source d)
    (first : Substitution source target d) (next : Substitution target final d),
    (rows.substitute first).substitute next = rows.substitute (first.thenDo next)
  | _, .nil, _, _ => rfl
  | _, .cons _ line rest, first, next => by
    simp only [Rows.substitute, Term.substitute_compose line first.lift next.lift,
      Rows.substitute_compose rest first next, Substitution.lift_compose]
termination_by _ rows _ _ => sizeOf rows

end

namespace SubstitutionExamples

private def body : Term 1 1 := .comp (.var 0) (.cons (.literal 0 false) (.var 0) .nil)

private def guarded : Term 1 1 :=
  .comp (.next (.var 0)) (.cons (.literal 0 true) (.next (.var 0)) .nil)

private def replace : Substitution 1 1 1 := fun _ => guarded

private def reverse : CubeSub 1 1 := fun _ => .literal 0 false

theorem guard_stays_exterior : body.substitute replace =
    .comp guarded (.cons (.literal 0 false)
      (.comp (.next (.var 0)) (.cons (.literal 1 true) (.next (.var 0)) .nil)) .nil) :=
  rfl

theorem reversal_exact :
    ((body.substitute replace).reindex reverse) = (body.reindex reverse).substitute (replace.reindex reverse) :=
  Term.substitute_reindex body replace reverse

#guard (body.substitute replace).symbolicCheck
#guard (body.substitute replace).run (fun _ => 4) == some 5
#guard ((body.substitute replace).reindex reverse).run (fun _ => 4) == some 5

end SubstitutionExamples

end NatCubical.Glue.Sections.RecursiveAnnotatedNat
