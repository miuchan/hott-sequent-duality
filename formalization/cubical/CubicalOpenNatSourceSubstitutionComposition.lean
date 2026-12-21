import CubicalOpenNatSourceSubstitution

namespace NatCubical.Glue.Sections.OpenNatElimination

open RecursiveAnnotatedNat (Affine)

private abbrev weaken (scope : Nat) : Renaming scope (scope + 2) :=
  fun name => name.succ.succ

private theorem sourceRenameLift (rename : Renaming a b) :
    (SourceEnv.lift (fun name => .var (rename name) : SourceEnv d a b)) =
      (fun name => .var (rename.lift name)) := by
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

theorem SourceEnv.lift_var (d a : Nat) :
    SourceEnv.lift (Source.var : SourceEnv d a a) = Source.var := by
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

theorem Source.rename_eq_plug : ∀ {d a b : Nat} (term : Source d a) (rename : Renaming a b),
    term.rename rename = term.plug (fun name => .var (rename name))
  | _, _, _, .var _, _ => rfl
  | _, _, _, .zero, _ => rfl
  | _, _, _, .succ child, rename => congrArg Source.succ (Source.rename_eq_plug child rename)
  | _, _, _, .annotated _ _, _ => rfl
  | _, _, _, .eliminate input atZero method, rename => by
    simp only [Source.rename, Source.plug, Source.rename_eq_plug input rename,
      Source.rename_eq_plug atZero rename, Source.rename_eq_plug method rename.lift,
      sourceRenameLift]
termination_by _ _ _ term _ => sizeOf term

private theorem Source.plug_addOffset (base : Source d a) (env : SourceEnv d a b) (offset : Nat) :
    (base.addOffset offset).plug env = (base.plug env).addOffset offset := by
  induction offset with
  | zero => rfl
  | succ _ ih => exact congrArg Source.succ ih

private theorem Source.plug_ofAffine (first : SourceEnv d a b) (next : SourceEnv d b c)
    (form : Affine a) :
    (Source.ofAffine first form).plug next = Source.ofAffine (fun name => (first name).plug next) form := by
  cases form <;> rw [Source.ofAffine, Source.plug_addOffset] <;> rfl

private theorem SourceEnv.lift_precompose (env : SourceEnv d b c) (rename : Renaming a b) :
    (fun name => env.lift (rename.lift name)) = SourceEnv.lift (fun name => env (rename name)) := by
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

theorem Source.plug_rename :
    ∀ {d a b c : Nat} (term : Source d a) (rename : Renaming a b) (env : SourceEnv d b c),
      (term.rename rename).plug env = term.plug (fun name => env (rename name))
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .zero, _, _ => rfl
  | _, _, _, _, .succ child, rename, env =>
    congrArg Source.succ (Source.plug_rename child rename env)
  | _, _, _, _, .annotated term _, rename, env =>
    Source.plug_ofAffine (fun name => .var (rename name)) env term.affineRead
  | _, _, _, _, .eliminate input atZero method, rename, env => by
    simp only [Source.rename, Source.plug, Source.plug_rename input rename env,
      Source.plug_rename atZero rename env, Source.plug_rename method rename.lift env.lift,
      SourceEnv.lift_precompose]
termination_by _ _ _ _ term _ _ => sizeOf term

theorem Source.rename_comp (term : Source d a) (first : Renaming a b) (next : Renaming b c) :
    (term.rename first).rename next = term.rename (fun name => next (first name)) := by
  rw [(term.rename first).rename_eq_plug, Source.plug_rename, Source.rename_eq_plug]

private theorem Source.rename_addOffset (base : Source d a) (rename : Renaming a b) (offset : Nat) :
    (base.addOffset offset).rename rename = (base.rename rename).addOffset offset := by
  rw [Source.rename_eq_plug, Source.plug_addOffset, ← Source.rename_eq_plug]

private theorem Source.rename_ofAffine (env : SourceEnv d a b) (rename : Renaming b c) (form : Affine a) :
    (Source.ofAffine env form).rename rename = Source.ofAffine (fun name => (env name).rename rename) form := by
  cases form <;> rw [Source.ofAffine, Source.rename_addOffset] <;> rfl

private theorem SourceEnv.lift_rename (env : SourceEnv d a b) (rename : Renaming b c) :
    (fun name => (env.lift name).rename rename.lift) =
      SourceEnv.lift (fun name => (env name).rename rename) := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  change ((env old).rename (weaken b)).rename rename.lift =
    ((env old).rename rename).rename (weaken c)
  rw [Source.rename_comp, Source.rename_comp]
  rfl

theorem Source.rename_plug :
    ∀ {d a b c : Nat} (term : Source d a) (env : SourceEnv d a b) (rename : Renaming b c),
      (term.plug env).rename rename = term.plug (fun name => (env name).rename rename)
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .zero, _, _ => rfl
  | _, _, _, _, .succ child, env, rename =>
    congrArg Source.succ (Source.rename_plug child env rename)
  | _, _, _, _, .annotated term _, env, rename => Source.rename_ofAffine env rename term.affineRead
  | _, _, _, _, .eliminate input atZero method, env, rename => by
    simp only [Source.rename, Source.plug, Source.rename_plug input env rename,
      Source.rename_plug atZero env rename, Source.rename_plug method env.lift rename.lift,
      SourceEnv.lift_rename]
termination_by _ _ _ _ term _ _ => sizeOf term

theorem SourceEnv.lift_plug (first : SourceEnv d a b) (next : SourceEnv d b c) :
    (fun name => (first.lift name).plug next.lift) =
      SourceEnv.lift (fun name => (first name).plug next) := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  change ((first old).rename (weaken b)).plug next.lift =
    ((first old).plug next).rename (weaken c)
  rw [Source.plug_rename, Source.rename_plug]
  rfl

theorem SourceEnv.bind_plug (first : SourceEnv d a b) (next : SourceEnv d b c) (p result : Source d b) :
    (fun name => (bind first p result name).plug next) =
      bind (fun name => (first name).plug next) (p.plug next) (result.plug next) := by
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

/-- Composing ordinary substitutions preserves source syntax exactly,
including the two fresh binders of a successor method. -/
theorem Source.plug_comp :
    ∀ {d a b c : Nat} (term : Source d a) (first : SourceEnv d a b) (next : SourceEnv d b c),
      (term.plug first).plug next = term.plug (fun name => (first name).plug next)
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .zero, _, _ => rfl
  | _, _, _, _, .succ child, first, next =>
    congrArg Source.succ (Source.plug_comp child first next)
  | _, _, _, _, .annotated term _, first, next => Source.plug_ofAffine first next term.affineRead
  | _, _, _, _, .eliminate input atZero method, first, next => by
    simp only [Source.plug, Source.plug_comp input first next, Source.plug_comp atZero first next,
      Source.plug_comp method first.lift next.lift, SourceEnv.lift_plug]
termination_by _ _ _ _ term _ _ => sizeOf term

theorem Conversion.rename (equation : Conversion d (scope := a) first next) (rename : Renaming a b) :
    Conversion d (first.rename rename) (next.rename rename) := by
  rw [first.rename_eq_plug, next.rename_eq_plug]
  exact .plug _ equation

private theorem Conversion.addOffset (same : Conversion d (scope := b) first next) (offset : Nat) :
    Conversion d (first.addOffset offset) (next.addOffset offset) := by
  induction offset with
  | zero => exact same
  | succ _ ih => exact .succ ih

private theorem Conversion.ofAffineCongr {first next : SourceEnv d a b}
    (equal : ∀ name, Conversion d (first name) (next name)) (form : Affine a) :
    Conversion d (Source.ofAffine first form) (Source.ofAffine next form) := by
  cases form with
  | constant => exact .refl _
  | shifted name offset => exact (equal name).addOffset offset

private theorem Conversion.liftCongr {first next : SourceEnv d a b}
    (equal : ∀ name, Conversion d (first name) (next name)) :
    ∀ name, Conversion d (first.lift name) (next.lift name) :=
  fun name => Fin.cases (.refl _) (Fin.cases (.refl _) (fun old => (equal old).rename (weaken b))) name

/-- Substitution preserves conversion in each argument. Under a
recursor method the two bound variables are kept, and conversion of
the original inputs is transported to the extended context. -/
theorem Conversion.plug_congr :
    ∀ {d a b : Nat} (term : Source d a) {first next : SourceEnv d a b},
      (∀ name, Conversion d (first name) (next name)) →
        Conversion d (term.plug first) (term.plug next)
  | _, _, _, .var name, _, _, equal => equal name
  | _, _, _, .zero, _, _, _ => .refl _
  | _, _, _, .succ child, _, _, equal => .succ (Conversion.plug_congr child equal)
  | _, _, _, .annotated term _, _, _, equal => Conversion.ofAffineCongr equal term.affineRead
  | _, _, _, .eliminate input atZero method, _, _, equal =>
    .eliminate (Conversion.plug_congr input equal) (Conversion.plug_congr atZero equal)
      (Conversion.plug_congr method (Conversion.liftCongr equal))
termination_by _ _ _ term _ _ _ => sizeOf term

/-- The variable substitution erases annotations and is therefore a
unit up to the generating syntactic conversion. -/
theorem Conversion.plug_identity : ∀ {d a : Nat} (term : Source d a),
    Conversion d term (term.plug Source.var)
  | _, _, .var _ => .refl _
  | _, _, .zero => .refl _
  | _, _, .succ child => .succ (Conversion.plug_identity child)
  | _, _, .annotated term checked => .annotation term checked
  | d, a, .eliminate input atZero method => by
    simp only [Source.plug, SourceEnv.lift_var d a]
    exact .eliminate (Conversion.plug_identity input) (Conversion.plug_identity atZero)
      (Conversion.plug_identity method)
termination_by _ _ term => sizeOf term

end NatCubical.Glue.Sections.OpenNatElimination
