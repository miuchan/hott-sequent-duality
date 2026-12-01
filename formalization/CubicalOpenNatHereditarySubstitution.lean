import CubicalOpenNatElimination

namespace NatCubical.Glue.Sections.OpenNatElimination

open RecursiveAnnotatedNat (Affine)

private abbrev weaken (scope : Nat) : Renaming scope (scope + 2) :=
  fun name => name.succ.succ

mutual

theorem Normal.rename_comp {a b c : Nat} (first : Renaming a b) (next : Renaming b c) :
    ∀ normal : Normal a, (normal.rename first).rename next =
      normal.rename (fun name => next (first name))
  | .zero => rfl
  | .succ child => congrArg Normal.succ (Normal.rename_comp first next child)
  | .neutral code => congrArg Normal.neutral (Neutral.rename_comp first next code)
termination_by normal => sizeOf normal

theorem Neutral.rename_comp {a b c : Nat} (first : Renaming a b) (next : Renaming b c) :
    ∀ code : Neutral a, (code.rename first).rename next =
      code.rename (fun name => next (first name))
  | .var _ => rfl
  | .stopped input atZero method => by
    have lifted : (fun name => next.lift (first.lift name)) =
        (Renaming.lift (fun name => next (first name))) := by
      funext name
      exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name
    simp only [Neutral.rename, Neutral.rename_comp first next input,
      Normal.rename_comp first next atZero, Normal.rename_comp first.lift next.lift method, lifted]
termination_by code => sizeOf code

end

private theorem NormalEnv.lift_rename (env : NormalEnv source target) (rename : Renaming target larger) :
    (fun name => (env.lift name).rename rename.lift) =
      (NormalEnv.lift (fun name => (env name).rename rename)) := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  change ((env old).rename (weaken target)).rename rename.lift =
    ((env old).rename rename).rename (weaken larger)
  rw [Normal.rename_comp, Normal.rename_comp]
  rfl

private theorem NormalEnv.bind_rename (env : NormalEnv source target)
    (rename : Renaming target larger) (p result : Normal target) :
    (fun name => (bind env p result name).rename rename) =
      bind (fun name => (env name).rename rename) (p.rename rename) (result.rename rename) := by
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

private theorem Normal.addOffset_rename (base : Normal source) (rename : Renaming source target)
    (offset : Nat) : (base.addOffset offset).rename rename = (base.rename rename).addOffset offset := by
  induction offset with
  | zero => rfl
  | succ _ ih => exact congrArg Normal.succ ih

private theorem Normal.ofAffine_rename (env : NormalEnv source target) (rename : Renaming target larger)
    (form : Affine source) : (Normal.ofAffine env form).rename rename =
      Normal.ofAffine (fun name => (env name).rename rename) form := by
  cases form <;> simp [Normal.ofAffine, Normal.addOffset_rename, Normal.rename]

private theorem Normal.eliminate_rename (rename : Renaming source target)
    (atZero : Normal source) (method : Normal (source + 2)) (original : Normal source → Normal source → Normal source)
    (mapped : Normal target → Normal target → Normal target)
    (commutes : ∀ p result, (original p result).rename rename = mapped (p.rename rename) (result.rename rename)) :
    ∀ input : Normal source, (Normal.eliminate atZero method original input).rename rename =
      Normal.eliminate (atZero.rename rename) (method.rename rename.lift) mapped (input.rename rename)
  | .zero => rfl
  | .succ child => by
    simp only [Normal.rename, Normal.eliminate, commutes,
      Normal.eliminate_rename rename atZero method original mapped commutes child]
  | .neutral _ => rfl
termination_by input => sizeOf input

/-- Target renaming commutes with evaluation even inside a retained method. -/
theorem Source.normalizeWith_rename :
    ∀ {d source target larger : Nat} (term : Source d source)
      (env : NormalEnv source target) (rename : Renaming target larger),
      (term.normalizeWith env).rename rename = term.normalizeWith (fun name => (env name).rename rename)
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .zero, _, _ => rfl
  | _, _, _, _, .succ child, env, rename =>
    congrArg Normal.succ (Source.normalizeWith_rename child env rename)
  | _, _, _, _, .annotated term _, env, rename => Normal.ofAffine_rename env rename term.affineRead
  | _, _, _, _, .eliminate input atZero method, env, rename => by
    simp only [Source.normalizeWith]
    rw [Normal.eliminate_rename, Source.normalizeWith_rename input env rename,
      Source.normalizeWith_rename atZero env rename, Source.normalizeWith_rename method env.lift rename.lift,
      NormalEnv.lift_rename]
    intro p result
    rw [Source.normalizeWith_rename method (bind env p result) rename, NormalEnv.bind_rename]
termination_by _ _ _ _ term _ _ => sizeOf term

theorem NormalEnv.lift_precompose (env : NormalEnv b c) (rename : Renaming a b) :
    (fun name => env.lift (rename.lift name)) = NormalEnv.lift (fun name => env (rename name)) := by
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

theorem NormalEnv.bind_precompose (env : NormalEnv b c) (rename : Renaming a b)
    (p result : Normal c) :
    (fun name => bind env p result (rename.lift name)) = bind (fun name => env (rename name)) p result := by
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

mutual

theorem Normal.normalize_quote_rename (d : Nat) {a b c : Nat}
    (rename : Renaming a b) (env : NormalEnv b c) :
    ∀ normal : Normal a, ((normal.rename rename).quote d).normalizeWith env =
      (normal.quote d).normalizeWith (fun name => env (rename name))
  | .zero => rfl
  | .succ child => congrArg Normal.succ (Normal.normalize_quote_rename d rename env child)
  | .neutral code => Neutral.normalize_quote_rename d rename env code
termination_by normal => sizeOf normal

theorem Neutral.normalize_quote_rename (d : Nat) {a b c : Nat}
    (rename : Renaming a b) (env : NormalEnv b c) :
    ∀ code : Neutral a, ((code.rename rename).quote d).normalizeWith env =
      (code.quote d).normalizeWith (fun name => env (rename name))
  | .var _ => rfl
  | .stopped input atZero method => by
    simp only [Neutral.rename, Neutral.quote, Source.normalizeWith,
      Neutral.normalize_quote_rename d rename env input,
      Normal.normalize_quote_rename d rename env atZero,
      Normal.normalize_quote_rename d rename.lift env.lift method,
      Normal.normalize_quote_rename d rename.lift (bind env _ _) method,
      NormalEnv.lift_precompose, NormalEnv.bind_precompose]
termination_by code => sizeOf code

end

mutual

private theorem Normal.normalize_quote_dimension (env : NormalEnv a target)
    (d e : Nat) : ∀ normal : Normal a,
    (normal.quote d).normalizeWith env = (normal.quote e).normalizeWith env
  | .zero => rfl
  | .succ child => congrArg Normal.succ (Normal.normalize_quote_dimension env d e child)
  | .neutral code => Neutral.normalize_quote_dimension env d e code
termination_by normal => sizeOf normal

private theorem Neutral.normalize_quote_dimension (env : NormalEnv a target)
    (d e : Nat) : ∀ code : Neutral a,
    (code.quote d).normalizeWith env = (code.quote e).normalizeWith env
  | .var _ => rfl
  | .stopped input atZero method => by
    simp only [Neutral.quote, Source.normalizeWith,
      Neutral.normalize_quote_dimension env d e input,
      Normal.normalize_quote_dimension env d e atZero,
      Normal.normalize_quote_dimension env.lift d e method,
      Normal.normalize_quote_dimension (bind env _ _) d e method]
termination_by code => sizeOf code

end

private theorem NormalEnv.substitute_lift (first : NormalEnv a b) (next : NormalEnv b c) :
    (fun name => (first.lift name).substitute next.lift) =
      NormalEnv.lift (fun name => (first name).substitute next) := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  change (((first old).rename (weaken b)).quote 0).normalizeWith next.lift =
    (((first old).quote 0).normalizeWith next).rename (weaken c)
  rw [Normal.normalize_quote_rename, Source.normalizeWith_rename]
  rfl

private theorem NormalEnv.substitute_bind (first : NormalEnv a b) (next : NormalEnv b c) (p result : Normal c) :
    (fun name => (first.lift name).substitute (bind next p result)) =
      bind (fun name => (first name).substitute next) p result := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  change (((first old).rename (weaken b)).quote 0).normalizeWith (bind next p result) =
    ((first old).quote 0).normalizeWith next
  rw [Normal.normalize_quote_rename]
  rfl

private theorem Normal.substitute_addOffset (base : Normal a) (env : NormalEnv a b) (offset : Nat) :
    (base.addOffset offset).substitute env = (base.substitute env).addOffset offset := by
  induction offset with
  | zero => rfl
  | succ _ ih => exact congrArg Normal.succ ih

private theorem Normal.substitute_ofAffine (first : NormalEnv a b) (next : NormalEnv b c) (form : Affine a) :
    (Normal.ofAffine first form).substitute next =
      Normal.ofAffine (fun name => (first name).substitute next) form := by
  cases form <;> simp [Normal.ofAffine, Normal.substitute_addOffset]
  rfl

private theorem Normal.substitute_eliminate (env : NormalEnv a b)
    (atZero : Normal a) (method : Normal (a + 2)) (original : Normal a → Normal a → Normal a)
    (mappedMethod : Normal (b + 2)) (mapped : Normal b → Normal b → Normal b)
    (methodLift : method.substitute env.lift = mappedMethod)
    (methodBind : ∀ p result, method.substitute (bind env p result) = mapped p result)
    (commutes : ∀ p result, (original p result).substitute env =
      mapped (p.substitute env) (result.substitute env)) :
    ∀ input : Normal a, (Normal.eliminate atZero method original input).substitute env =
      Normal.eliminate (atZero.substitute env) mappedMethod mapped (input.substitute env)
  | .zero => rfl
  | .succ child => by
    have subSucc : (Normal.succ child).substitute env = .succ (child.substitute env) := rfl
    rw [Normal.eliminate, commutes, subSucc, Normal.eliminate,
      Normal.substitute_eliminate env atZero method original mappedMethod mapped methodLift methodBind commutes child]
  | .neutral code => by
    change Normal.eliminate (atZero.substitute env) (method.substitute env.lift)
        (fun p result => method.substitute (bind env p result)) ((Normal.neutral code).substitute env) = _
    rw [methodLift]
    exact congrArg (fun step => Normal.eliminate (atZero.substitute env) mappedMethod step
      ((Normal.neutral code).substitute env)) (funext fun p => funext (methodBind p))
termination_by input => sizeOf input

/-- Hereditary substitution fuses with evaluation on the nose. The
stored recursor methods use lifted substitution when quoted and
actual predecessor and result values when a formerly neutral cut fires. -/
theorem Source.normalizeWith_substitute :
    ∀ {d a b c : Nat} (term : Source d a) (first : NormalEnv a b) (next : NormalEnv b c),
      (term.normalizeWith first).substitute next =
        term.normalizeWith (fun name => (first name).substitute next)
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .zero, _, _ => rfl
  | _, _, _, _, .succ child, first, next =>
    congrArg Normal.succ (Source.normalizeWith_substitute child first next)
  | _, _, _, _, .annotated term _, first, next => Normal.substitute_ofAffine first next term.affineRead
  | _, _, _, _, .eliminate input atZero method, first, next => by
    simp only [Source.normalizeWith]
    rw [Normal.substitute_eliminate, Source.normalizeWith_substitute atZero first next,
      Source.normalizeWith_substitute input first next]
    · rw [Source.normalizeWith_substitute method first.lift next.lift, NormalEnv.substitute_lift]
    · intro p result
      rw [Source.normalizeWith_substitute method first.lift (bind next p result), NormalEnv.substitute_bind]
    · intro p result
      rw [Source.normalizeWith_substitute method (bind first p result) next]
      apply congrArg (fun env => method.normalizeWith env)
      funext name
      exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name
termination_by _ _ _ _ term _ _ => sizeOf term

theorem Source.normalize_substitute (term : Source d a) (env : NormalEnv a b) :
    term.normalize.substitute env = term.normalizeWith env :=
  term.normalizeWith_substitute Normal.variable env

theorem Normal.substitute_comp (normal : Normal a) (first : NormalEnv a b) (next : NormalEnv b c) :
    (normal.substitute first).substitute next =
      normal.substitute (fun name => (first name).substitute next) :=
  (normal.quote 0).normalizeWith_substitute first next

/-- Exact signed naturality after substituting ordinary normal arguments. -/
theorem Source.normalize_substitute_reindex (term : Source d a) (sub : BoundSides.CubeSub d e)
    (env : NormalEnv a b) :
    (term.reindex sub).normalize.substitute env = term.normalizeWith env := by
  rw [Source.normalize_substitute, Source.normalizeWith_reindex]

theorem Normal.substitute_quote (normal : Normal a) (env : NormalEnv a b) (d : Nat) :
    (normal.quote d).normalizeWith env = normal.substitute env :=
  Normal.normalize_quote_dimension env d 0 normal

end NatCubical.Glue.Sections.OpenNatElimination
