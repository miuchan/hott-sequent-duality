import CubicalSymbolicNatSubstitution

namespace NatCubical.Glue.Sections.OpenNatElimination

open RecursiveAnnotatedNat (Environment Affine)
open BoundSides (CubeSub)

abbrev Renaming (source target : Nat) := Fin source → Fin target

/-- The newest ordinary variable is the recursive result. The next
one is the predecessor. The previous scope begins at index two. -/
def bind (env : Fin variables → α) (predecessor result : α) : Fin (variables+2) → α :=
  Fin.cases result (Fin.cases predecessor env)

def Renaming.lift (rename : Renaming source target) : Renaming (source+2) (target+2) :=
  bind (fun name => (rename name).succ.succ) 1 0

private theorem bind_natural (env : Fin source → α) (map : α → β) (predecessor result : α) :
    (fun name => map (bind env predecessor result name)) =
      bind (fun name => map (env name)) (map predecessor) (map result) := by
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

private theorem bind_rename (rename : Renaming source target) (env : Environment target)
    (predecessor result : Nat) :
    (fun name => bind env predecessor result (rename.lift name)) =
      bind (fun name => env (rename name)) predecessor result := by
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

/-- Nat-valued primitive recursion over an ordinary scoped context.
Certified affine Nat atoms may contain recursively checked cubical boxes. -/
inductive Source (dimension : Nat) : Nat → Type
  | var : Fin variables → Source dimension variables
  | zero : Source dimension variables
  | succ : Source dimension variables → Source dimension variables
  | annotated (term : RecursiveAnnotatedNat.Term variables dimension)
      (valid : term.symbolicCheck = true) : Source dimension variables
  | eliminate (input zero : Source dimension variables)
      (method : Source dimension (variables+2)) : Source dimension variables

def Source.eval (env : Environment variables) : Source d variables → Nat
  | .var name => env name
  | .zero => 0
  | .succ predecessor => predecessor.eval env + 1
  | .annotated term _ => term.read env
  | .eliminate input atZero method =>
    Nat.rec (atZero.eval env) (fun p result => method.eval (bind env p result)) (input.eval env)

mutual

inductive Normal : Nat → Type
  | zero : Normal variables
  | succ : Normal variables → Normal variables
  | neutral : Neutral variables → Normal variables

/-- A neutral eliminator retains the neutral scrutinee and both methods
in their original scopes. The recursive method is in the two-slot extension. -/
inductive Neutral : Nat → Type
  | var : Fin variables → Neutral variables
  | stopped (input : Neutral variables) (zero : Normal variables)
      (method : Normal (variables+2)) : Neutral variables

end

mutual

def Normal.rename (rename : Renaming source target) : Normal source → Normal target
  | .zero => .zero
  | .succ predecessor => .succ (predecessor.rename rename)
  | .neutral neutral => .neutral (neutral.rename rename)

def Neutral.rename (rename : Renaming source target) : Neutral source → Neutral target
  | .var name => .var (rename name)
  | .stopped input zero method =>
    .stopped (input.rename rename) (zero.rename rename) (method.rename rename.lift)

end

mutual

def Normal.eval (env : Environment variables) : Normal variables → Nat
  | .zero => 0
  | .succ predecessor => predecessor.eval env + 1
  | .neutral neutral => neutral.eval env

def Neutral.eval (env : Environment variables) : Neutral variables → Nat
  | .var name => env name
  | .stopped input zero method =>
    Nat.rec (zero.eval env) (fun p result => method.eval (bind env p result)) (input.eval env)

end

mutual

theorem Normal.eval_rename : ∀ {source target} (normal : Normal source) (rename : Renaming source target)
    (env : Environment target), (normal.rename rename).eval env = normal.eval (fun name => env (rename name))
  | _, _, .zero, _, _ => rfl
  | _, _, .succ child, rename, env => congrArg Nat.succ (Normal.eval_rename child rename env)
  | _, _, .neutral neutral, rename, env => Neutral.eval_rename neutral rename env
termination_by _ _ normal _ _ => sizeOf normal

theorem Neutral.eval_rename : ∀ {source target} (neutral : Neutral source) (rename : Renaming source target)
    (env : Environment target), (neutral.rename rename).eval env = neutral.eval (fun name => env (rename name))
  | _, _, .var _, _, _ => rfl
  | _, _, .stopped input zero method, rename, env => by
    simp only [Neutral.rename, Neutral.eval, Neutral.eval_rename input rename env, Normal.eval_rename zero rename env]
    congr 1
    funext p result
    rw [Normal.eval_rename method rename.lift, bind_rename]
termination_by _ _ neutral _ _ => sizeOf neutral

end

abbrev NormalEnv (source target : Nat) := Fin source → Normal target

def Normal.variable (name : Fin variables) : Normal variables := .neutral (.var name)

def NormalEnv.lift (env : NormalEnv source target) : NormalEnv (source+2) (target+2) :=
  bind (fun name => (env name).rename (fun index => index.succ.succ)) (.variable 1) (.variable 0)

def NormalEnv.interpret (env : NormalEnv source target) (values : Environment target) : Environment source :=
  fun name => (env name).eval values

theorem NormalEnv.interpret_bind (env : NormalEnv source target) (values : Environment target)
    (p result : Normal target) :
    NormalEnv.interpret (bind env p result) values = bind (env.interpret values) (p.eval values) (result.eval values) :=
  bind_natural env (fun code => code.eval values) p result

theorem NormalEnv.interpret_lift (env : NormalEnv source target) (values : Environment target) (p result : Nat) :
    env.lift.interpret (bind values p result) = bind (env.interpret values) p result := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  change ((env old).rename (fun name => name.succ.succ)).eval (bind values p result) = (env old).eval values
  rw [Normal.eval_rename]
  rfl

def Normal.addOffset (base : Normal variables) : Nat → Normal variables
  | 0 => base
  | n+1 => .succ (base.addOffset n)

theorem Normal.eval_addOffset (base : Normal variables) (values : Environment variables) (offset : Nat) :
    (base.addOffset offset).eval values = base.eval values + offset := by
  induction offset with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

def Normal.ofAffine (env : NormalEnv source target) : Affine source → Normal target
  | .constant n => (.zero : Normal target).addOffset n
  | .shifted name offset => (env name).addOffset offset

theorem Normal.eval_ofAffine (env : NormalEnv source target) (values : Environment target) (form : Affine source) :
    (Normal.ofAffine env form).eval values = form.eval (env.interpret values) := by
  cases form <;> simp [Normal.ofAffine, Normal.eval_addOffset, Normal.eval, Affine.eval, NormalEnv.interpret]

/-- Compute exactly the written successor spine. A neutral tail needs
the already normalized methods in addition to the reusable success handler. -/
def Normal.eliminate (zero : Normal variables) (method : Normal (variables+2))
    (successor : Normal variables → Normal variables → Normal variables) : Normal variables → Normal variables
  | .zero => zero
  | .succ p => successor p (Normal.eliminate zero method successor p)
  | .neutral input => .neutral (.stopped input zero method)

theorem Normal.eval_eliminate (zero : Normal variables) (method : Normal (variables+2))
    (successor : Normal variables → Normal variables → Normal variables)
    (values : Environment variables) (step : Nat → Nat → Nat)
    (runMethod : ∀ p result, method.eval (bind values p result) = step p result)
    (runSuccessor : ∀ p result, (successor p result).eval values = step (p.eval values) (result.eval values)) :
    ∀ input : Normal variables,
      (Normal.eliminate zero method successor input).eval values =
        Nat.rec (zero.eval values) step (input.eval values)
  | .zero => rfl
  | .succ p => by
    simp only [Normal.eliminate, Normal.eval, runSuccessor,
      Normal.eval_eliminate zero method successor values step runMethod runSuccessor p]
  | .neutral input => by
    have agree : (fun p result => method.eval (bind values p result)) = step := funext fun p => funext (runMethod p)
    simp only [Normal.eliminate, Normal.eval, Neutral.eval, agree]
termination_by input => sizeOf input

/-- Open evaluation uses the same scoped method twice: once under fresh
variables to retain a stopped eliminator, and once with actual values
whenever a successor constructor is available. -/
def Source.normalizeWith (env : NormalEnv source target) : Source d source → Normal target
  | .var name => env name
  | .zero => .zero
  | .succ predecessor => .succ (predecessor.normalizeWith env)
  | .annotated term _ => Normal.ofAffine env term.affineRead
  | .eliminate input atZero method =>
    Normal.eliminate (atZero.normalizeWith env) (method.normalizeWith env.lift)
      (fun p result => method.normalizeWith (bind env p result)) (input.normalizeWith env)

def Source.normalize (term : Source d variables) : Normal variables :=
  term.normalizeWith Normal.variable

theorem Source.normalizeWith_sound : ∀ {source target} (term : Source d source)
    (env : NormalEnv source target) (values : Environment target),
    (term.normalizeWith env).eval values = term.eval (env.interpret values)
  | _, _, .var _, _, _ => rfl
  | _, _, .zero, _, _ => rfl
  | _, _, .succ child, env, values => congrArg Nat.succ (Source.normalizeWith_sound child env values)
  | _, _, .annotated term _, env, values =>
    (Normal.eval_ofAffine env values term.affineRead).trans (term.affineRead_eval _)
  | _, _, .eliminate input atZero method, env, values => by
    rw [Source.normalizeWith, Source.eval]
    rw [Normal.eval_eliminate _ _ _ values (fun p result => method.eval (bind (env.interpret values) p result))]
    · rw [Source.normalizeWith_sound atZero env values, Source.normalizeWith_sound input env values]
    · intro p result
      rw [Source.normalizeWith_sound method env.lift, NormalEnv.interpret_lift]
    · intro p result
      rw [Source.normalizeWith_sound method (bind env p result), NormalEnv.interpret_bind]
termination_by _ _ term _ _ => sizeOf term

theorem Source.normalize_sound (term : Source d variables) (values : Environment variables) :
    term.normalize.eval values = term.eval values :=
  term.normalizeWith_sound Normal.variable values

theorem Source.normalize_eliminate_zero (atZero : Source d source) (method : Source d (source+2))
    (env : NormalEnv source target) :
    (Source.eliminate .zero atZero method).normalizeWith env = atZero.normalizeWith env := rfl

theorem Source.normalize_eliminate_successor (predecessor atZero : Source d source)
    (method : Source d (source+2)) (env : NormalEnv source target) :
    (Source.eliminate (.succ predecessor) atZero method).normalizeWith env =
      method.normalizeWith (bind env (predecessor.normalizeWith env)
        ((Source.eliminate predecessor atZero method).normalizeWith env)) := rfl

mutual

def Normal.quote (d : Nat) : Normal variables → Source d variables
  | .zero => .zero
  | .succ child => .succ (child.quote d)
  | .neutral neutral => neutral.quote d

def Neutral.quote (d : Nat) : Neutral variables → Source d variables
  | .var name => .var name
  | .stopped input atZero method => .eliminate (input.quote d) (atZero.quote d) (method.quote d)

end

mutual

theorem Normal.eval_quote (d : Nat) (values : Environment variables) :
    ∀ normal : Normal variables, (normal.quote d).eval values = normal.eval values
  | .zero => rfl
  | .succ child => congrArg Nat.succ (Normal.eval_quote d values child)
  | .neutral neutral => Neutral.eval_quote d values neutral
termination_by normal => sizeOf normal

theorem Neutral.eval_quote (d : Nat) (values : Environment variables) :
    ∀ neutral : Neutral variables, (neutral.quote d).eval values = neutral.eval values
  | .var _ => rfl
  | .stopped input atZero method => by
    simp only [Neutral.quote, Source.eval, Neutral.eval, Neutral.eval_quote d values input,
      Normal.eval_quote d values atZero]
    congr 1
    funext p result
    exact Normal.eval_quote d (bind values p result) method
termination_by neutral => sizeOf neutral

end

private theorem NormalEnv.lift_variables (variables : Nat) :
    NormalEnv.lift (Normal.variable : NormalEnv variables variables) =
      (Normal.variable : NormalEnv (variables+2) (variables+2)) := by
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

mutual

/-- Reading back a well-scoped normal code and then normalizing it is exact. -/
theorem Normal.quote_normalize (d : Nat) :
    ∀ {variables} (normal : Normal variables), (normal.quote d).normalize = normal
  | _, .zero => rfl
  | _, .succ child => congrArg Normal.succ (Normal.quote_normalize d child)
  | _, .neutral neutral => Neutral.quote_normalize d neutral
termination_by _ normal => sizeOf normal

theorem Neutral.quote_normalize (d : Nat) :
    ∀ {variables} (neutral : Neutral variables), (neutral.quote d).normalize = .neutral neutral
  | _, .var _ => rfl
  | variables, .stopped input atZero method => by
    simp only [Neutral.quote, Source.normalize, Source.normalizeWith, NormalEnv.lift_variables]
    rw [← Source.normalize, ← Source.normalize, ← Source.normalize, Neutral.quote_normalize d input,
      Normal.quote_normalize d atZero, Normal.quote_normalize d method]
    rfl
termination_by _ neutral => sizeOf neutral

end

/-- Hereditary substitution rebuilds stopped eliminators, so a formerly
neutral scrutinee can now run its stored methods. -/
def Normal.substitute (normal : Normal source) (env : NormalEnv source target) : Normal target :=
  (normal.quote 0).normalizeWith env

theorem Normal.eval_substitute (normal : Normal source) (env : NormalEnv source target)
    (values : Environment target) :
    (normal.substitute env).eval values = normal.eval (env.interpret values) :=
  ((normal.quote 0).normalizeWith_sound env values).trans (Normal.eval_quote 0 _ normal)

theorem Normal.substitute_identity (normal : Normal variables) :
    normal.substitute Normal.variable = normal :=
  normal.quote_normalize 0

theorem Source.eval_rebuild (term : Source d source) (env : NormalEnv source target)
    (values : Environment target) :
    (term.normalize.substitute env).eval values = term.eval (env.interpret values) :=
  (term.normalize.eval_substitute env values).trans (term.normalize_sound _)

def Source.reindex (sub : CubeSub d e) : Source d variables → Source e variables
  | .var name => .var name
  | .zero => .zero
  | .succ child => .succ (child.reindex sub)
  | .annotated term good => .annotated (term.reindex sub) (term.symbolicCheck_reindex sub good)
  | .eliminate input atZero method =>
    .eliminate (input.reindex sub) (atZero.reindex sub) (method.reindex sub)

theorem affineRead_reindex (term : RecursiveAnnotatedNat.Term variables d) (sub : CubeSub d e) :
    (term.reindex sub).affineRead = term.affineRead := by
  apply (Affine.eq_iff_all _ _).mpr
  intro values
  rw [RecursiveAnnotatedNat.Term.affineRead_eval, RecursiveAnnotatedNat.Term.affineRead_eval,
    RecursiveAnnotatedNat.Term.read_reindex]

/-- All signed cube reindexings of checked annotated atoms preserve the
ordinary normal code, including retained methods of a stopped eliminator. -/
theorem Source.normalizeWith_reindex : ∀ {d e source target} (term : Source d source)
    (sub : CubeSub d e) (env : NormalEnv source target),
    (term.reindex sub).normalizeWith env = term.normalizeWith env
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .zero, _, _ => rfl
  | _, _, _, _, .succ child, sub, env =>
    congrArg Normal.succ (Source.normalizeWith_reindex child sub env)
  | _, _, _, _, .annotated term _, sub, env =>
    congrArg (Normal.ofAffine env) (affineRead_reindex term sub)
  | _, _, _, _, .eliminate input atZero method, sub, env => by
    simp only [Source.reindex, Source.normalizeWith,
      Source.normalizeWith_reindex input sub env,
      Source.normalizeWith_reindex atZero sub env,
      Source.normalizeWith_reindex method sub env.lift,
      Source.normalizeWith_reindex method sub (bind env _ _)]
termination_by _ _ _ _ term _ _ => sizeOf term

theorem Source.normalize_reindex (term : Source d variables) (sub : CubeSub d e) :
    (term.reindex sub).normalize = term.normalize :=
  term.normalizeWith_reindex sub Normal.variable

theorem Neutral.closed_impossible : Neutral 0 → False
  | .var name => Fin.elim0 name
  | .stopped input _ _ => Neutral.closed_impossible input

theorem Normal.closed_numeral :
    ∀ normal : Normal 0, normal = (Normal.zero : Normal 0).addOffset (normal.eval Fin.elim0)
  | .zero => rfl
  | .succ child => congrArg Normal.succ (Normal.closed_numeral child)
  | .neutral stuck => (stuck.closed_impossible).elim

theorem Source.closed_canonicity (term : Source d 0) :
    term.normalize = (Normal.zero : Normal 0).addOffset (term.eval Fin.elim0) := by
  have closed := term.normalize.closed_numeral
  rwa [term.normalize_sound Fin.elim0] at closed

namespace Examples

private def checkedInput : RecursiveAnnotatedNat.Term 1 1 :=
  .comp (.var 0) (.cons (.literal 0 true) (.var 0) .nil)

private def method : Source 1 3 :=
  .eliminate (.var 1) (.succ (.var 0)) (.succ (.var 0))

private def source : Source 1 1 :=
  .eliminate (.annotated checkedInput (by rfl)) .zero method

private def valueThree : NormalEnv 1 0 := fun _ => (.zero : Normal 0).addOffset 3

theorem stopped_retains_methods : source.normalize =
    .neutral (.stopped (.var 0) .zero
      (.neutral (.stopped (.var 1) (.succ (.variable 0)) (.succ (.variable 0))))) := rfl

theorem substitution_restarts : source.normalize.substitute valueThree = (.zero : Normal 0).addOffset 6 :=
  rfl

theorem reversal_preserves_stopped :
    (source.reindex (fun _ => .literal 0 false : CubeSub 1 1)).normalize = source.normalize :=
  source.normalize_reindex _

#guard source.normalize.eval (fun _ => 4) == 10
#guard (source.normalize.substitute valueThree).eval Fin.elim0 == 6

end Examples

end NatCubical.Glue.Sections.OpenNatElimination
