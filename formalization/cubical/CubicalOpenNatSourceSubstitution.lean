import CubicalOpenNatHereditarySubstitution

namespace NatCubical.Glue.Sections.OpenNatElimination

open RecursiveAnnotatedNat (Affine)

abbrev SourceEnv (d source target : Nat) := Fin source → Source d target

def Source.addOffset (base : Source d variables) : Nat → Source d variables
  | 0 => base
  | offset + 1 => .succ (base.addOffset offset)

def Source.ofAffine (env : SourceEnv d source target) : Affine source → Source d target
  | .constant offset => (.zero : Source d target).addOffset offset
  | .shifted name offset => (env name).addOffset offset

/-- Rename an input to a larger or contracted scope. Annotated affine terms
are expanded in that scope before a subsequent general ordinary substitution. -/
def Source.rename (rename : Renaming source target) : Source d source → Source d target
  | .var name => .var (rename name)
  | .zero => .zero
  | .succ child => .succ (child.rename rename)
  | .annotated term _ => Source.ofAffine (fun name => .var (rename name)) term.affineRead
  | .eliminate input atZero method =>
    .eliminate (input.rename rename) (atZero.rename rename) (method.rename rename.lift)

def SourceEnv.lift (env : SourceEnv d source target) : SourceEnv d (source + 2) (target + 2) :=
  bind (fun name => (env name).rename (fun old => old.succ.succ)) (.var 1) (.var 0)

/-- A simultaneous ordinary substitution of source terms. An affine
annotation is replaced by its scoped Nat expression. Arbitrary terms
may then take the place of the ordinary variables in that expression. -/
def Source.plug (env : SourceEnv d source target) : Source d source → Source d target
  | .var name => env name
  | .zero => .zero
  | .succ child => .succ (child.plug env)
  | .annotated term _ => Source.ofAffine env term.affineRead
  | .eliminate input atZero method =>
    .eliminate (input.plug env) (atZero.plug env) (method.plug env.lift)

private theorem Source.normalizeWith_addOffset (base : Source d source) (env : NormalEnv source target)
    (offset : Nat) : (base.addOffset offset).normalizeWith env = (base.normalizeWith env).addOffset offset := by
  induction offset with
  | zero => rfl
  | succ _ ih => exact congrArg Normal.succ ih

private theorem Source.normalizeWith_ofAffine (arguments : SourceEnv d a b)
    (values : NormalEnv b c) (form : Affine a) :
    (Source.ofAffine arguments form).normalizeWith values =
      Normal.ofAffine (fun name => (arguments name).normalizeWith values) form := by
  cases form <;> rw [Source.ofAffine, Source.normalizeWith_addOffset] <;> rfl

theorem Source.normalize_renamed :
    ∀ {d a b c : Nat} (term : Source d a) (rename : Renaming a b) (env : NormalEnv b c),
      (term.rename rename).normalizeWith env = term.normalizeWith (fun name => env (rename name))
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .zero, _, _ => rfl
  | _, _, _, _, .succ child, rename, env =>
    congrArg Normal.succ (Source.normalize_renamed child rename env)
  | _, _, _, _, .annotated term _, rename, env =>
    Source.normalizeWith_ofAffine (fun name => .var (rename name)) env term.affineRead
  | _, _, _, _, .eliminate input atZero method, rename, env => by
    simp only [Source.rename, Source.normalizeWith,
      Source.normalize_renamed input rename env, Source.normalize_renamed atZero rename env,
      Source.normalize_renamed method rename.lift env.lift, NormalEnv.lift_precompose,
      Source.normalize_renamed method rename.lift (bind env _ _), NormalEnv.bind_precompose]
termination_by _ _ _ _ term _ _ => sizeOf term

private theorem SourceEnv.normalize_lift (arguments : SourceEnv d a b) (values : NormalEnv b c) :
    (fun name => (arguments.lift name).normalizeWith values.lift) =
      NormalEnv.lift (fun name => (arguments name).normalizeWith values) := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  let rename : Renaming b (b+2) := fun index => index.succ.succ
  let weaken : Renaming c (c+2) := fun index => index.succ.succ
  change ((arguments old).rename rename).normalizeWith values.lift =
    ((arguments old).normalizeWith values).rename weaken
  rw [Source.normalize_renamed, Source.normalizeWith_rename]
  rfl

private theorem SourceEnv.normalize_bind (arguments : SourceEnv d a b) (values : NormalEnv b c)
    (p result : Normal c) :
    (fun name => (arguments.lift name).normalizeWith (bind values p result)) =
      bind (fun name => (arguments name).normalizeWith values) p result := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  change ((arguments old).rename (fun index => index.succ.succ)).normalizeWith (bind values p result) =
    (arguments old).normalizeWith values
  rw [Source.normalize_renamed]
  rfl

/-- Normalize after substitution of raw terms, or evaluate those terms
first and pass their normal results to the original source. The output
codes are identical, including both methods of every stopped recursor. -/
theorem Source.normalize_plug :
    ∀ {d a b c : Nat} (term : Source d a) (arguments : SourceEnv d a b) (values : NormalEnv b c),
      (term.plug arguments).normalizeWith values =
        term.normalizeWith (fun name => (arguments name).normalizeWith values)
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .zero, _, _ => rfl
  | _, _, _, _, .succ child, arguments, values =>
    congrArg Normal.succ (Source.normalize_plug child arguments values)
  | _, _, _, _, .annotated term _, arguments, values => Source.normalizeWith_ofAffine arguments values term.affineRead
  | _, _, _, _, .eliminate input atZero method, arguments, values => by
    simp only [Source.plug, Source.normalizeWith,
      Source.normalize_plug input arguments values, Source.normalize_plug atZero arguments values,
      Source.normalize_plug method arguments.lift values.lift, SourceEnv.normalize_lift,
      Source.normalize_plug method arguments.lift (bind values _ _), SourceEnv.normalize_bind]
termination_by _ _ _ _ term _ _ => sizeOf term

/-- The term-side principal successor cut, with the predecessor and the
recursive call substituted into the original source method. -/
def Source.contractSuccessor (predecessor atZero : Source d a) (method : Source d (a+2)) : Source d a :=
  method.plug (bind Source.var predecessor (.eliminate predecessor atZero method))

theorem Source.normalize_contractSuccessor (predecessor atZero : Source d a) (method : Source d (a+2))
    (values : NormalEnv a b) :
    (Source.eliminate (.succ predecessor) atZero method).normalizeWith values =
      (Source.contractSuccessor predecessor atZero method).normalizeWith values := by
  rw [Source.normalize_eliminate_successor, Source.contractSuccessor, Source.normalize_plug]
  apply congrArg (fun env => method.normalizeWith env)
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

/-- The proof congruence generated by the two principal cuts and the
affine reading of a checked annotation, closed under source substitutions. -/
inductive Conversion (d : Nat) : {scope : Nat} → Source d scope → Source d scope → Prop
  | refl (term : Source d scope) : Conversion d term term
  | symm : Conversion d first next → Conversion d next first
  | trans : Conversion d first middle → Conversion d middle next → Conversion d first next
  | succ : Conversion d first next → Conversion d (.succ first) (.succ next)
  | eliminate : Conversion d input nextInput → Conversion d atZero nextZero →
      Conversion d method nextMethod →
      Conversion d (.eliminate input atZero method) (.eliminate nextInput nextZero nextMethod)
  | annotation (term : RecursiveAnnotatedNat.Term scope d) (checked : term.symbolicCheck = true) :
      Conversion d (.annotated term checked) (Source.ofAffine Source.var term.affineRead)
  | zeroCut (atZero : Source d scope) (method : Source d (scope+2)) :
      Conversion d (.eliminate .zero atZero method) atZero
  | successorCut (predecessor atZero : Source d scope) (method : Source d (scope+2)) :
      Conversion d (.eliminate (.succ predecessor) atZero method) (Source.contractSuccessor predecessor atZero method)
  | plug (arguments : SourceEnv d source target)
      (equation : Conversion d (scope := source) first next) :
      Conversion d (first.plug arguments) (next.plug arguments)

/-- The interpretation respects the generating syntactic equations and
every enclosing ordinary substitution, at the level of normal codes. -/
theorem Conversion.normalizeWith (equation : Conversion d (scope := source) first next)
    (values : NormalEnv source target) : first.normalizeWith values = next.normalizeWith values := by
  induction equation generalizing target with
  | refl => rfl
  | symm _ equal => exact (equal values).symm
  | trans _ _ firstEq nextEq => exact (firstEq values).trans (nextEq values)
  | succ _ equal => exact congrArg Normal.succ (equal values)
  | eliminate _ _ _ inputEq zeroEq methodEq =>
    simp only [Source.normalizeWith, inputEq values, zeroEq values, methodEq values.lift, methodEq (bind values _ _)]
  | annotation term _ =>
    simp only [Source.normalizeWith, Source.normalizeWith_ofAffine]
  | zeroCut => rfl
  | successorCut predecessor atZero method => exact Source.normalize_contractSuccessor predecessor atZero method values
  | plug arguments _ equal =>
    simpa only [Source.normalize_plug] using equal (fun name => (arguments name).normalizeWith values)

theorem Conversion.normalize (equation : Conversion d (scope := source) first next) :
    first.normalize = next.normalize :=
  equation.normalizeWith Normal.variable

namespace Example

private def pred : Source 0 1 := .var 0
private def method : Source 0 3 := .succ (.var 0)

#guard ((Source.contractSuccessor pred .zero method).normalize.eval (fun _ => 5)) == 6
#guard ((Source.eliminate (.succ pred) .zero method).normalize.eval (fun _ => 5)) == 6

end Example
end NatCubical.Glue.Sections.OpenNatElimination
