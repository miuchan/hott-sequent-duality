import CubicalOpenNatSourceSubstitutionComposition

namespace NatCubical.Glue.Sections.OpenNatElimination

mutual

theorem Normal.quote_rename (d : Nat) (rename : Renaming a b) :
    ∀ normal : Normal a, (normal.rename rename).quote d = (normal.quote d).rename rename
  | .zero => rfl
  | .succ child => congrArg Source.succ (Normal.quote_rename d rename child)
  | .neutral code => Neutral.quote_rename d rename code
termination_by normal => sizeOf normal

theorem Neutral.quote_rename (d : Nat) (rename : Renaming a b) :
    ∀ code : Neutral a, (code.rename rename).quote d = (code.quote d).rename rename
  | .var _ => rfl
  | .stopped input atZero method => by
    simp only [Neutral.rename, Neutral.quote, Source.rename, Neutral.quote_rename d rename input,
      Normal.quote_rename d rename atZero, Normal.quote_rename d rename.lift method]
termination_by code => sizeOf code

end

mutual

theorem Normal.quote_plug_variables (d : Nat) :
    ∀ normal : Normal a, (normal.quote d).plug Source.var = normal.quote d
  | .zero => rfl
  | .succ child => congrArg Source.succ (Normal.quote_plug_variables d child)
  | .neutral code => Neutral.quote_plug_variables d code
termination_by normal => sizeOf normal

theorem Neutral.quote_plug_variables (d : Nat) :
    ∀ code : Neutral a, (code.quote d).plug Source.var = code.quote d
  | .var _ => rfl
  | .stopped input atZero method => by
    simp only [Neutral.quote, Source.plug, SourceEnv.lift_var, Neutral.quote_plug_variables d input,
      Normal.quote_plug_variables d atZero, Normal.quote_plug_variables d method]
termination_by code => sizeOf code

end

private theorem NormalEnv.quote_lift (env : NormalEnv a b) (d : Nat) :
    SourceEnv.lift (fun name => (env name).quote d) = (fun name => (env.lift name).quote d) := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  exact (Normal.quote_rename d _ (env old)).symm

private theorem Source.quote_ofAffine (env : NormalEnv a b) (d : Nat)
    (form : RecursiveAnnotatedNat.Affine a) :
    (Normal.ofAffine env form).quote d = Source.ofAffine (fun name => (env name).quote d) form := by
  have offset (base : Normal b) (n : Nat) : (base.addOffset n).quote d = (base.quote d).addOffset n := by
    induction n with
    | zero => rfl
    | succ _ ih => exact congrArg Source.succ ih
  cases form <;> exact offset _ _

private theorem NormalEnv.quote_lift_bind (env : NormalEnv a b) (d : Nat)
    (predecessor result : Normal b) :
    (fun name => ((env.lift name).quote d).plug (bind Source.var (predecessor.quote d) (result.quote d))) =
      fun name => (bind env predecessor result name).quote d := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  let weaken : Renaming b (b+2) := fun index => index.succ.succ
  change (((env old).rename weaken).quote d).plug
      (bind Source.var (predecessor.quote d) (result.quote d)) = (env old).quote d
  rw [Normal.quote_rename, Source.plug_rename]
  exact Normal.quote_plug_variables d (env old)

private theorem Normal.eliminate_conversion (d : Nat)
    (atZero : Normal scope) (method : Normal (scope+2)) (step : Normal scope → Normal scope → Normal scope)
    (stepEq : ∀ predecessor result : Normal scope,
      Conversion d
        ((method.quote d).plug (bind Source.var (predecessor.quote d) (result.quote d)))
        ((step predecessor result).quote d)) :
    ∀ input : Normal scope, Conversion d (Source.eliminate (input.quote d) (atZero.quote d) (method.quote d))
      ((Normal.eliminate atZero method step input).quote d)
  | .zero => .zeroCut _ _
  | .succ predecessor => by
    let result := Normal.eliminate atZero method step predecessor
    have recurse := Normal.eliminate_conversion d atZero method step stepEq predecessor
    let arguments := bind Source.var (predecessor.quote d)
      (Source.eliminate (predecessor.quote d) (atZero.quote d) (method.quote d))
    let normalized := bind Source.var (predecessor.quote d) (result.quote d)
    have agree : ∀ name, Conversion d (arguments name) (normalized name) := by
      intro name
      exact Fin.cases recurse (Fin.cases (.refl _) (fun _ => .refl _)) name
    exact .trans (.successorCut _ _ _)
      (.trans (Conversion.plug_congr (method.quote d) agree) (stepEq predecessor result))
  | .neutral _ => .refl _
termination_by input => sizeOf input

/-- Reconstruction is validated by the source equations themselves,
even after evaluation in an arbitrary ordinary normal environment. -/
theorem Source.conversion_normalizeWith :
    ∀ {d a b : Nat} (term : Source d a) (env : NormalEnv a b),
      Conversion d (term.plug (fun name => (env name).quote d)) ((term.normalizeWith env).quote d)
  | _, _, _, .var _, _ => .refl _
  | _, _, _, .zero, _ => .refl _
  | _, _, _, .succ child, env => .succ (Source.conversion_normalizeWith child env)
  | d, _, _, .annotated term _, env => by
    rw [Source.plug, Source.normalizeWith, Source.quote_ofAffine]
    exact .refl _
  | d, _, _, .eliminate input atZero method, env => by
    simp only [Source.plug, Source.normalizeWith, NormalEnv.quote_lift]
    have body := Source.conversion_normalizeWith method env.lift
    apply Conversion.trans (Conversion.eliminate (Source.conversion_normalizeWith input env)
      (Source.conversion_normalizeWith atZero env) body)
    apply Normal.eliminate_conversion
    intro predecessor result
    have equation := Conversion.plug (bind Source.var (predecessor.quote d) (result.quote d)) body
    rw [Source.plug_comp, NormalEnv.quote_lift_bind] at equation
    exact equation.symm.trans (Source.conversion_normalizeWith method (bind env predecessor result))
termination_by _ _ _ term _ => sizeOf term

theorem Source.conversion_quote_normalize (term : Source d scope) :
    Conversion d term (term.normalize.quote d) :=
  (Conversion.plug_identity term).trans (term.conversion_normalizeWith Normal.variable)

/-- The finite readback characterizes the generated conversion, including
contractions under ordinary substitutions. -/
theorem Conversion.iff_normalize (first next : Source d scope) :
    Conversion d first next ↔ first.normalize = next.normalize := by
  constructor
  · exact Conversion.normalize
  · intro same
    exact first.conversion_quote_normalize.trans (same ▸ next.conversion_quote_normalize.symm)

end NatCubical.Glue.Sections.OpenNatElimination
