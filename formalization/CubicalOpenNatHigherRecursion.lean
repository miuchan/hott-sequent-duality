import CubicalOpenNatStrongNormalization
import CubicalOpenNatCodeComparison
import CubicalHigherRecursionNormalReindex

namespace NatCubical.OpenNatHigherRecursion

open HigherRecursion (Ty Var)
open HigherRecursion (Term)

abbrev Source := Glue.Sections.OpenNatElimination.Source
abbrev SourceEnv := Glue.Sections.OpenNatElimination.SourceEnv

/-- A scoped first-order context is the telescope with one Nat
declaration for each ordinary index. -/
def telescope : Nat → List Ty
  | 0 => []
  | size + 1 => .nat :: telescope size

def indexVar : ∀ {scope}, Fin scope → Var (telescope scope) .nat
  | 0, index => Fin.elim0 index
  | _ + 1, index => Fin.cases .here (fun prior => .there (indexVar prior)) index

/-- Keep the actual checked annotation. The successor case is a function
of the predecessor and then a function of the recursive result. -/
def embed {d : Nat} : ∀ {scope}, Source d scope → Term (telescope scope) d .nat
  | _, .var index => .var (indexVar index)
  | _, .zero => .zero
  | _, .succ prior => .succ (embed prior)
  | _, .annotated code checked => .annotated code checked (fun index => .var (indexVar index))
  | _, .eliminate input atZero method =>
    .eliminate (embed input) (embed atZero) (.lam (.lam (embed method)))
termination_by structural _ source => source

theorem embed_reindex (sub : BoundSides.CubeSub d e) :
    ∀ {scope} (source : Source d scope), embed (source.reindex sub) = (embed source).reindex sub
  | _, .var _ => rfl
  | _, .zero => rfl
  | _, .succ prior => congrArg Term.succ (embed_reindex sub prior)
  | _, .annotated _ _ => rfl
  | _, .eliminate input atZero method => by
    simp only [Glue.Sections.OpenNatElimination.Source.reindex, embed, Term.reindex,
      embed_reindex sub input, embed_reindex sub atZero, embed_reindex sub method]
    rfl
termination_by structural _ source => source

private theorem embed_offset (source : Source d scope) (n : Nat) :
    embed (source.addOffset n) = (embed source).addOffset n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.succ ih

private theorem embed_affine (env : SourceEnv d a b) (form : Glue.Sections.RecursiveAnnotatedNat.Affine a) :
    embed (Glue.Sections.OpenNatElimination.Source.ofAffine env form) =
      Term.ofAffine (fun index => embed (env index)) form := by
  cases form <;> simp only [Glue.Sections.OpenNatElimination.Source.ofAffine, Term.ofAffine, embed_offset, embed]

private theorem map_lam {first next : Term (A :: Γ) d B} (steps : HigherRecursion.Steps first next) :
    HigherRecursion.Steps (.lam first) (.lam next) :=
  steps.lift Term.lam (fun move => SimpleFunctions.ReductionPath.single (.lam move))

private theorem map_succ {first next : Term Γ d .nat} (steps : HigherRecursion.Steps first next) :
    HigherRecursion.Steps (.succ first) (.succ next) :=
  steps.lift Term.succ (fun move => SimpleFunctions.ReductionPath.single (.succ move))

private theorem map_eliminate {first next : Term Γ d .nat} {firstZero nextZero : Term Γ d A}
    {firstMethod nextMethod : Term Γ d (.arrow .nat (.arrow A A))}
    (input : HigherRecursion.Steps first next) (atZero : HigherRecursion.Steps firstZero nextZero)
    (method : HigherRecursion.Steps firstMethod nextMethod) :
    HigherRecursion.Steps (.eliminate first firstZero firstMethod) (.eliminate next nextZero nextMethod) :=
  (input.lift (fun t => Term.eliminate t firstZero firstMethod)
    (fun move => SimpleFunctions.ReductionPath.single (.eliminateInput _ _ move))).trans
    ((atZero.lift (fun t => Term.eliminate next t firstMethod)
      (fun move => SimpleFunctions.ReductionPath.single (.eliminateZero _ _ move))).trans
      (method.lift (fun t => Term.eliminate next nextZero t)
        (fun move => SimpleFunctions.ReductionPath.single (.eliminateMethod _ _ move))))

private theorem map_offset {first next : Term Γ d .nat} (path : HigherRecursion.Steps first next) (n : Nat) :
    HigherRecursion.Steps (first.addOffset n) (next.addOffset n) := by
  induction n with
  | zero => exact path
  | succ n ih => exact map_succ ih

private theorem map_affine {first next : Fin arity → Term Γ d .nat}
    (related : ∀ index, HigherRecursion.Steps (first index) (next index))
    (form : Glue.Sections.RecursiveAnnotatedNat.Affine arity) :
    HigherRecursion.Steps (Term.ofAffine first form) (Term.ofAffine next form) := by
  cases form with
  | constant _ => exact .refl _
  | shifted index offset => exact map_offset (related index) offset

private abbrev liftNames (names : HigherRecursion.Renaming (telescope a) (telescope b)) :
    HigherRecursion.Renaming (telescope (a+2)) (telescope (b+2)) :=
  HigherRecursion.Renaming.lift (A := .nat) (HigherRecursion.Renaming.lift (A := .nat) names)

private theorem rename_lift_match {a b : Nat} {rename : Glue.Sections.OpenNatElimination.Renaming a b}
    {names : HigherRecursion.Renaming (telescope a) (telescope b)}
    (agree : ∀ index, names (indexVar index) = indexVar (rename index)) :
    ∀ index : Fin (a+2), liftNames names (indexVar index) = indexVar (rename.lift index) :=
  Fin.cases rfl (Fin.cases rfl (fun old => congrArg (fun name => Var.there (Var.there name)) (agree old)))

/-- The first-order renaming has already expanded a checked annotation.
The target first renames its actual arguments and then unfolds that
annotation in the compatible relation. -/
theorem embed_rename_steps {d : Nat} :
    ∀ {a b} (source : Source d a) (rename : Glue.Sections.OpenNatElimination.Renaming a b)
      (names : HigherRecursion.Renaming (telescope a) (telescope b)),
      (∀ index, names (indexVar index) = indexVar (rename index)) →
      HigherRecursion.Steps ((embed source).rename names) (embed (source.rename rename))
  | _, _, .var index, rename, names, agree => by
    simp only [embed, Term.rename, agree index, Glue.Sections.OpenNatElimination.Source.rename]
    exact .refl _
  | _, _, .zero, _, _, _ => .refl _
  | _, _, .succ prior, rename, names, agree => map_succ (embed_rename_steps prior rename names agree)
  | _, _, .annotated code checked, rename, names, agree => by
    simp only [embed, Term.rename, Glue.Sections.OpenNatElimination.Source.rename,
      embed_affine, agree]
    apply SimpleFunctions.ReductionPath.single
    exact HigherRecursion.Step.annotation code checked _
  | _, _, .eliminate input atZero method, rename, names, agree => by
    simp only [embed, Term.rename, Glue.Sections.OpenNatElimination.Source.rename]
    exact map_eliminate (embed_rename_steps input rename names agree)
      (embed_rename_steps atZero rename names agree)
      (map_lam (map_lam (embed_rename_steps method rename.lift (liftNames names) (rename_lift_match agree))))
termination_by structural _ _ source _ _ _ => source

private abbrev liftEnvironment (env : HigherRecursion.Environment (telescope a) (telescope b) d) :
    HigherRecursion.Environment (telescope (a+2)) (telescope (b+2)) d :=
  HigherRecursion.Environment.lift (A := .nat) (HigherRecursion.Environment.lift (A := .nat) env)

private theorem rename_steps {first next : Term Γ d A} (path : HigherRecursion.Steps first next)
    (names : HigherRecursion.Renaming Γ Δ) :
    HigherRecursion.Steps (first.rename names) (next.rename names) :=
  path.lift (Term.rename names) (fun move => (move.parallel.rename names).steps)

private theorem plug_lift_match {a b d : Nat} {sourceEnv : SourceEnv d a b}
    {env : HigherRecursion.Environment (telescope a) (telescope b) d}
    (agree : ∀ index, HigherRecursion.Steps (env (indexVar index)) (embed (sourceEnv index))) :
    ∀ index : Fin (a+2),
      HigherRecursion.Steps (liftEnvironment env (indexVar index)) (embed (sourceEnv.lift index)) := by
  intro index
  refine Fin.cases (.refl _) (Fin.cases (.refl _) (fun previous => ?_)) index
  let weaken : HigherRecursion.Renaming (telescope b) (telescope (b+2)) :=
    fun name => .there (.there name)
  have first := rename_steps (Δ := telescope (b+1)) (agree previous) (fun name => Var.there name)
  have weakened := rename_steps (Δ := telescope (b+2)) first (fun name => Var.there name)
  have last := embed_rename_steps (sourceEnv previous) (fun i => i.succ.succ) weaken (fun _ => rfl)
  have renameEq := Term.rename_comp (embed (sourceEnv previous))
    (fun name => Var.there (B := Ty.nat) name) (fun name => Var.there (B := Ty.nat) name)
  exact weakened.trans (renameEq.symm ▸ last)

/-- Literal higher substitution keeps annotations. The reduction to the
first-order plug unfolds precisely the annotations eagerly processed by
the latter, including those in terms weakened under the two binders. -/
theorem embed_plug_steps {d : Nat} :
    ∀ {a b} (source : Source d a) (sourceEnv : SourceEnv d a b)
      (env : HigherRecursion.Environment (telescope a) (telescope b) d),
      (∀ index, HigherRecursion.Steps (env (indexVar index)) (embed (sourceEnv index))) →
      HigherRecursion.Steps ((embed source).subst env) (embed (source.plug sourceEnv))
  | _, _, .var index, _, _, agree => agree index
  | _, _, .zero, _, _, _ => .refl _
  | _, _, .succ prior, sourceEnv, env, agree => map_succ (embed_plug_steps prior sourceEnv env agree)
  | _, _, .annotated code checked, sourceEnv, env, agree => by
    simp only [embed, Term.subst, Glue.Sections.OpenNatElimination.Source.plug, embed_affine]
    exact (SimpleFunctions.ReductionPath.single (HigherRecursion.Step.annotation code checked
      (fun index => env (indexVar index)))).trans (map_affine agree code.affineRead)
  | _, _, .eliminate input atZero method, sourceEnv, env, agree => by
    simp only [embed, Term.subst, Glue.Sections.OpenNatElimination.Source.plug]
    exact map_eliminate (embed_plug_steps input sourceEnv env agree)
      (embed_plug_steps atZero sourceEnv env agree)
      (map_lam (map_lam (embed_plug_steps method sourceEnv.lift (liftEnvironment env) (plug_lift_match agree))))
termination_by structural _ _ source _ _ _ => source

private abbrev liftedSingle (p : Term (telescope scope) d .nat) :
    HigherRecursion.Environment (telescope (scope+2)) (telescope (scope+1)) d :=
  HigherRecursion.Environment.lift (A := .nat) (HigherRecursion.Environment.single p)

private def contractEnv (p r : Term (telescope scope) d .nat) :
    HigherRecursion.Environment (telescope (scope+2)) (telescope scope) d :=
  fun name => (liftedSingle p name).subst
    (HigherRecursion.Environment.single r)

private theorem contract_match (p r : Source d scope) :
    ∀ index : Fin (scope+2), contractEnv (embed p) (embed r) (indexVar index) =
      embed (Glue.Sections.OpenNatElimination.bind Glue.Sections.OpenNatElimination.Source.var p r index) := by
  intro index
  refine Fin.cases rfl (Fin.cases ?_ (fun old => rfl)) index
  change ((embed p).weaken (B := Ty.nat)).subst (HigherRecursion.Environment.single (embed r)) = embed p
  rw [Term.weaken, Term.subst_rename]
  exact (embed p).subst_identity

/-- A source successor cut is a higher-type successor cut followed by
two administrative beta contractions and the source's eager expansion. -/
theorem embed_successor_cut (predecessor atZero : Source d scope) (method : Source d (scope+2)) :
    HigherRecursion.Steps (embed (.eliminate (.succ predecessor) atZero method))
      (embed (Glue.Sections.OpenNatElimination.Source.contractSuccessor predecessor atZero method)) := by
  let recursive := embed (.eliminate predecessor atZero method)
  let body := embed method
  let actualPredecessor := embed predecessor
  have zero : HigherRecursion.Step (embed (.eliminate (.succ predecessor) atZero method))
      (.app (.app (.lam (.lam body)) actualPredecessor) recursive) := .successorCut _ _ _
  have first : HigherRecursion.Step (.app (.app (.lam (.lam body)) actualPredecessor) recursive)
      (.app (.lam (body.subst (liftedSingle actualPredecessor))) recursive) :=
    .appFun recursive (.beta (.lam body) actualPredecessor)
  have next : HigherRecursion.Step (.app (.lam (body.subst
      (liftedSingle actualPredecessor))) recursive)
      (body.subst (contractEnv actualPredecessor recursive)) := by
    have expansion : (body.subst (liftedSingle actualPredecessor)).subst
        (HigherRecursion.Environment.single recursive) = body.subst (contractEnv actualPredecessor recursive) :=
      body.subst_comp (liftedSingle actualPredecessor) (HigherRecursion.Environment.single recursive)
    rw [← expansion]
    exact .beta _ _
  have last := embed_plug_steps method
    (Glue.Sections.OpenNatElimination.bind Glue.Sections.OpenNatElimination.Source.var predecessor
      (.eliminate predecessor atZero method))
    (contractEnv actualPredecessor recursive) (fun index => (contract_match predecessor
      (.eliminate predecessor atZero method) index).symm ▸ .refl _)
  exact .more zero (.more first (.more next last))

/-- Every compatible first-order step, with the original annotations
retained in both endpoints, is an actual higher-calculus reduction path. -/
theorem embed_step {first next : Source d scope}
    (move : Glue.Sections.OpenNatElimination.Step d first next) :
    HigherRecursion.Steps (embed first) (embed next) := by
  induction move with
  | annotation code checked =>
    simp only [embed_affine, embed]
    exact .single (HigherRecursion.Step.annotation code checked _)
  | zeroCut atZero method => exact .single (.zeroCut (embed atZero) (.lam (.lam (embed method))))
  | successorCut predecessor atZero method => exact embed_successor_cut predecessor atZero method
  | succ _ ih => exact map_succ ih
  | eliminateInput _ _ _ ih => exact map_eliminate ih (.refl _) (.refl _)
  | eliminateZero _ _ _ ih => exact map_eliminate (.refl _) ih (.refl _)
  | eliminateMethod _ _ _ ih => exact map_eliminate (.refl _) (.refl _) (map_lam (map_lam ih))

theorem embed_steps {first next : Source d scope}
    (path : Glue.Sections.OpenNatElimination.Steps first next) :
    HigherRecursion.Steps (embed first) (embed next) :=
  path.lift embed embed_step

private def natConstructor : Term Γ d .nat → Bool
  | .zero | .succ _ => true
  | _ => false

private theorem eliminate_irreducible {input atZero : Term Γ d .nat}
    {method : Term Γ d (.arrow .nat (.arrow .nat .nat))}
    (stopped : natConstructor input = false)
    (inputNormal : HigherRecursion.Irreducible input)
    (zeroNormal : HigherRecursion.Irreducible atZero)
    (methodNormal : HigherRecursion.Irreducible method) :
    HigherRecursion.Irreducible (.eliminate input atZero method) := by
  intro result move
  cases move with
  | zeroCut => contradiction
  | successorCut => contradiction
  | eliminateInput _ _ step => exact inputNormal _ step
  | eliminateZero _ _ step => exact zeroNormal _ step
  | eliminateMethod _ _ step => exact methodNormal _ step

private theorem lam_irreducible {body : Term (A :: Γ) d B} (normal : HigherRecursion.Irreducible body) :
    HigherRecursion.Irreducible (.lam body) := by
  intro result move
  cases move with
  | lam step => exact normal _ step

/-- The embedding introduces no new redexes when all source cuts have
been eliminated, even in the two successor-method lambdas. -/
theorem embed_irreducible {d : Nat} :
    ∀ {scope} (source : Source d scope), Glue.Sections.OpenNatElimination.Irreducible source →
      HigherRecursion.Irreducible (embed source)
  | _, .var index, _ => by
    intro result move
    change HigherRecursion.Step (.var (indexVar index)) result at move
    cases move
  | _, .zero, _ => by
    intro result move
    change HigherRecursion.Step .zero result at move
    cases move
  | _, .succ prior, normal => by
    intro result move
    change HigherRecursion.Step (.succ (embed prior)) result at move
    cases move with
    | succ step => exact embed_irreducible prior (fun _ p => normal _ (.succ p)) _ step
  | _, .annotated code checked, normal => (normal _ (.annotation code checked)).elim
  | _, .eliminate input atZero method, normal => by
    simp only [embed]
    refine eliminate_irreducible ?_
      (embed_irreducible input (fun _ step => normal _ (.eliminateInput atZero method step)))
      (embed_irreducible atZero (fun _ step => normal _ (.eliminateZero input method step)))
      (lam_irreducible (lam_irreducible (embed_irreducible method
        (fun _ step => normal _ (.eliminateMethod input atZero step)))))
    cases input with
    | zero => exact (normal _ (.zeroCut atZero method)).elim
    | succ prior => exact (normal _ (.successorCut prior atZero method)).elim
    | var | annotated | eliminate => rfl
termination_by structural _ source _ => source

private theorem indexVar_position : ∀ {scope} (index : Fin scope), (indexVar index).position = index.val
  | 0, index => Fin.elim0 index
  | scope+1, index => by
    refine Fin.cases rfl (fun prior => ?_) index
    exact congrArg Nat.succ (indexVar_position prior)

private theorem indexVar_injective {first next : Fin scope}
    (equal : indexVar first = indexVar next) : first = next := by
  apply Fin.ext
  have positions := congrArg Var.position equal
  simpa only [indexVar_position] using positions

theorem embed_injective {d : Nat} :
    ∀ {scope} {first next : Source d scope}, embed first = embed next → first = next
  | _, .var first, .var next, same =>
    congrArg Glue.Sections.OpenNatElimination.Source.var (indexVar_injective (Term.var.inj same))
  | _, .zero, .zero, _ => rfl
  | _, .succ first, .succ next, same =>
    congrArg Glue.Sections.OpenNatElimination.Source.succ (embed_injective (Term.succ.inj same))
  | _, .annotated a i, .annotated b j, same => by
    have code : a = b := eq_of_heq (Term.annotated.inj same).2.1
    cases code
    rfl
  | _, .eliminate a b c, .eliminate e f g, same => by
    obtain ⟨eqInput, eqZero, eqMethod⟩ := Term.eliminate.inj same
    rw [embed_injective eqInput, embed_injective eqZero,
      embed_injective (Term.lam.inj (Term.lam.inj eqMethod))]
  | _, .var _, .zero, same | _, .var _, .succ _, same | _, .var _, .annotated .., same
    | _, .var _, .eliminate .., same | _, .zero, .var _, same | _, .zero, .succ _, same
    | _, .zero, .annotated .., same | _, .zero, .eliminate .., same
    | _, .succ _, .var _, same | _, .succ _, .zero, same | _, .succ _, .annotated .., same
    | _, .succ _, .eliminate .., same | _, .annotated .., .var _, same
    | _, .annotated .., .zero, same | _, .annotated .., .succ _, same
    | _, .annotated .., .eliminate .., same | _, .eliminate .., .var _, same
    | _, .eliminate .., .zero, same | _, .eliminate .., .succ _, same
    | _, .eliminate .., .annotated .., same => by
    simp only [embed] at same
    contradiction
termination_by structural _ first _ _ => first

/-- The higher-type executor returns literally the embedding of the
independently computed first-order normal form. -/
theorem normalize_embed (source : Source d scope) :
    (embed source).normalize.result = embed (source.normalize.quote d) := by
  let preserved : HigherRecursion.Normalization (embed source) :=
    ⟨embed (source.normalize.quote d), embed_steps source.reduces_to_normal,
      embed_irreducible _ (source.normalize.quote_irreducible d)⟩
  exact (embed source).normalize.unique preserved

theorem conversion_iff (first next : Source d scope) :
    HigherRecursion.Conversion (embed first) (embed next) ↔
      Glue.Sections.OpenNatElimination.Conversion d first next := by
  rw [← HigherRecursion.joinable_iff_conversion]
  change (∃ join, HigherRecursion.Steps (embed first) join ∧ HigherRecursion.Steps (embed next) join) ↔ _
  rw [HigherRecursion.joinable_iff_normalization _ _ (HigherRecursion.step_wellFounded _ _ _)]
  change (embed first).normalize.result = (embed next).normalize.result ↔ _
  rw [normalize_embed, normalize_embed, Glue.Sections.OpenNatElimination.Conversion.iff_normalize]
  constructor
  · intro same
    have quoted := congrArg Glue.Sections.OpenNatElimination.Source.normalize (embed_injective same)
    simpa only [Glue.Sections.OpenNatElimination.Normal.quote_normalize] using quoted
  · intro same
    rw [same]

/-- The executable comparison is conservative on each embedded source
telescope, including neutral scrutinees with distinct methods. -/
theorem checkConversion_embed (first next : Source d scope) :
    HigherRecursion.checkConversion (embed first) (embed next) =
      Glue.Sections.NormalCodeComparison.OpenNat.checkSource first next := by
  apply Bool.eq_iff_iff.mpr
  rw [HigherRecursion.checkConversion_iff, conversion_iff,
    Glue.Sections.NormalCodeComparison.OpenNat.checkSource_iff_conversion]

namespace Example

private def method : Source 1 3 :=
  .annotated (.comp (.var 0) (.cons (.literal 0 true) (.var 0) .nil)) rfl

private def written : Source 1 1 :=
  .eliminate (.succ (.var 0)) .zero method

private def reduced : Source 1 1 :=
  .eliminate (.var 0) .zero (.var 0)

private def different : Source 1 1 :=
  .eliminate (.var 0) .zero (.var 1)

#guard HigherRecursion.checkConversion (embed written) (embed reduced)
#guard !(HigherRecursion.checkConversion (embed written) (embed different))

example : HigherRecursion.checkConversion (embed written) (embed reduced) =
    Glue.Sections.NormalCodeComparison.OpenNat.checkSource written reduced :=
  checkConversion_embed written reduced

end Example
end NatCubical.OpenNatHigherRecursion
