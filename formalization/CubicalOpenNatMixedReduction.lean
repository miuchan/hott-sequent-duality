import CubicalOpenNatReduction

namespace NatCubical.Glue.Sections.OpenNatElimination

open BoundSides (CubeSub)
open RecursiveAnnotatedNat (Affine)

private theorem Source.addOffset_reindex (base : Source d a) (sub : CubeSub d e) (offset : Nat) :
    (base.addOffset offset).reindex sub = (base.reindex sub).addOffset offset := by
  induction offset with
  | zero => rfl
  | succ _ ih => exact congrArg Source.succ ih

private theorem Source.ofAffine_reindex (sub : CubeSub d e) (arguments : SourceEnv d a b) (form : Affine a) :
    (Source.ofAffine arguments form).reindex sub =
      Source.ofAffine (fun name => (arguments name).reindex sub) form := by
  cases form <;> simp only [Source.ofAffine, Source.addOffset_reindex, Source.reindex]

theorem Source.rename_reindex :
    ∀ {d e a b : Nat} (term : Source d a) (sub : CubeSub d e) (rename : Renaming a b),
      (term.rename rename).reindex sub = (term.reindex sub).rename rename
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .zero, _, _ => rfl
  | _, _, _, _, .succ child, sub, rename => congrArg Source.succ (Source.rename_reindex child sub rename)
  | _, _, _, _, .annotated term _, sub, rename => by
    simp only [Source.rename, Source.ofAffine_reindex, Source.reindex, affineRead_reindex term sub]
  | _, _, _, _, .eliminate input atZero method, sub, rename => by
    simp only [Source.rename, Source.reindex, Source.rename_reindex input sub rename,
      Source.rename_reindex atZero sub rename, Source.rename_reindex method sub rename.lift]
termination_by _ _ _ _ term _ _ => sizeOf term

private theorem SourceEnv.lift_reindex (sub : CubeSub d e) (arguments : SourceEnv d a b) :
    (fun name => (arguments.lift name).reindex sub) =
      SourceEnv.lift (fun name => (arguments name).reindex sub) := by
  funext name
  refine Fin.cases rfl (Fin.cases rfl (fun old => ?_)) name
  exact (arguments old).rename_reindex sub (fun name => name.succ.succ)

/-- Signed reindexing commutes with arbitrary scoped ordinary substitution,
including the successor method in its two-variable extension. -/
theorem Source.plug_reindex :
    ∀ {d e a b : Nat} (term : Source d a) (sub : CubeSub d e) (arguments : SourceEnv d a b),
      (term.plug arguments).reindex sub = (term.reindex sub).plug (fun name => (arguments name).reindex sub)
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .zero, _, _ => rfl
  | _, _, _, _, .succ child, sub, arguments => congrArg Source.succ (Source.plug_reindex child sub arguments)
  | _, _, _, _, .annotated term _, sub, arguments => by
    simp only [Source.plug, Source.ofAffine_reindex, Source.reindex, affineRead_reindex term sub]
  | _, _, _, _, .eliminate input atZero method, sub, arguments => by
    simp only [Source.plug, Source.reindex, Source.plug_reindex input sub arguments,
      Source.plug_reindex atZero sub arguments, Source.plug_reindex method sub arguments.lift,
      SourceEnv.lift_reindex sub arguments]
termination_by _ _ _ _ term _ _ => sizeOf term

theorem Source.contractSuccessor_reindex (predecessor atZero : Source d a) (method : Source d (a+2))
    (sub : CubeSub d e) :
    (Source.contractSuccessor predecessor atZero method).reindex sub =
      Source.contractSuccessor (predecessor.reindex sub) (atZero.reindex sub) (method.reindex sub) := by
  simp only [Source.contractSuccessor, Source.plug_reindex]
  apply congrArg (fun arguments => (method.reindex sub).plug arguments)
  funext name
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) name

theorem Step.reindex (step : Step d (scope := scope) first next) (sub : CubeSub d e) :
    Step e (first.reindex sub) (next.reindex sub) := by
  induction step with
  | annotation term checked =>
    simp only [Source.reindex, Source.ofAffine_reindex]
    rw [← affineRead_reindex term sub]
    exact .annotation (term.reindex sub) (term.symbolicCheck_reindex sub checked)
  | zeroCut => exact .zeroCut _ _
  | successorCut predecessor atZero method =>
    rw [Source.contractSuccessor_reindex]
    exact .successorCut _ _ _
  | succ _ ih => exact .succ ih
  | eliminateInput _ _ _ ih => exact .eliminateInput _ _ ih
  | eliminateZero _ _ _ ih => exact .eliminateZero _ _ ih
  | eliminateMethod _ _ _ ih => exact .eliminateMethod _ _ ih

theorem steps_reindex {first next : Source d scope} (route : Steps first next) (sub : CubeSub d e) :
    Steps ((first : Source d scope).reindex sub) (next.reindex sub) := by
  induction route with
  | refl => exact .refl _
  | more step _ rest => exact .more (step.reindex sub) rest

end NatCubical.Glue.Sections.OpenNatElimination
