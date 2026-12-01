import NatBoundSides

namespace NatCubical.BoundSides

def weakenNames : Sub d (d + 1) :=
  fun name => .name name.succ

def weaken (term : Expr variables d) : Expr variables (d + 1) :=
  substitute weakenNames term

theorem weaken_natural (sub : Sub d e) (term : Expr variables d) :
    substitute sub.lift (weaken term) = weaken (substitute sub term) := by
  unfold weaken
  rw [substitute_compose, substitute_compose]
  rfl

mutual
  /-- Replace Nat variables. Entering a side line weakens every replacement
      past its fresh composition dimension. -/
  def replace (env : Fin source → Expr target depth) : Expr source depth → Expr target depth
    | .zero => .zero
    | .var x => env x
    | .succ t => .succ (replace env t)
    | .pred t => .pred (replace env t)
    | .box cap side => .box (replace env cap) (replaceSystem env side)

  def replaceSystem (env : Fin source → Expr target depth) : System source depth → System target depth
    | .empty => .empty
    | .cons profile line tail =>
      .cons profile (replace (fun x => weaken (env x)) line) (replaceSystem env tail)
end

theorem replace_identity (term : Expr v d) :
    replace (fun name => Expr.var name) term = term := by
  exact Expr.rec
    (motive_1 := fun _ t => replace (fun name => Expr.var name) t = t)
    (motive_2 := fun _ side => replaceSystem (fun name => Expr.var name) side = side)
    (by intros; rfl) (by intros; rfl)
    (by intro _ _ ih; simp only [replace, ih])
    (by intro _ _ ih; simp only [replace, ih])
    (by intro _ _ _ capIH sideIH; simp only [replace, capIH, sideIH])
    (by intros; rfl)
    (by
      intro _ face line tail lineIH tailIH
      simp only [replaceSystem, tailIH]
      change System.cons face (replace (fun name => Expr.var name) line) tail =
        .cons face line tail
      rw [lineIH])
    term

theorem replace_substitute (term : Expr source d)
    (env : Fin source → Expr target d) (sub : Sub d e) :
    substitute sub (replace env term) =
      replace (fun x => substitute sub (env x)) (substitute sub term) := by
  refine Expr.rec
    (motive_1 := fun d t => ∀ {target e} (env : Fin source → Expr target d) (sub : Sub d e),
      substitute sub (replace env t) = replace (fun x => substitute sub (env x)) (substitute sub t))
    (motive_2 := fun d side => ∀ {target e} (env : Fin source → Expr target d) (sub : Sub d e),
      substituteSide sub (replaceSystem env side) =
        replaceSystem (fun x => substitute sub (env x)) (substituteSide sub side))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ term env sub
  · intros; rfl
  · intros; rfl
  · intro _ _ ih _ _ env sub
    simp only [substitute, replace, ih env sub]
  · intro _ _ ih _ _ env sub
    simp only [substitute, replace, ih env sub]
  · intro _ cap side capIH sideIH _ _ env sub
    simp only [substitute, replace, capIH env sub, sideIH env sub]
  · intros; rfl
  · intro _ profile line tail lineIH tailIH _ _ env sub
    simp only [replaceSystem, substituteSide]
    cases pull sub profile with
    | none => exact tailIH env sub
    | some next =>
      simp only [replaceSystem, tailIH env sub,
        lineIH (fun x => weaken (env x)) sub.lift, weaken_natural]

theorem replace_compose (term : Expr source d)
    (first : Fin source → Expr middle d) (second : Fin middle → Expr target d) :
    replace second (replace first term) = replace (fun x => replace second (first x)) term := by
  refine Expr.rec
    (motive_1 := fun d t => ∀ {middle target}
        (first : Fin source → Expr middle d) (second : Fin middle → Expr target d),
      replace second (replace first t) = replace (fun x => replace second (first x)) t)
    (motive_2 := fun d side => ∀ {middle target}
        (first : Fin source → Expr middle d) (second : Fin middle → Expr target d),
      replaceSystem second (replaceSystem first side) =
        replaceSystem (fun x => replace second (first x)) side)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ term first second
  · intros; rfl
  · intros; rfl
  · intro _ _ ih _ _ first second
    simp only [replace, ih first second]
  · intro _ _ ih _ _ first second
    simp only [replace, ih first second]
  · intro _ cap side capIH sideIH _ _ first second
    simp only [replace, capIH first second, sideIH first second]
  · intros; rfl
  · intro _ profile line tail lineIH tailIH _ _ first second
    simp only [replaceSystem, tailIH first second,
      lineIH (fun x => weaken (first x)) (fun y => weaken (second y))]
    congr 1
    apply congrArg (fun env => replace env line)
    funext x
    exact (replace_substitute (first x) second weakenNames).symm

private theorem pull_identity (face : Profile d) : pull Image.name face = some face := by
  induction face with
  | nil => rfl
  | cons literal rest ih =>
    rcases literal with ⟨name, endpoint⟩
    simp only [pull, ih, Option.map_some]

private theorem lift_identity : (Sub.lift Image.name : Sub (d + 1) (d + 1)) = Image.name := by
  funext name
  exact Fin.cases rfl (fun _ => rfl) name

theorem substitute_identity (term : Expr variables d) : substitute Image.name term = term := by
  refine Expr.rec
    (motive_1 := fun _ t => substitute Image.name t = t)
    (motive_2 := fun _ side => substituteSide Image.name side = side)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ term
  · intros; rfl
  · intros; rfl
  · intro _ _ ih
    simp only [substitute, ih]
  · intro _ _ ih
    simp only [substitute, ih]
  · intro _ cap side capIH sideIH
    simp only [substitute, capIH, sideIH]
  · intros; rfl
  · intro _ profile line tail lineIH tailIH
    simp only [substituteSide, pull_identity, lift_identity, lineIH, tailIH]

/-- Closing a side at an endpoint commutes with replacement of its outer
    Nat variables, even beneath further composition binders. -/
theorem closeAt_replace (endpoint : Bool) (line : Expr source (d + 1))
    (env : Fin source → Expr target d) :
    closeAt endpoint (replace (fun x => weaken (env x)) line) =
      replace env (closeAt endpoint line) := by
  unfold closeAt
  rw [replace_substitute]
  apply congrArg (fun rho => replace rho (substitute (Sub.close endpoint) line))
  funext x
  unfold weaken
  rw [substitute_compose]
  have cancel : (weakenNames : Sub d (d + 1)).thenDo (Sub.close endpoint) = Image.name := rfl
  rw [cancel]
  exact substitute_identity _

end NatCubical.BoundSides
