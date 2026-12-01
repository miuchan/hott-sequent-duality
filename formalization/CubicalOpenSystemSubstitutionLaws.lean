import CubicalOpenSystemSubstitution

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)

variable {Γ Δ Θ Ξ : List Family} {family binder : Family}

def OrdinarySubstitution.identity (context : List Family) (d : Nat) :
    OrdinarySubstitution context context d :=
  fun {_} name => .var name

def OrdinarySubstitution.thenDo (first : OrdinarySubstitution Γ Δ d)
    (next : OrdinarySubstitution Δ Θ d) : OrdinarySubstitution Γ Θ d :=
  fun {_} name => (first name).substVars next

private theorem OrdinarySubstitution.identity_lift (context : List Family) (d : Nat) (binder : Family) :
    (OrdinarySubstitution.lift (OrdinarySubstitution.identity context d) binder :
      OrdinarySubstitution (binder :: context) (binder :: context) d) =
    (OrdinarySubstitution.identity (binder :: context) d :
      OrdinarySubstitution (binder :: context) (binder :: context) d) := by
  funext family name
  cases name <;> rfl

private theorem OrdinarySubstitution.identity_weaken (context : List Family) (d : Nat) :
    (OrdinarySubstitution.weakenDimension (OrdinarySubstitution.identity context d) :
      OrdinarySubstitution context context (d+1)) =
    (OrdinarySubstitution.identity context (d+1) : OrdinarySubstitution context context (d+1)) := rfl

mutual

/-- Identity substitution preserves the written syntax through both
ordinary binders and the composition coordinate of each side. -/
theorem OpenExpr.subst_identity : {Γ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → term.substVars (OrdinarySubstitution.identity Γ d) = term
  | _, _, _, .closed _ | _, _, _, .var _ => rfl
  | _, _, _, .unary _ child => by simp only [OpenExpr.substVars, child.subst_identity]
  | _, _, _, .binary _ left right => by simp only [OpenExpr.substVars, left.subst_identity, right.subst_identity]
  | _, _, _, .compose _ cap sides => by simp only [OpenExpr.substVars, cap.subst_identity, sides.subst_identity]
  | _, _, _, .system _ points => by simp only [OpenExpr.substVars, points.subst_identity]
  | _, _, _, .cut argument body => by
    simp only [OpenExpr.substVars, argument.subst_identity, OrdinarySubstitution.identity_lift,
      body.subst_identity]

theorem OpenLines.subst_identity : {Γ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → sides.substVars (OrdinarySubstitution.identity Γ d) = sides
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ line tail => by
    simp only [OpenLines.substVars, OrdinarySubstitution.identity_weaken, line.subst_identity, tail.subst_identity]

theorem OpenPoints.subst_identity : {Γ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → points.substVars (OrdinarySubstitution.identity Γ d) = points
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ branch tail => by
    simp only [OpenPoints.substVars, branch.subst_identity, tail.subst_identity]

end

theorem OrdinarySubstitution.identity_thenDo (substitution : OrdinarySubstitution Γ Δ d) :
    (OrdinarySubstitution.thenDo (OrdinarySubstitution.identity Γ d) substitution :
      OrdinarySubstitution Γ Δ d) = (substitution : OrdinarySubstitution Γ Δ d) := rfl

theorem OrdinarySubstitution.thenDo_identity (substitution : OrdinarySubstitution Γ Δ d) :
    (OrdinarySubstitution.thenDo substitution (OrdinarySubstitution.identity Δ d) :
      OrdinarySubstitution Γ Δ d) = (substitution : OrdinarySubstitution Γ Δ d) := by
  funext family name
  exact (substitution name).subst_identity

/-- Composing substitutions before instantiation or composing the
instantiated environments gives the same observation of every entry. -/
theorem OrdinarySubstitution.instantiate_thenDo (first : OrdinarySubstitution Γ Δ d)
    (next : OrdinarySubstitution Δ Θ d) (env : Environment Θ d) :
    Environment.Same (OrdinarySubstitution.instantiate (OrdinarySubstitution.thenDo first next) env)
      (OrdinarySubstitution.instantiate first (OrdinarySubstitution.instantiate next env)) :=
  fun {_} name {_} probe => (first name).inferAt_after_subst next env probe

private theorem OrdinarySubstitution.instantiate_congr (substitution : OrdinarySubstitution Γ Δ d)
    {left right : Environment Δ d} (same : Environment.Same left right) :
    Environment.Same (OrdinarySubstitution.instantiate substitution left)
      (OrdinarySubstitution.instantiate substitution right) :=
  fun {_} name {_} probe => (substitution name).inferAt_environment same probe

/-- Two substitutions act in sequence or as their pointwise composite,
with exact acceptance and member agreement in every open context. -/
theorem OpenExpr.inferAt_subst_compose (term : OpenExpr Γ family d)
    (first : OrdinarySubstitution Γ Δ d) (next : OrdinarySubstitution Δ Θ d)
    (env : Environment Θ d) (probe : CubeSub d e) :
    (((term.substVars first).substVars next).inferAt env probe).map family.codes.denote =
      ((term.substVars (OrdinarySubstitution.thenDo first next)).inferAt env probe).map family.codes.denote := by
  calc
    _ = ((term.substVars first).inferAt (OrdinarySubstitution.instantiate next env) probe).map family.codes.denote :=
      (term.substVars first).inferAt_after_subst next env probe
    _ = (term.inferAt (OrdinarySubstitution.instantiate first (OrdinarySubstitution.instantiate next env))
        probe).map family.codes.denote :=
      term.inferAt_after_subst first (OrdinarySubstitution.instantiate next env) probe
    _ = (term.inferAt (OrdinarySubstitution.instantiate (OrdinarySubstitution.thenDo first next) env)
        probe).map family.codes.denote :=
      (term.inferAt_environment (OrdinarySubstitution.instantiate_thenDo first next env) probe).symm
    _ = _ := (term.inferAt_after_subst (OrdinarySubstitution.thenDo first next) env probe).symm

theorem OrdinarySubstitution.thenDo_assoc (first : OrdinarySubstitution Γ Δ d)
    (middle : OrdinarySubstitution Δ Θ d) (last : OrdinarySubstitution Θ Ξ d)
    (env : Environment Ξ d) :
    Environment.Same
      (OrdinarySubstitution.instantiate (OrdinarySubstitution.thenDo (OrdinarySubstitution.thenDo first middle) last) env)
      (OrdinarySubstitution.instantiate (OrdinarySubstitution.thenDo first (OrdinarySubstitution.thenDo middle last)) env) := by
  intro family name e probe
  have left := OrdinarySubstitution.instantiate_thenDo (OrdinarySubstitution.thenDo first middle) last env name probe
  have leftMiddle := OrdinarySubstitution.instantiate_thenDo first middle
    (OrdinarySubstitution.instantiate last env) name probe
  have right := OrdinarySubstitution.instantiate_thenDo first (OrdinarySubstitution.thenDo middle last) env name probe
  have rightMiddle := OrdinarySubstitution.instantiate_congr first
    (OrdinarySubstitution.instantiate_thenDo middle last env) name probe
  exact left.trans (leftMiddle.trans (right.trans rightMiddle).symm)

theorem OpenExpr.inferAt_subst_assoc (term : OpenExpr Γ family d)
    (first : OrdinarySubstitution Γ Δ d) (middle : OrdinarySubstitution Δ Θ d)
    (last : OrdinarySubstitution Θ Ξ d) (env : Environment Ξ d) (probe : CubeSub d e) :
    ((term.substVars (OrdinarySubstitution.thenDo (OrdinarySubstitution.thenDo first middle) last)).inferAt
        env probe).map family.codes.denote =
      ((term.substVars (OrdinarySubstitution.thenDo first (OrdinarySubstitution.thenDo middle last))).inferAt
        env probe).map family.codes.denote := by
  exact (term.inferAt_after_subst _ env probe).trans
    ((term.inferAt_environment (OrdinarySubstitution.thenDo_assoc first middle last env) probe).trans
      (term.inferAt_after_subst _ env probe).symm)

def OrdinarySubstitution.single (argument : OpenExpr Γ binder d) :
    OrdinarySubstitution (binder :: Γ) Γ d :=
  fun {_} name => match name with
  | .here => argument
  | .there old => .var old

theorem OrdinarySubstitution.instantiate_single (argument : OpenExpr Γ binder d) (env : Environment Γ d) :
    (OrdinarySubstitution.instantiate (OrdinarySubstitution.single argument) env : Environment (binder :: Γ) d) =
      (Environment.extend env (argument.instantiate env) : Environment (binder :: Γ) d) := by
  funext family name
  cases name <;> rfl

/-- A principal ordinary cut retains the argument check, then performs
the capture-avoiding single substitution in the body. -/
theorem OpenExpr.cut_beta (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) family d)
    (env : Environment Γ d) (probe : CubeSub d e) :
    ((OpenExpr.cut argument body).inferAt env probe).map family.codes.denote =
      (argument.inferAt env probe).bind (fun _ =>
        ((body.substVars (OrdinarySubstitution.single argument)).inferAt env probe).map family.codes.denote) := by
  rw [OpenExpr.cut_infer]
  cases ready : argument.inferAt env probe with
  | none => rfl
  | some code =>
    have same := body.inferAt_after_subst (OrdinarySubstitution.single argument) env probe
    rw [OrdinarySubstitution.instantiate_single argument env] at same
    exact same.symm

namespace CompositionExample

open ComposedKanInference.Example (discreteFamily)

private abbrev flags := discreteFamily Bool
private abbrev numerals := discreteFamily Nat
private abbrev context := [flags, flags]

private def calculate (first next : Bool) : Nat :=
  if first then (if next then 9 else 7) else 3

private def readValues : Binary flags flags numerals where
  valid _ _ := True
  check _ _ := true
  check_iff _ _ := by simp
  evaluate first next _ := ⟨(), calculate first.2 next.2⟩
  code first next _ := calculate first next
  sound _ _ _ := rfl
  valid_restrict ready _ := ready
  natural _ _ := rfl

private def argument : OpenExpr context flags 1 := .var .here

-- The cap reads the two bound variables. The side reads the two
-- free variables with a guard on the old, not the new, coordinate.
private def body : OpenExpr (flags :: context) numerals 1 :=
  .cut (.var (.there (.there .here)))
    (.compose () (.binary readValues (.var (.there .here)) (.var .here))
      (.cons (.literal 0 true)
        (.system () (.cons (.literal 1 true)
          (.binary readValues (.var (.there (.there .here))) (.var (.there (.there (.there .here))))) .nil))
        .nil))

private def source : OpenExpr context numerals 1 := .cut argument body

private def swap : OrdinarySubstitution context context 1 := by
  intro family name
  cases name with
  | here => exact .var (.there .here)
  | there old =>
    cases old with
    | here => exact .var .here
    | there impossible => cases impossible

private def mask : OrdinarySubstitution context context 1 := by
  intro family name
  cases name with
  | here => exact .system () (.cons (.literal 0 true) (.var .here) .nil)
  | there old =>
    cases old with
    | here => exact .system () (.cons (.literal 0 true) (.var (.there .here)) .nil)
    | there impossible => cases impossible

private def empty : Environment [] 1 := by
  intro family name
  cases name

private def env : Environment context 1 :=
  Environment.extend (Environment.extend empty (.ordinary (.given false))) (.ordinary (.given true))

private def exposed : CubeSub 1 0 := fun _ => .top
private def hidden : CubeSub 1 0 := fun _ => .bottom

private def leftRoute : OrdinarySubstitution context context 1 :=
  OrdinarySubstitution.thenDo (OrdinarySubstitution.thenDo swap mask) swap

private def rightRoute : OrdinarySubstitution context context 1 :=
  OrdinarySubstitution.thenDo swap (OrdinarySubstitution.thenDo mask swap)

#guard (((source.substVars swap).substVars mask).substVars swap).inferAt env exposed == some 7
#guard (source.substVars leftRoute).inferAt env exposed == some 7
#guard (source.substVars rightRoute).inferAt env exposed == some 7
#guard ((source.substVars rightRoute).inferAt env hidden).isNone
#guard ((body.substVars (OrdinarySubstitution.single argument)).substVars leftRoute).inferAt env exposed == some 7

theorem bound_side_associativity :
    ((source.substVars leftRoute).inferAt env exposed).map numerals.codes.denote =
      ((source.substVars rightRoute).inferAt env exposed).map numerals.codes.denote :=
  source.inferAt_subst_assoc swap mask swap env exposed

end CompositionExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
