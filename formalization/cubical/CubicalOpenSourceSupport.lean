import CubicalOpenSourceSpecialization

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)

variable {Γ Δ : List Family} {family : Family} {d e : Nat}

abbrev OrdinaryAvailability (Γ : List Family) : Type 1 :=
  {family : Family} → Variable Γ family → Bool

def OrdinaryAvailability.none : OrdinaryAvailability Γ := fun _ => false

def OrdinaryAvailability.extend (available : OrdinaryAvailability Γ) (head : Bool) :
    OrdinaryAvailability (family :: Γ) :=
  fun {_} name => match name with
  | .here => head
  | .there old => available old

mutual

/-- Check whether the written term uses only available ordinary slots.
A cut supplies its bound variable after selecting its own argument. -/
def OpenExpr.supported : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → OrdinaryAvailability Γ → Bool
  | _, _, _, .closed _, _ => true
  | _, _, _, .var name, available => available name
  | _, _, _, .unary _ child, available => child.supported available
  | _, _, _, .binary _ left right, available => left.supported available && right.supported available
  | _, _, _, .compose _ cap sides, available => cap.supported available && sides.supported available
  | _, _, _, .system _ points, available => points.supported available
  | _, _, _, .cut argument body, available =>
    argument.supported available && body.supported (available.extend true)

def OpenLines.supported : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → OrdinaryAvailability Γ → Bool
  | _, _, _, .nil, _ => true
  | _, _, _, .cons _ body rest, available => body.supported available && rest.supported available

def OpenPoints.supported : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → OrdinaryAvailability Γ → Bool
  | _, _, _, .nil, _ => true
  | _, _, _, .cons _ body rest, available => body.supported available && rest.supported available

end

def PartialEnvironment.availability (available : PartialEnvironment Γ d) : OrdinaryAvailability Γ :=
  fun {_} name => (available name).isSome

theorem PartialEnvironment.availability_extend (available : PartialEnvironment Γ d) (value : Expr family d) :
    (PartialEnvironment.availability (available.extend value) : OrdinaryAvailability (family :: Γ)) =
      (OrdinaryAvailability.extend available.availability true : OrdinaryAvailability (family :: Γ)) := by
  funext _ name
  cases name <;> rfl

theorem PartialEnvironment.availability_reindex (available : PartialEnvironment Γ d) (map : CubeSub d e) :
    (PartialEnvironment.availability (available.reindex map) : OrdinaryAvailability Γ) =
      (available.availability : OrdinaryAvailability Γ) := by
  funext _ name
  exact Option.isSome_map

private theorem option_bind_present (first : Option A) (next : A → Option B) (available : Bool)
    (independent : ∀ a, (next a).isSome = available) :
    (first.bind next).isSome = (first.isSome && available) := by
  cases first with
  | none => rfl
  | some a => exact independent a

mutual

theorem OpenExpr.selectClosed_present : {Γ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (available : PartialEnvironment Γ d) →
    (term.selectClosed available).isSome = term.supported available.availability
  | _, _, _, .closed _, _ => rfl
  | _, _, _, .var _, _ => rfl
  | _, _, _, .unary _ child, available =>
    Option.isSome_map.trans (child.selectClosed_present available)
  | _, _, _, .binary _ left right, available => by
    rw [OpenExpr.selectClosed, OpenExpr.supported,
      option_bind_present _ _ (right.supported available.availability) (fun _ =>
        Option.isSome_map.trans (right.selectClosed_present available)), left.selectClosed_present available]
  | _, _, _, .compose _ cap sides, available => by
    rw [OpenExpr.selectClosed, OpenExpr.supported,
      option_bind_present _ _ (sides.supported available.availability) (fun _ =>
        Option.isSome_map.trans (sides.selectClosed_present available)), cap.selectClosed_present available]
  | _, _, _, .system _ points, available =>
    Option.isSome_map.trans (points.selectClosed_present available)
  | _, _, _, .cut argument body, available => by
    rw [OpenExpr.selectClosed, OpenExpr.supported]
    rw [option_bind_present _ _ (body.supported (OrdinaryAvailability.extend available.availability true)) (fun value => by
      rw [Option.isSome_map, body.selectClosed_present, available.availability_extend value]),
      argument.selectClosed_present available]

theorem OpenLines.selectClosed_present : {Γ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → (available : PartialEnvironment Γ d) →
    (sides.selectClosed available).isSome = sides.supported available.availability
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ body rest, available => by
    rw [OpenLines.selectClosed, OpenLines.supported,
      option_bind_present _ _ (rest.supported available.availability) (fun _ =>
        Option.isSome_map.trans (rest.selectClosed_present available)),
      body.selectClosed_present, available.availability_reindex]

theorem OpenPoints.selectClosed_present : {Γ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (available : PartialEnvironment Γ d) →
    (points.selectClosed available).isSome = points.supported available.availability
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ body rest, available => by
    rw [OpenPoints.selectClosed, OpenPoints.supported,
      option_bind_present _ _ (rest.supported available.availability) (fun _ =>
        Option.isSome_map.trans (rest.selectClosed_present available)), body.selectClosed_present available]

end

mutual

theorem OpenExpr.supported_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → (map : CubeSub d e) → (available : OrdinaryAvailability Γ) →
    (term.reindex map).supported available = term.supported available
  | _, _, _, _, .closed _, _, _ => rfl
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .unary _ child, map, available => child.supported_reindex map available
  | _, _, _, _, .binary _ left right, map, available => by
    simp only [OpenExpr.reindex, OpenExpr.supported, left.supported_reindex map available, right.supported_reindex map available]
  | _, _, _, _, .compose _ cap sides, map, available => by
    simp only [OpenExpr.reindex, OpenExpr.supported, cap.supported_reindex map available, sides.supported_reindex map available]
  | _, _, _, _, .system _ points, map, available => points.supported_reindex map available
  | _, _, _, _, .cut argument body, map, available => by
    simp only [OpenExpr.reindex, OpenExpr.supported, argument.supported_reindex map available, body.supported_reindex]

theorem OpenLines.supported_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (sides : OpenLines Γ family d) → (map : CubeSub d e) → (available : OrdinaryAvailability Γ) →
    (sides.reindex map).supported available = sides.supported available
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons _ body rest, map, available => by
    simp only [OpenLines.reindex, OpenLines.supported, body.supported_reindex map.lift available, rest.supported_reindex map available]

theorem OpenPoints.supported_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → (map : CubeSub d e) → (available : OrdinaryAvailability Γ) →
    (points.reindex map).supported available = points.supported available
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons _ body rest, map, available => by
    simp only [OpenPoints.reindex, OpenPoints.supported, body.supported_reindex map available, rest.supported_reindex map available]

end

theorem OpenExpr.selectClosed_empty_reindex (term : OpenExpr Γ family d) (map : CubeSub d e) :
    ((term.reindex map).selectClosed PartialEnvironment.empty).isSome =
      (term.selectClosed PartialEnvironment.empty).isSome := by
  rw [OpenExpr.selectClosed_present, OpenExpr.selectClosed_present]
  exact term.supported_reindex map OrdinaryAvailability.none

theorem OpenExpr.selectClosed_reindex_present (term : OpenExpr Γ family d) (available : PartialEnvironment Γ d)
    (map : CubeSub d e) :
    ((term.reindex map).selectClosed (available.reindex map)).isSome =
      (term.selectClosed available).isSome := by
  rw [OpenExpr.selectClosed_present, OpenExpr.selectClosed_present, PartialEnvironment.availability_reindex]
  exact term.supported_reindex map available.availability

private theorem and_equal {a b c d : Bool} (first : a = b) (next : c = d) :
    (a && c) = (b && d) := by
  rw [first, next]

mutual

theorem OpenExpr.supported_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (rename : Renaming Γ Δ) →
    (old : OrdinaryAvailability Γ) → (next : OrdinaryAvailability Δ) →
    (∀ {family} (name : Variable Γ family), next (rename name) = old name) →
    (term.renameVars rename).supported next = term.supported old
  | _, _, _, _, .closed _, _, _, _, _ => rfl
  | _, _, _, _, .var name, _, _, _, along => along name
  | _, _, _, _, .unary _ child, rename, old, next, along => child.supported_rename rename old next along
  | _, _, _, _, .binary _ left right, rename, old, next, along =>
    and_equal (left.supported_rename rename old next along) (right.supported_rename rename old next along)
  | _, _, _, _, .compose _ cap sides, rename, old, next, along =>
    and_equal (cap.supported_rename rename old next along) (sides.supported_rename rename old next along)
  | _, _, _, _, .system _ branches, rename, old, next, along => branches.supported_rename rename old next along
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, rename, old, next, along =>
    and_equal (argument.supported_rename rename old next along)
      (body.supported_rename (rename.lift binder) (old.extend true) (next.extend true) (by
        intro family name
        cases name with
        | here => rfl
        | there previous => exact along previous))

theorem OpenLines.supported_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → (rename : Renaming Γ Δ) →
    (old : OrdinaryAvailability Γ) → (next : OrdinaryAvailability Δ) →
    (∀ {family} (name : Variable Γ family), next (rename name) = old name) →
    (sides.renameVars rename).supported next = sides.supported old
  | _, _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, _, .cons _ body rest, rename, old, next, along =>
    and_equal (body.supported_rename rename old next along) (rest.supported_rename rename old next along)

theorem OpenPoints.supported_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (rename : Renaming Γ Δ) →
    (old : OrdinaryAvailability Γ) → (next : OrdinaryAvailability Δ) →
    (∀ {family} (name : Variable Γ family), next (rename name) = old name) →
    (points.renameVars rename).supported next = points.supported old
  | _, _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, _, .cons _ body rest, rename, old, next, along =>
    and_equal (body.supported_rename rename old next along) (rest.supported_rename rename old next along)

end

mutual

theorem OpenExpr.supported_subst : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    (old : OrdinaryAvailability Γ) → (next : OrdinaryAvailability Δ) →
    (∀ {family} (name : Variable Γ family), (substitution name).supported next = old name) →
    (term.substVars substitution).supported next = term.supported old
  | _, _, _, _, .closed _, _, _, _, _ => rfl
  | _, _, _, _, .var name, _, _, _, along => along name
  | _, _, _, _, .unary _ child, substitution, old, next, along => child.supported_subst substitution old next along
  | _, _, _, _, .binary _ left right, substitution, old, next, along =>
    and_equal (left.supported_subst substitution old next along) (right.supported_subst substitution old next along)
  | _, _, _, _, .compose _ cap sides, substitution, old, next, along =>
    and_equal (cap.supported_subst substitution old next along) (sides.supported_subst substitution old next along)
  | _, _, _, _, .system _ points, substitution, old, next, along => points.supported_subst substitution old next along
  | _, target, _, _, @OpenExpr.cut _ binder _ _ argument body, substitution, old, next, along =>
    and_equal (argument.supported_subst substitution old next along)
      (body.supported_subst (substitution.lift binder) (old.extend true) (next.extend true) (by
        intro family name
        cases name with
        | here => rfl
        | there previous => exact ((substitution previous).supported_rename
            (Renaming.shift target binder) next (next.extend true) (fun _ => rfl)).trans (along previous)))

theorem OpenLines.supported_subst : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    (old : OrdinaryAvailability Γ) → (next : OrdinaryAvailability Δ) →
    (∀ {family} (name : Variable Γ family), (substitution name).supported next = old name) →
    (sides.substVars substitution).supported next = sides.supported old
  | _, _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, _, .cons _ body rest, substitution, old, next, along =>
    and_equal (body.supported_subst substitution.weakenDimension old next (fun name =>
      ((substitution name).supported_reindex CubeSub.weaken next).trans (along name)))
      (rest.supported_subst substitution old next along)

theorem OpenPoints.supported_subst : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    (old : OrdinaryAvailability Γ) → (next : OrdinaryAvailability Δ) →
    (∀ {family} (name : Variable Γ family), (substitution name).supported next = old name) →
    (points.substVars substitution).supported next = points.supported old
  | _, _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, _, .cons _ body rest, substitution, old, next, along =>
    and_equal (body.supported_subst substitution old next along) (rest.supported_subst substitution old next along)

end

private theorem and_mono {a b c d : Bool} (first : a = true → b = true) (next : c = true → d = true) :
    (a && c) = true → (b && d) = true :=
  fun both => Bool.and_eq_true_iff.mpr
    ⟨first (Bool.and_eq_true_iff.mp both).1, next (Bool.and_eq_true_iff.mp both).2⟩

mutual

theorem OpenExpr.supported_mono : {Γ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (old next : OrdinaryAvailability Γ) →
    (∀ {family} (name : Variable Γ family), old name = true → next name = true) →
    term.supported old = true → term.supported next = true
  | _, _, _, .closed _, _, _, _ => fun h => h
  | _, _, _, .var name, _, _, along => along name
  | _, _, _, .unary _ child, old, next, along => child.supported_mono old next along
  | _, _, _, .binary _ left right, old, next, along =>
    and_mono (left.supported_mono old next along) (right.supported_mono old next along)
  | _, _, _, .compose _ cap sides, old, next, along =>
    and_mono (cap.supported_mono old next along) (sides.supported_mono old next along)
  | _, _, _, .system _ points, old, next, along => points.supported_mono old next along
  | _, _, _, .cut argument body, old, next, along =>
    and_mono (argument.supported_mono old next along)
      (body.supported_mono (old.extend true) (next.extend true) (by
        intro family name present
        cases name with
        | here => rfl
        | there previous => exact along previous present))

theorem OpenLines.supported_mono : {Γ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → (old next : OrdinaryAvailability Γ) →
    (∀ {family} (name : Variable Γ family), old name = true → next name = true) →
    sides.supported old = true → sides.supported next = true
  | _, _, _, .nil, _, _, _ => fun h => h
  | _, _, _, .cons _ body rest, old, next, along =>
    and_mono (body.supported_mono old next along) (rest.supported_mono old next along)

theorem OpenPoints.supported_mono : {Γ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (old next : OrdinaryAvailability Γ) →
    (∀ {family} (name : Variable Γ family), old name = true → next name = true) →
    points.supported old = true → points.supported next = true
  | _, _, _, .nil, _, _, _ => fun h => h
  | _, _, _, .cons _ body rest, old, next, along =>
    and_mono (body.supported_mono old next along) (rest.supported_mono old next along)

end

mutual

theorem SourceCutStep.supported : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceCutStep first next → (available : OrdinaryAvailability Γ) →
    first.supported available = next.supported available
  | _, _, _, _, _, .principal argument body, available => by
    have substituted := body.supported_subst (OrdinarySubstitution.single argument)
      (available.extend (argument.supported available)) available (by
        intro family name
        cases name <;> rfl)
    simp only [OpenExpr.strictCutReduct, OpenExpr.supported, substituted]
    cases argument.supported available <;> rfl
  | _, _, _, _, _, .unary _ move, available => move.supported available
  | _, _, _, _, _, .binaryLeft _ _ move, available => and_equal (move.supported available) rfl
  | _, _, _, _, _, .binaryRight _ _ move, available => and_equal rfl (move.supported available)
  | _, _, _, _, _, .cap _ _ move, available => and_equal (move.supported available) rfl
  | _, _, _, _, _, .sides _ _ move, available => and_equal rfl (move.supported available)
  | _, _, _, _, _, .points _ move, available => move.supported available
  | _, _, _, _, _, .cutArgument _ move, available => and_equal (move.supported available) rfl
  | _, _, _, _, _, .cutBody _ move, available => and_equal rfl (move.supported (available.extend true))

theorem SourceLineCutStep.supported : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineCutStep first next → (available : OrdinaryAvailability Γ) →
    first.supported available = next.supported available
  | _, _, _, _, _, .head _ _ move, available => and_equal (move.supported available) rfl
  | _, _, _, _, _, .tail _ _ move, available => and_equal rfl (move.supported available)

theorem SourcePointCutStep.supported : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointCutStep first next → (available : OrdinaryAvailability Γ) →
    first.supported available = next.supported available
  | _, _, _, _, _, .head _ _ move, available => and_equal (move.supported available) rfl
  | _, _, _, _, _, .tail _ _ move, available => and_equal rfl (move.supported available)

end

mutual

theorem SourceReadStep.supported : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceReadStep first next → (available : OrdinaryAvailability Γ) →
    first.supported available = next.supported available
  | _, _, _, _, _, .principal term _ checked, available => by
    obtain ⟨selected, found, _⟩ := Option.bind_eq_some_iff.mp checked
    have present := term.selectClosed_present PartialEnvironment.empty
    rw [found, Option.isSome_some] at present
    exact term.supported_mono OrdinaryAvailability.none available (fun _ impossible => by cases impossible) present.symm
  | _, _, _, _, _, .unary _ move, available => move.supported available
  | _, _, _, _, _, .binaryLeft _ _ move, available => and_equal (move.supported available) rfl
  | _, _, _, _, _, .binaryRight _ _ move, available => and_equal rfl (move.supported available)
  | _, _, _, _, _, .cap _ _ move, available => and_equal (move.supported available) rfl
  | _, _, _, _, _, .sides _ _ move, available => and_equal rfl (move.supported available)
  | _, _, _, _, _, .points _ move, available => move.supported available
  | _, _, _, _, _, .cutArgument _ move, available => and_equal (move.supported available) rfl
  | _, _, _, _, _, .cutBody _ move, available => and_equal rfl (move.supported (available.extend true))

theorem SourceLineReadStep.supported : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineReadStep first next → (available : OrdinaryAvailability Γ) →
    first.supported available = next.supported available
  | _, _, _, _, _, .head _ _ move, available => and_equal (move.supported available) rfl
  | _, _, _, _, _, .tail _ _ move, available => and_equal rfl (move.supported available)

theorem SourcePointReadStep.supported : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointReadStep first next → (available : OrdinaryAvailability Γ) →
    first.supported available = next.supported available
  | _, _, _, _, _, .head _ _ move, available => and_equal (move.supported available) rfl
  | _, _, _, _, _, .tail _ _ move, available => and_equal rfl (move.supported available)

end

theorem SourceComputationStep.supported {first next : OpenExpr Γ family d}
    (move : SourceComputationStep first next) (available : OrdinaryAvailability Γ) :
    first.supported available = next.supported available :=
  move.elim (fun cut => cut.supported available) (fun read => read.supported available)

theorem SourceComputationSteps.supported {first next : OpenExpr Γ family d}
    (path : SourceComputationSteps first next) (available : OrdinaryAvailability Γ) :
    first.supported available = next.supported available := by
  induction path with
  | refl => rfl
  | more move _ tail => exact (SourceComputationStep.supported move available).trans tail

theorem SourceComputationStep.selectClosed_present {first next : OpenExpr Γ family d}
    (step : SourceComputationStep first next) (available : PartialEnvironment Γ d) :
    (first.selectClosed available).isSome = (next.selectClosed available).isSome := by
  rw [OpenExpr.selectClosed_present, OpenExpr.selectClosed_present, SourceComputationStep.supported step]

def OrdinaryAvailability.union (left right : OrdinaryAvailability Γ) : OrdinaryAvailability Γ :=
  fun {_} name => left name || right name

theorem OpenExpr.install_supported (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    (remaining : OrdinaryAvailability Γ) :
    (term.install known).supported remaining =
      term.supported (OrdinaryAvailability.union known.availability remaining) := by
  apply term.supported_subst
  intro family name
  change ((known.asSubstitution name).supported remaining) =
    ((known name).isSome || remaining name)
  simp only [PartialEnvironment.asSubstitution]
  cases known name <;> rfl

theorem OpenExpr.specialize_supported (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    (remaining : OrdinaryAvailability Γ) :
    (term.specialize known).normal.supported remaining =
      term.supported (OrdinaryAvailability.union known.availability remaining) :=
  (SourceComputationSteps.supported (term.specialize known).path remaining).symm.trans
    (term.install_supported known remaining)

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
