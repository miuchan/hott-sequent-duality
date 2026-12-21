import ReadyCuts
import CCHMGeometry

namespace CCHMNat

/-- The original face lattice on one outer dimension. -/
inductive Face where
  | empty | lower | upper | boundary | full
  deriving DecidableEq, Repr

def Face.atEndpoint (endpoint : Bool) : Face → Face
  | .empty => .empty
  | .lower => if endpoint then .empty else .full
  | .upper => if endpoint then .full else .empty
  | .boundary => .full
  | .full => .full

def Face.formula : Face → CCHMGeometry.Formula
  | .empty => .bottom
  | .lower => .atom (0, false)
  | .upper => .atom (0, true)
  | .boundary => .join (.atom (0, false)) (.atom (0, true))
  | .full => .top

theorem Face.generic_fullness (extent : Face) :
    extent = .full ↔ extent.formula.holds [] = true := by
  cases extent <;> decide

theorem Face.endpoint_fullness (extent : Face) (endpoint : Bool) :
    extent.atEndpoint endpoint = .full ↔ extent.formula.holds [(0, endpoint)] = true := by
  cases extent <;> cases endpoint <;> decide

theorem Face.formula_equality (left right : Face) :
    CCHMGeometry.faceEqual left.formula right.formula = true ↔ left = right := by
  cases left <;> cases right <;> decide

/-- Open terms of type Nat. A box uses a fresh composition dimension. Its
    side is constant in that dimension and is the cap restricted to the face. -/
inductive Term (variables : Nat) where
  | zero
  | var (index : Fin variables)
  | succ (previous : Term variables)
  | box (extent : Face) (cap : Term variables)
  deriving DecidableEq, Repr

def restrict (endpoint : Bool) : Term variables → Term variables
  | .zero => .zero
  | .var i => .var i
  | .succ t => .succ (restrict endpoint t)
  | .box extent cap => .box (extent.atEndpoint endpoint) (restrict endpoint cap)

/-- This is the equational presentation of the cap-derived boxes. Its three
    root rules are the full-face, zero and successor rules of CCHM. -/
inductive Conversion : Term variables → Term variables → Prop
  | refl (t) : Conversion t t
  | symm : Conversion a b → Conversion b a
  | trans : Conversion a b → Conversion b c → Conversion a c
  | succ : Conversion a b → Conversion (.succ a) (.succ b)
  | box (extent) : Conversion a b → Conversion (.box extent a) (.box extent b)
  | full (cap) : Conversion (.box .full cap) cap
  | zero (extent) : Conversion (.box extent .zero) .zero
  | successor (extent) (cap) :
      Conversion (.box extent (.succ cap)) (.succ (.box extent cap))

theorem restriction_preserves_conversion (endpoint : Bool)
    (equality : Conversion a b) : Conversion (restrict endpoint a) (restrict endpoint b) := by
  induction equality with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ first second => exact .trans first second
  | succ _ ih => exact .succ ih
  | box extent _ ih => exact .box (extent.atEndpoint endpoint) ih
  | full cap => exact .full _
  | zero extent => exact .zero _
  | successor extent cap => exact .successor _ _

/-- Full extent selects the cap (the side of this presentation). Outside
    full extent the only recursive clause removes the cap's successor. -/
def compose (extent : Face) (cap : Term variables) : Term variables :=
  if extent = .full then cap else
    match cap with
    | .zero => .zero
    | .succ previous => .succ (compose extent previous)
    | .var _ | .box _ _ => .box extent cap
termination_by structural cap

@[simp] theorem compose_full (cap : Term variables) : compose .full cap = cap := by
  cases cap <;> simp [compose]

@[simp] theorem compose_zero (extent : Face) :
    compose extent (.zero : Term variables) = .zero := by
  by_cases full : extent = .full
  · simp [full]
  · simp [compose, full]

@[simp] theorem compose_succ (extent : Face) (cap : Term variables) :
    compose extent (.succ cap) = .succ (compose extent cap) := by
  by_cases full : extent = .full
  · simp [full]
  · simp [compose, full]

theorem compose_sound (extent : Face) (cap : Term variables) :
    Conversion (.box extent cap) (compose extent cap) := by
  by_cases full : extent = .full
  · subst extent
    simpa using Conversion.full cap
  induction cap with
  | zero => simpa using (Conversion.zero extent : Conversion (.box extent (.zero : Term variables)) .zero)
  | var _ => simpa [compose, full] using Conversion.refl (.box extent (.var _ : Term variables))
  | succ cap ih => simpa using (Conversion.successor extent cap).trans (.succ ih)
  | box inner cap _ => simpa [compose, full] using Conversion.refl (.box extent (.box inner cap))

def normalize : Term variables → Term variables
  | .zero => .zero
  | .var i => .var i
  | .succ t => .succ (normalize t)
  | .box extent cap => compose extent (normalize cap)

theorem normalize_sound (t : Term variables) : Conversion t (normalize t) := by
  induction t with
  | zero => exact .refl _
  | var i => exact .refl _
  | succ _ ih => exact .succ ih
  | box extent cap ih =>
    exact (Conversion.box extent ih).trans (compose_sound extent (normalize cap))

theorem normalize_equal (equality : Conversion a b) : normalize a = normalize b := by
  induction equality with
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second
  | succ _ ih => exact congrArg Term.succ ih
  | box extent _ ih => exact congrArg (compose extent) ih
  | full cap => exact compose_full (normalize cap)
  | zero extent => exact compose_zero extent
  | successor extent cap => exact compose_succ extent (normalize cap)

theorem conversion_iff (a b : Term variables) : Conversion a b ↔ normalize a = normalize b :=
  ⟨normalize_equal, fun h => by
    have left := normalize_sound a
    rw [h] at left
    exact left.trans (.symm (normalize_sound b))⟩

instance (a b : Term variables) : Decidable (Conversion a b) :=
  decidable_of_iff (normalize a = normalize b) (conversion_iff a b).symm

theorem normalize_idempotent (t : Term variables) : normalize (normalize t) = normalize t :=
  (normalize_equal (normalize_sound t)).symm

theorem restriction_commutes_with_normalization (endpoint : Bool) (t : Term variables) :
    normalize (restrict endpoint (normalize t)) = normalize (restrict endpoint t) :=
  (normalize_equal (restriction_preserves_conversion endpoint (normalize_sound t))).symm

inductive Neutral : Term variables → Prop
  | var (i) : Neutral (.var i)
  | box (extent) (cap) : Neutral (.box extent cap)

inductive Normal : Term variables → Prop
  | zero : Normal .zero
  | var (i) : Normal (.var i)
  | succ : Normal t → Normal (.succ t)
  | box (nonfull : extent ≠ .full) : Neutral cap → Normal cap → Normal (.box extent cap)

theorem compose_normal (extent : Face) {cap : Term variables}
    (normal : Normal cap) : Normal (compose extent cap) := by
  by_cases full : extent = .full
  · simpa [full] using normal
  induction normal with
  | zero => simpa using (Normal.zero : Normal (.zero : Term variables))
  | var i => simpa [compose, full] using Normal.box full (.var i) (.var i)
  | succ _ ih => simpa using Normal.succ ih
  | box innerNonfull capNeutral capNormal _ =>
    simpa [compose, full] using
      Normal.box full (.box _ _) (.box innerNonfull capNeutral capNormal)

theorem normalize_is_normal (t : Term variables) : Normal (normalize t) := by
  induction t with
  | zero => exact .zero
  | var i => exact .var i
  | succ _ ih => exact .succ ih
  | box extent _ ih => exact compose_normal extent ih

theorem Normal.fixed (normal : Normal t) : normalize t = t := by
  induction normal with
  | zero => rfl
  | var _ => rfl
  | succ _ ih => exact congrArg Term.succ ih
  | box nonfull head _ ih =>
    simp only [normalize, ih]
    cases head <;> simp [compose, nonfull]

def substitute (environment : Fin source → Term target) : Term source → Term target
  | .zero => .zero
  | .var i => environment i
  | .succ t => .succ (substitute environment t)
  | .box extent cap => .box extent (substitute environment cap)

theorem substitute_identity (t : Term variables) :
    substitute Term.var t = t := by
  induction t <;> simp [substitute, *]

theorem substitute_composition (first : Fin source → Term middle)
    (second : Fin middle → Term target) (t : Term source) :
    substitute second (substitute first t) =
      substitute (fun i => substitute second (first i)) t := by
  induction t <;> simp [substitute, *]

theorem substitute_congruent {first second : Fin source → Term target}
    (fields : ∀ i, Conversion (first i) (second i)) (t : Term source) :
    Conversion (substitute first t) (substitute second t) := by
  induction t with
  | zero => exact .refl _
  | var i => exact fields i
  | succ _ ih => exact .succ ih
  | box extent _ ih => exact .box extent ih

theorem substitution_preserves_conversion (environment : Fin source → Term target)
    (eq : Conversion a b) : Conversion (substitute environment a) (substitute environment b) := by
  induction eq with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ left right => exact left.trans right
  | succ _ ih => exact .succ ih
  | box extent _ ih => exact .box extent ih
  | full cap => exact .full (substitute environment cap)
  | zero extent => exact .zero extent
  | successor extent cap => exact .successor extent (substitute environment cap)

theorem restriction_commutes_with_substitution (endpoint : Bool)
    (environment : Fin source → Term target) (t : Term source) :
    restrict endpoint (substitute environment t) =
      substitute (fun i => restrict endpoint (environment i)) (restrict endpoint t) := by
  induction t <;> simp [restrict, substitute, *]

def hereditarySubstitute (environment : Fin source → Term target) (t : Term source) : Term target :=
  normalize (substitute environment t)

theorem hereditarySubstitute_is_normal (environment : Fin source → Term target) (t : Term source) :
    Normal (hereditarySubstitute environment t) :=
  normalize_is_normal (substitute environment t)

theorem hereditarySubstitute_identity {t : Term variables} (form : Normal t) :
    hereditarySubstitute Term.var t = t := by
  rw [hereditarySubstitute, substitute_identity]
  exact form.fixed

theorem hereditarySubstitute_composition (first : Fin source → Term middle)
    (second : Fin middle → Term target) (t : Term source) :
    hereditarySubstitute second (hereditarySubstitute first t) =
      hereditarySubstitute (fun i => hereditarySubstitute second (first i)) t := by
  unfold hereditarySubstitute
  calc
    normalize (substitute second (normalize (substitute first t)))
        = normalize (substitute second (substitute first t)) :=
      (normalize_equal (substitution_preserves_conversion second (normalize_sound _))).symm
    _ = normalize (substitute (fun i => substitute second (first i)) t) := by
      rw [substitute_composition]
    _ = normalize (substitute (fun i => normalize (substitute second (first i))) t) :=
      normalize_equal (substitute_congruent (fun _ => normalize_sound _) t)

theorem hereditarySubstitute_restriction (endpoint : Bool)
    (environment : Fin source → Term target) (t : Term source) :
    normalize (restrict endpoint (hereditarySubstitute environment t)) =
      hereditarySubstitute (fun i => normalize (restrict endpoint (environment i)))
        (restrict endpoint t) := by
  unfold hereditarySubstitute
  rw [restriction_commutes_with_normalization, restriction_commutes_with_substitution]
  exact normalize_equal (substitute_congruent (fun _ => normalize_sound _) _)

/-- Separately written side data in this fragment, one entry per canonical
    chart. Every entry is still constant in the composition dimension. -/
inductive Side (variables : Nat) where
  | empty
  | lower (value : Term variables)
  | upper (value : Term variables)
  | boundary (lower upper : Term variables)
  | full (value : Term variables)

def Side.extent : Side variables → Face
  | .empty => .empty
  | .lower _ => .lower
  | .upper _ => .upper
  | .boundary _ _ => .boundary
  | .full _ => .full

def Side.compatible (cap : Term variables) : Side variables → Prop
  | .empty => True
  | .lower value => Conversion (restrict false cap) (restrict false value)
  | .upper value => Conversion (restrict true cap) (restrict true value)
  | .boundary leftValue rightValue =>
    Conversion (restrict false cap) (restrict false leftValue) ∧
    Conversion (restrict true cap) (restrict true rightValue)
  | .full value => Conversion cap value

def Side.apply (side : Side variables) (cap : Term variables) : Term variables :=
  match side with
  | .full value => normalize value
  | _ => compose side.extent (normalize cap)

/-- With the checked agreement premise, replace the side by the restricted
    cap using congruence. On a full side the actual supplied value is used. -/
theorem Side.apply_sound (side : Side variables) (cap : Term variables)
    (compatible : side.compatible cap) :
    Conversion (.box side.extent cap) (side.apply cap) := by
  cases side
  case full value =>
    exact (Conversion.full cap).trans (compatible.trans (normalize_sound value))
  all_goals exact (Conversion.box _ (normalize_sound cap)).trans (compose_sound _ _)

theorem Side.apply_normal (side : Side variables) (cap : Term variables) :
    Normal (side.apply cap) := by
  cases side
  case full value => exact normalize_is_normal value
  all_goals exact compose_normal _ (normalize_is_normal cap)

instance (side : Side variables) (cap : Term variables) : Decidable (side.compatible cap) := by
  cases side <;> unfold Side.compatible <;> infer_instance

def Side.atEndpoint (side : Side variables) (endpoint : Bool) : Option (Term variables) :=
  match side, endpoint with
  | .empty, _ | .lower _, true | .upper _, false => none
  | .lower value, false | .upper value, true | .full value, _ => some value
  | .boundary leftValue _, false | .boundary _ leftValue, true => some leftValue

/-- Restriction to a selected chart activates the full-face rule and returns
    that chart's supplied side, including a side written differently from the cap. -/
theorem Side.apply_boundary (side : Side variables) (cap : Term variables)
    (compatible : side.compatible cap) (endpoint : Bool) (value : Term variables)
    (selected : side.atEndpoint endpoint = some value) :
    Conversion (restrict endpoint (side.apply cap)) (restrict endpoint value) := by
  have extentFull : side.extent.atEndpoint endpoint = .full := by
    cases side <;> cases endpoint <;>
      simp_all [Side.atEndpoint, Side.extent, Face.atEndpoint]
  have agrees : Conversion (restrict endpoint cap) (restrict endpoint value) := by
    cases side <;> cases endpoint <;> simp [Side.atEndpoint] at selected <;> subst value
    · exact compatible
    · exact compatible
    · exact compatible.left
    · exact compatible.right
    · exact restriction_preserves_conversion false compatible
    · exact restriction_preserves_conversion true compatible
  have computation := restriction_preserves_conversion endpoint (side.apply_sound cap compatible)
  change Conversion (.box (side.extent.atEndpoint endpoint) (restrict endpoint cap))
    (restrict endpoint (side.apply cap)) at computation
  rw [extentFull] at computation
  exact computation.symm.trans ((Conversion.full _).trans agrees)

theorem Side.apply_eq_canonical (side : Side variables) (cap : Term variables)
    (compatible : side.compatible cap) :
    side.apply cap = normalize (.box side.extent cap) := by
  have eq := normalize_equal (side.apply_sound cap compatible)
  rw [(side.apply_normal cap).fixed] at eq
  exact eq.symm

theorem Side.zero_observation (side : Side variables)
    (compatible : side.compatible .zero) (endpoint : Bool) (value : Term variables)
    (selected : side.atEndpoint endpoint = some value) :
    normalize (restrict endpoint value) = .zero := by
  have eq := normalize_equal (side.apply_boundary .zero compatible endpoint value selected)
  rw [side.apply_eq_canonical .zero compatible] at eq
  simpa [normalize, restrict] using eq.symm

theorem Side.successor_observation (side : Side variables) (cap : Term variables)
    (compatible : side.compatible (.succ cap)) (endpoint : Bool) (value : Term variables)
    (selected : side.atEndpoint endpoint = some value) :
    normalize (restrict endpoint value) = .succ (normalize (restrict endpoint cap)) := by
  have eq := normalize_equal (side.apply_boundary (.succ cap) compatible endpoint value selected)
  rw [side.apply_eq_canonical (.succ cap) compatible, restriction_commutes_with_normalization,
      show (restrict endpoint (.box side.extent (.succ cap))) =
          .box (side.extent.atEndpoint endpoint) (.succ (restrict endpoint cap)) from rfl] at eq
  have extentFull : side.extent.atEndpoint endpoint = .full := by
    cases side <;> cases endpoint <;>
      simp_all [Side.atEndpoint, Side.extent, Face.atEndpoint]
  simpa [extentFull, normalize] using eq.symm

/-- The lower branch stays neutral in the open dimension and computes on
    its face. Endpoint specialization followed by replay leaves it dormant
    on the disjoint face. -/
theorem lower_face_guard (index : Fin variables) :
    normalize (.box .lower (.var index)) = .box .lower (.var index) ∧
    normalize (restrict false (.box .lower (.var index))) = .var index ∧
    normalize (restrict true (.box .lower (.var index))) = .box .empty (.var index) := by
  simp [normalize, compose, restrict, Face.atEndpoint]

inductive Operation where
  | successor
  | composition (extent : Face)

def Operation.apply (operation : Operation) (value : Term variables) : Term variables :=
  match operation with
  | .successor => .succ value
  | .composition extent => compose extent value

/-- The dependency chain of an open term, ordered from the innermost site. -/
def instructions : Term variables → Term variables × List Operation
  | .zero => (.zero, [])
  | .var index => (.var index, [])
  | .succ t => let (base, ops) := instructions t
               (base, ops ++ [.successor])
  | .box extent cap => let (base, ops) := instructions cap
                       (base, ops ++ [.composition extent])

theorem instructions_normalize (t : Term variables) :
    (instructions t).2.foldl (fun state op => op.apply state) (instructions t).1 = normalize t := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ t ih =>
    cases tape : instructions t
    simp [tape, instructions, normalize, Operation.apply, ← ih]
  | box extent cap ih =>
    cases tape : instructions cap
    simp [tape, instructions, normalize, Operation.apply, ← ih]

def compile (t : Term variables) : ReadyCuts.Program :=
  ReadyCuts.Tape.program (instructions t).1 ((instructions t).2.map Operation.apply)

def root (t : Term variables) : Fin (compile t).count :=
  ⟨(instructions t).2.length, by simp [compile, ReadyCuts.Tape.program]⟩

theorem compiled_normalizes (t : Term variables) :
    ReadyCuts.canonical (compile t) (root t) = normalize t := by
  have result := ReadyCuts.Tape.value_at (instructions t).1
    ((instructions t).2.map Operation.apply) (root t)
  change ReadyCuts.canonical (compile t) (root t) =
    (((instructions t).2.map Operation.apply).take (instructions t).2.length).foldl
      (fun state next => next state) (instructions t).1 at result
  rw [← List.length_map (f := Operation.apply) (as := (instructions t).2),
    List.take_length, List.foldl_map] at result
  exact result.trans (instructions_normalize t)

/-- The compiled ready-cut procedure reaches a terminal state. Every terminal
    schedule evaluates its root to the fragment's canonical normal form. -/
theorem compiled_ready_cuts (t : Term variables) :
    (∃ terminal, ReadyCuts.Reaches (ReadyCuts.initial (compile t)) terminal ∧
      ReadyCuts.Terminal terminal) ∧
    (∀ result, ReadyCuts.Reaches (ReadyCuts.initial (compile t)) result →
      ReadyCuts.Terminal result → result.values (root t) = some (normalize t)) := by
  refine ⟨ReadyCuts.reaches_terminal _, ?_⟩
  intro result reaches terminal
  exact (ReadyCuts.final_values reaches terminal (root t)).trans
    (congrArg some (compiled_normalizes t))

end CCHMNat
