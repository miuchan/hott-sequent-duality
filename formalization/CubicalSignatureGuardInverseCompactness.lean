import CubicalSignatureGuardInverseLimits

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed.InverseLimits.Compactness

open VertexPresentation (tower ZeroLiftable)

universe m

section Paths

variable (stage : Nat → Presheaf.{m}) (step : ∀ n, Map (stage (n + 1)) (stage n))

/-- A finite extension along the actual tower, with both endpoints
    and the number of links visible in its type. -/
inductive Path : {n k : Nat} → (stage n).At 0 → (stage k).At 0 → Nat → Prop where
  | stop {n : Nat} (current : (stage n).At 0) : Path current current 0
  | cons {n k depth : Nat} {current : (stage n).At 0} {next : (stage (n + 1)).At 0} {last : (stage k).At 0} :
      (step n).apply next = current → Path next last depth → Path current last (depth + 1)

namespace Path

variable {stage step}

theorem snoc {n k depth : Nat} {current : (stage n).At 0} {last : (stage k).At 0}
    (path : Path stage step current last depth) {higher : (stage (k + 1)).At 0}
    (link : (step k).apply higher = last) : Path stage step current higher (depth + 1) := by
  induction path with
  | stop current => exact .cons link (.stop higher)
  | cons same tail ih => exact .cons same (ih link)

end Path

/-- Some actual finite extension of the stated length exists. -/
def Reaches {n : Nat} (current : (stage n).At 0) (depth : Nat) : Prop :=
  ∃ k, ∃ last : (stage k).At 0, Path stage step current last depth

private theorem path_truncate {n k depth : Nat} {current : (stage n).At 0} {last : (stage k).At 0}
    (path : Path stage step current last depth) (short : Nat) (within : short ≤ depth) :
    Reaches stage step current short := by
  induction path generalizing short with
  | stop v =>
    have hz := Nat.eq_zero_of_le_zero within
    subst short
    exact ⟨_, v, .stop v⟩
  | cons link tail ih =>
    cases short with
    | zero => exact ⟨_, _, .stop _⟩
    | succ short =>
      obtain ⟨_, finish, first⟩ := ih short (Nat.le_of_succ_le_succ within)
      exact ⟨_, finish, .cons link first⟩

theorem reaches_shorten {n : Nat} {current : (stage n).At 0} {small large : Nat}
    (within : small ≤ large) (reach : Reaches stage step current large) : Reaches stage step current small := by
  obtain ⟨_, _, path⟩ := reach
  exact path_truncate stage step path small within

/-- Reachability survives arbitrarily many finite successor steps. -/
def Unbounded {n : Nat} (current : (stage n).At 0) : Prop :=
  ∀ depth, Reaches stage step current depth

def Children {n : Nat} (current : (stage n).At 0) :=
  {next : (stage (n + 1)).At 0 // (step n).apply next = current}

theorem reaches_succ_iff {n depth : Nat} (current : (stage n).At 0) :
    Reaches stage step current (depth + 1) ↔
      ∃ child : Children stage step current, Reaches stage step child.val depth := by
  constructor
  · rintro ⟨_, _, path⟩
    cases path with
    | cons same tail => exact ⟨⟨_, same⟩, ⟨_, _, tail⟩⟩
  · rintro ⟨child, _, _, tail⟩
    exact ⟨_, _, .cons child.property tail⟩

theorem finite_path :
    ∀ n (value : (stage n).At 0), Path stage step ((tower stage step n).apply value) value n
  | 0, value => .stop value
  | n + 1, value => (finite_path n ((step n).apply value)).snoc rfl

theorem unbounded_from_prefixes (finite : ∀ n, ZeroLiftable (tower stage step n))
    (point : (stage 0).At 0) : Unbounded stage step point := by
  intro depth
  obtain ⟨value, over⟩ := finite depth point
  exact ⟨depth, value, over ▸ finite_path stage step depth value⟩

end Paths

private theorem common_bound {A : Type m} (reaches : A → Nat → Prop)
    (truncate : ∀ value {small large}, small ≤ large → reaches value large → reaches value small)
    (choices : List A) (bad : ∀ value ∈ choices, ∃ depth, ¬ reaches value depth) :
    ∃ depth, ∀ value ∈ choices, ¬ reaches value depth := by
  induction choices with
  | nil => exact ⟨0,fun _ present => List.not_mem_nil present |>.elim⟩
  | cons head tail ih =>
    obtain ⟨here, blocksHead⟩ := bad head (List.mem_cons_self)
    obtain ⟨later, blocksTail⟩ := ih (fun value present => bad value (List.mem_cons_of_mem _ present))
    refine ⟨max here later,?_⟩
    intro value present wouldExtend
    rcases List.mem_cons.mp present with same | comesLater
    · subst value
      exact blocksHead (truncate head (Nat.le_max_left _ _) wouldExtend)
    · exact blocksTail value comesLater (truncate value (Nat.le_max_right _ _) wouldExtend)

section Criteria

variable (stage : Nat → Presheaf.{m}) (step : ∀ n, Map (stage (n + 1)) (stage n))

/-- Only children of a still viable exact zero cube are required
    to have a finite listing. -/
structure FiniteChildren {n : Nat} (current : (stage n).At 0) where
  listing : List (Children stage step current)
  complete : ∀ child, child ∈ listing

/-- The images from higher finite stages stabilize on the children
    of the current vertex. This allows infinite child sets. -/
def StableChildren {n : Nat} (current : (stage n).At 0) : Prop :=
  ∃ threshold : Nat, ∀ child : Children stage step current,
    Reaches stage step child.val threshold → Unbounded stage step child.val

/-- Every viable vertex can be extended while retaining viability. -/
def SurvivingSuccessors : Prop :=
  ∀ n (current : (stage n).At 0), Unbounded stage step current →
    ∃ child : Children stage step current, Unbounded stage step child.val

theorem surviving_of_finite
    (finite : ∀ n (current : (stage n).At 0), Unbounded stage step current →
      Nonempty (FiniteChildren stage step current)) : SurvivingSuccessors stage step := by
  intro n current viable
  obtain ⟨children⟩ := finite n current viable
  classical
  apply Classical.byContradiction
  intro none
  have incompatible : ∀ child : Children stage step current, ∃ depth,
      ¬ Reaches stage step child.val depth := by
    intro child
    exact Classical.not_forall.mp (fun forever => none ⟨child,forever⟩)
  obtain ⟨depth, allBlocked⟩ := common_bound
    (fun child : Children stage step current => Reaches stage step child.val)
    (fun _ {_small _large} shorter reaches => reaches_shorten stage step shorter reaches)
    children.listing (fun child _ => incompatible child)
  obtain ⟨next, extendsToDepth⟩ := (reaches_succ_iff stage step current).mp (viable (depth + 1))
  exact allBlocked next (children.complete next) extendsToDepth

theorem surviving_of_stable
    (stable : ∀ n (current : (stage n).At 0), Unbounded stage step current →
      StableChildren stage step current) : SurvivingSuccessors stage step := by
  intro n current viable
  obtain ⟨threshold, stays⟩ := stable n current viable
  obtain ⟨next, extendsToThreshold⟩ := (reaches_succ_iff stage step current).mp (viable (threshold + 1))
  exact ⟨next, stays next extendsToThreshold⟩

/-- Successive choice yields actual coherent zero cubes and exact
    predecessor equalities at every stage. -/
noncomputable def sequenceOfSurvivors (surviving : SurvivingSuccessors stage step)
    (point : (stage 0).At 0) (viable : Unbounded stage step point) :
    {values : Sequence stage step 0 // values.entries 0 = point} := by
  let good (n : Nat) := {value : (stage n).At 0 // Unbounded stage step value}
  let advance (n : Nat) (previous : good n) :
      {child : Children stage step previous.val // Unbounded stage step child.val} :=
    let selected := surviving n previous.val previous.property
    ⟨Classical.choose selected, Classical.choose_spec selected⟩
  let values := Nat.rec (motive := good) ⟨point,viable⟩
    (fun n previous => ⟨(advance n previous).val.val,(advance n previous).property⟩)
  exact ⟨⟨fun n => (values n).val,fun n => (advance n (values n)).val.property⟩,rfl⟩

variable (levels : ∀ n, VertexPresentation (step n))

include levels in
/-- Under a structural infinite-extension policy, finite-prefix
    CCHM fillability and CCHM fillability of the limit coincide. -/
theorem limit_iff_finite_prefixes (surviving : SurvivingSuccessors stage step) :
    Nonempty (CubeLifting.HasFillers (coordinate stage step 0) Cofibrations.original) ↔
      ∀ n, Nonempty (CubeLifting.HasFillers (tower stage step n) Cofibrations.original) := by
  rw [projection_iff stage step levels]
  constructor
  · intro lifts n
    apply (VertexPresentation.tower_original_iff stage step levels n).mpr
    intro point
    obtain ⟨values, over⟩ := lifts point
    exact ⟨⟨values.entries n,(finite_projects_to_zero stage step values n).trans over⟩⟩
  · intro fills point
    have finite (n : Nat) : ZeroLiftable (tower stage step n) :=
      (VertexPresentation.tower_original_iff stage step levels n).mp (fills n)
    exact ⟨sequenceOfSurvivors stage step surviving point (unbounded_from_prefixes stage step finite point)⟩

include levels in
theorem limit_iff_finite_finitely_branching
    (finite : ∀ n (current : (stage n).At 0), Unbounded stage step current →
      Nonempty (FiniteChildren stage step current)) :
    Nonempty (CubeLifting.HasFillers (coordinate stage step 0) Cofibrations.original) ↔
      ∀ n, Nonempty (CubeLifting.HasFillers (tower stage step n) Cofibrations.original) :=
  limit_iff_finite_prefixes stage step levels (surviving_of_finite stage step finite)

include levels in
theorem limit_iff_finite_stabilized
    (stable : ∀ n (current : (stage n).At 0), Unbounded stage step current →
      StableChildren stage step current) :
    Nonempty (CubeLifting.HasFillers (coordinate stage step 0) Cofibrations.original) ↔
      ∀ n, Nonempty (CubeLifting.HasFillers (tower stage step n) Cofibrations.original) :=
  limit_iff_finite_prefixes stage step levels (surviving_of_stable stage step stable)

end Criteria

private theorem finite_of_label_codes {A B : Type m} (encode : A → B) (inj : Function.Injective encode)
    (vocabulary : List B) (covers : ∀ item, encode item ∈ vocabulary) :
    ∃ rows : List A, ∀ item, item ∈ rows := by
  classical
  let back (code : B) : Option A :=
    if witnessed : ∃ item, encode item = code then some (Classical.choose witnessed) else none
  refine ⟨vocabulary.filterMap back,?_⟩
  intro item
  apply List.mem_filterMap.mpr
  refine ⟨encode item,covers item,?_⟩
  have valid : ∃ other, encode other = encode item := ⟨item,rfl⟩
  change (if witnessed : ∃ other, encode other = encode item
    then some (Classical.choose witnessed) else none) = some item
  rw [dite_eq_left valid]
  exact congrArg some (inj (Classical.choose_spec valid))

section ActualGuards

variable {profile : Profile.{m}} (law : Law profile) (model : Algebra profile)
  {X : Presheaf.{m}} (change : Map X (componentBase law model))
  {Shared : profile.SortName → Type m} (pick : ∀ sort, Shared sort → law.Variable sort)
  (data : Data law model change pick)

set_option hygiene false in
local notation "Guards" => anchored law model change pick data

set_option hygiene false in
local notation "Project" => projection law model change pick data

private theorem zero_label_injective (point : X.At 0) :
    Function.Injective (fun entry : {cube : (Guards).At 0 // (Project).apply cube = point} =>
      labelsAt model entry.val.val.2.environment Fin.elim0) := by
  intro first next equal
  have base : first.val.val.1 = next.val.val.1 := first.property.trans next.property.symm
  apply Subtype.ext
  apply Subtype.ext
  obtain ⟨⟨⟨p,source⟩,_⟩,_⟩ := first
  obtain ⟨⟨⟨q,target⟩,_⟩,_⟩ := next
  change p = q at base
  subst q
  apply congrArg (Sigma.mk p)
  apply CubeSolution.ext
  funext sort name
  apply Prod.ext
  · exact (congrArg (fun assignment => assignment sort name) source.assigns).trans
      (congrArg (fun assignment => assignment sort name) target.assigns).symm
  · funext v
    have atZero : v = Fin.elim0 := funext fun index => Fin.elim0 index
    subst v
    exact congrArg (fun assignment => assignment sort name) equal

/-- An actual finite catalogue of possible complete label
    assignments gives a finite fibre of the prescribed guard step,
    even when the base and the component spaces are infinite. -/
theorem anchored_zero_fibre_finite (point : X.At 0) (vocabulary : List (LabelEnv model law.Variable))
    (covers : ∀ entry : {cube : (Guards).At 0 // (Project).apply cube = point},
      labelsAt model entry.val.val.2.environment Fin.elim0 ∈ vocabulary) :
    ∃ listing : List {cube : (Guards).At 0 // (Project).apply cube = point},
      ∀ entry, entry ∈ listing :=
  finite_of_label_codes _ (zero_label_injective law model change pick data point) vocabulary covers

end ActualGuards

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed.InverseLimits.Compactness
