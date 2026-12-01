import CubicalParameterContextReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

/-- An executable, complete choice among the principal moves at a node. -/
structure RootSelector (rule : RootRule) where
  next : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} (term : ParameterRaw scope),
    Option {target : ParameterRaw scope // rule.moves term target}
  exhausted : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} (term : ParameterRaw scope),
    next term = none → ∀ target, ¬ rule.moves term target

abbrev ContextReduct {context : Presheaf.{0}} {scope : Telescope context count}
    (rule : RootRule) (term : ParameterRaw scope) :=
  {target : ParameterRaw scope // ContextStep rule term target}

private theorem orElse_none_iff {α : Type u} (first : Option α) (fallback : Unit → Option α) :
    first.orElse fallback = none ↔ first = none ∧ fallback () = none := by
  cases first <;> simp [Option.orElse]

/-- A dependent finite scan returns the index together with the result
in exactly the type of that index. -/
private def findEntry : {n : Nat} → {V : Fin n → Type u} →
    ((i : Fin n) → Option (V i)) → Option (Sigma V)
  | 0, _, _ => none
  | n+1, _, test =>
    ((test 0).map (fun value => ⟨0, value⟩)).orElse fun _ =>
      (findEntry (fun i : Fin n => test i.succ)).map (fun later => ⟨later.1.succ, later.2⟩)

private theorem findEntry_none_iff {n : Nat} {V : Fin n → Type u} (test : (i : Fin n) → Option (V i)) :
    findEntry test = none ↔ ∀ i, test i = none := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact i.elim0
    · intro _
      rfl
  | succ n ih =>
    rw [findEntry, orElse_none_iff, Option.map_eq_none_iff, Option.map_eq_none_iff, ih]
    exact ⟨fun ⟨head, tail⟩ i => Fin.cases head tail i, fun all => ⟨all 0, fun i => all i.succ⟩⟩

private def replaceEntry {n : Nat} {V : Fin n → Type u} (entries : ∀ i, V i) (index : Fin n)
    (entry : V index) (row : Fin n) : V row :=
  if same : row = index then same.symm ▸ entry else entries row

private theorem replaceEntry_same {n : Nat} {V : Fin n → Type u} (entries : ∀ i, V i) (index : Fin n)
    (entry : V index) : replaceEntry entries index entry index = entry := by
  simp [replaceEntry]

private theorem replaceEntry_other {n : Nat} {V : Fin n → Type u} (entries : ∀ i, V i) (index : Fin n)
    (entry : V index) (row : Fin n) (different : row ≠ index) :
    replaceEntry entries index entry row = entries row := by
  simp [replaceEntry, different]

namespace RootSelector

/-- Look first at the node itself, then at its operands in written
order. The Kan scan visits each whole wall in its own actual scope. -/
def locate {rule : RootRule} (selector : RootSelector rule) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
      (term : ParameterRaw scope) → Option (ContextReduct rule term)
  | _, _, _, term =>
    ((selector.next term).map (fun found => ⟨found.val, .root found.property⟩)).orElse fun _ =>
      match term with
      | .given _ _ | .variable _ _ => none
      | .lambda form body =>
        (locate selector body).map (fun step => ⟨_, .lambda form step.property⟩)
      | .apply head tail fn arg =>
        ((locate selector fn).map (fun step => ⟨_, .applyFn head tail arg step.property⟩)).orElse fun _ =>
          (locate selector arg).map (fun step => ⟨_, .applyArg head tail fn step.property⟩)
      | .pair head tail left right =>
        ((locate selector left).map (fun step => ⟨_, .pairLeft head tail right step.property⟩)).orElse fun _ =>
          (locate selector right).map (fun step => ⟨_, .pairRight head tail left step.property⟩)
      | .first head tail child =>
        (locate selector child).map (fun step => ⟨_, .projectFirst head tail step.property⟩)
      | .second head tail child =>
        (locate selector child).map (fun step => ⟨_, .projectSecond head tail step.property⟩)
      | .substitute newScope written child =>
        (locate selector child).map (fun step => ⟨_, .substitute newScope written step.property⟩)
      | .ascribe form child =>
        (locate selector child).map (fun step => ⟨_, .ascribe form step.property⟩)
      | .pathAbstract body =>
        (locate selector body).map (fun step => ⟨_, .abstract step.property⟩)
      | .pathAbstractAt written lower upper body =>
        ((locate selector lower).map (fun step => ⟨_, .declaredLower written upper body step.property⟩)).orElse fun _ =>
          ((locate selector upper).map (fun step => ⟨_, .declaredUpper written lower body step.property⟩)).orElse fun _ =>
            (locate selector body).map (fun step => ⟨_, .declaredBody written lower upper step.property⟩)
      | .pathApply path position =>
        (locate selector path).map (fun step => ⟨_, .application position step.property⟩)
      | .glue formed agreement base part =>
        ((locate selector base).map (fun step => ⟨_, .glueBase formed agreement part step.property⟩)).orElse fun _ =>
          (locate selector part).map (fun step => ⟨_, .gluePart formed agreement base step.property⟩)
      | .unglue child =>
        (locate selector child).map (fun step => ⟨_, .unglue step.property⟩)
      | .ascribeRussell form meaning code value =>
        ((locate selector code).map (fun step => ⟨_, .russellCode form meaning value step.property⟩)).orElse fun _ =>
          (locate selector value).map (fun step => ⟨_, .russellValue form meaning code step.property⟩)
      | .compose written cap walls =>
        ((locate selector cap).map (fun step => ⟨_, .composeCap written walls step.property⟩)).orElse fun _ =>
          (findEntry (fun i => locate selector (walls i))).map fun (found : Sigma fun i => ContextReduct rule (walls i)) =>
            let index := found.1
            let newWalls := replaceEntry walls index found.2.val
            have reduces : ContextStep rule (walls index) (newWalls index) :=
              Eq.mp (congrArg (ContextStep rule (walls index)) (replaceEntry_same walls index found.2.val).symm)
                found.2.property
            ⟨.compose written cap newWalls,
              .composeWall written cap index reduces (fun i different => (replaceEntry_other walls index _ i different).symm)⟩

private theorem impossible_failure {rule : RootRule} (selector : RootSelector rule)
    {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw scope}
    (move : ContextStep rule first next) : selector.locate first = none → False := by
  induction move with
  | root direct =>
    intro failure
    rw [locate.eq_def, orElse_none_iff, Option.map_eq_none_iff] at failure
    exact selector.exhausted _ failure.1 _ direct
  | composeWall written cap index changed others ih =>
    intro failure
    rw [locate] at failure
    simp only [orElse_none_iff, Option.map_eq_none_iff, findEntry_none_iff] at failure
    exact ih (failure.2.2 index)
  | _ =>
    intro failure
    rw [locate] at failure
    simp_all only [orElse_none_iff, Option.map_eq_none_iff]

/-- Failure of the search is equivalent to absence of any compatible
one-step reduction at this term. -/
theorem locate_none_iff {rule : RootRule} (selector : RootSelector rule)
    {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) :
    selector.locate term = none ↔ ∀ target, ¬ ContextStep rule term target := by
  constructor
  · intro failure target move
    exact impossible_failure selector move failure
  · intro irreducible
    cases answer : selector.locate term with
    | none => rfl
    | some found => exact (irreducible found.val found.property).elim

theorem locate_isSome_iff {rule : RootRule} (selector : RootSelector rule)
    {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) :
    (selector.locate term).isSome = true ↔ ∃ target, ContextStep rule term target := by
  cases selected : selector.locate term with
  | none =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨target, move⟩
      exact ((selector.locate_none_iff term).mp selected target move).elim
  | some found =>
    exact ⟨fun _ => ⟨found.val, found.property⟩, fun _ => rfl⟩

end RootSelector

private def testLaterEntry (i : Fin 2) : Option (Fin (i.val + 1)) :=
  Fin.cases none (fun row => some ⟨1, by change 1 < row.val.succ + 1; omega⟩) i

#guard ((findEntry testLaterEntry).map fun result => (result.1.val, result.2.val)) == some (1, 1)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
