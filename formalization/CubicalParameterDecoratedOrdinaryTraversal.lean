import CubicalParameterDecoratedHeadMatching

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NatCubical.SimpleFunctions (ReductionPath)

private def findTable {n : Nat} {Result : Fin n → Type u} (select : (i : Fin n) → Option (Result i)) :
    List (Fin n) → Option (Sigma Result)
  | [] => none
  | i :: rest => (select i).map (fun found => ⟨i, found⟩) |>.orElse fun _ => findTable select rest

private def replaceRow {n : Nat} {Item : Fin n → Type u} (table : ∀ i, Item i) (j : Fin n) (changed : Item j) :
    ∀ i, Item i :=
  fun i => if atRow : j = i then atRow ▸ changed else table i

/-- Find a selected ordinary contraction at arbitrary depth. Every
compatibility case is typed by the actual section, including a whole
wall in its own face and dimension scope. -/
def locateOrdinary (matching : OrdinaryHeadMatching) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} →
    (source : ParameterDecorated scope member) → Option (Replacement source)
  | _, _, _, _, _, .given .. | _, _, _, _, _, .variable .. => none
  | _, _, _, _, _, .lambda form body =>
    (locateOrdinary matching body).map fun found =>
      ⟨.lambda form found.term, by exact congrArg (Derivation.pi form) found.formation⟩
  | _, _, _, _, _, .apply form fn arg =>
    (contractOrdinaryHead matching (.apply form fn arg)).orElse fun _ =>
      ((locateOrdinary matching fn).map fun found => ⟨.apply form found.term arg, rfl⟩).orElse fun _ =>
        (locateOrdinary matching arg).map fun found => ⟨.apply form fn found.term, rfl⟩
  | _, _, _, _, _, .pair form left right =>
    ((locateOrdinary matching left).map fun found =>
        ⟨.pair form found.term right, congrArg (fun head => Derivation.sigma head form) found.formation⟩).orElse fun _ =>
      (locateOrdinary matching right).map fun found => ⟨.pair form left found.term, rfl⟩
  | _, _, _, _, _, .first form operand =>
    (contractOrdinaryHead matching (.first form operand)).orElse fun _ =>
      (locateOrdinary matching operand).map fun found => ⟨.first form found.term, rfl⟩
  | _, _, _, _, _, .second form operand =>
    (contractOrdinaryHead matching (.second form operand)).orElse fun _ =>
      (locateOrdinary matching operand).map fun found => ⟨.second form found.term, rfl⟩
  | _, _, _, _, _, .convert form certificate term =>
    (locateOrdinary matching term).map fun found => ⟨.convert form certificate found.term, rfl⟩
  | _, _, _, _, _, .pathAbstract body =>
    (locateOrdinary matching body).map fun found =>
      ⟨.pathAbstract found.term, by exact congrArg (fun form => DependentPaths.formPath form _) found.formation⟩
  | _, _, _, _, _, .pathAbstractAt ends body checks =>
    ((locateOrdinary matching (ends false)).map fun found =>
        ⟨.pathAbstractAt (fun side => match side with | false => found.term | true => ends true) body checks, rfl⟩).orElse fun _ =>
      ((locateOrdinary matching (ends true)).map fun found =>
        ⟨.pathAbstractAt (fun side => match side with | false => ends false | true => found.term) body checks, rfl⟩).orElse fun _ =>
        (locateOrdinary matching body).map fun found =>
          ⟨.pathAbstractAt ends found.term checks,
            by exact congrArg (fun form => DependentPaths.formPath form _) found.formation⟩
  | _, _, _, _, _, .pathApply form line term written position denotes =>
    (locateOrdinary matching term).map fun found => ⟨.pathApply form line found.term written position denotes, rfl⟩
  | _, _, _, _, _, .compose faces written denotes form cap walls checks =>
    ((locateOrdinary matching cap).map fun found =>
      ⟨.compose faces written denotes form found.term walls checks, rfl⟩).orElse fun _ =>
        (findTable (fun i => locateOrdinary matching (walls i)) (List.finRange _)).map fun found =>
          ⟨.compose faces written denotes form cap (replaceRow walls found.1 found.2.term) checks, rfl⟩
  | _, _, _, _, _, .glue formed base part checks =>
    ((locateOrdinary matching base).map fun found =>
      ⟨.glue formed found.term part checks, rfl⟩).orElse fun _ =>
        (locateOrdinary matching part).map fun found => ⟨.glue formed base found.term checks, rfl⟩
  | _, _, _, _, _, .unglue formed term =>
    (locateOrdinary matching term).map fun found => ⟨.unglue formed found.term, rfl⟩
  | _, _, _, _, _, .ascribeRussell meaning code value =>
    ((locateOrdinary matching code).map fun found =>
      ⟨.ascribeRussell meaning found.term value, rfl⟩).orElse fun _ =>
        (locateOrdinary matching value).map fun found => ⟨.ascribeRussell meaning code found.term, rfl⟩

private theorem orElse_none {A : Type u} {first : Option A} {later : Unit → Option A} :
    first.orElse later = none ↔ first = none ∧ later () = none := by
  cases first <;> simp [Option.orElse]

private theorem findTable_none {n : Nat} {Result : Fin n → Type u} (select : (i : Fin n) → Option (Result i))
    (rows : List (Fin n)) :
    findTable select rows = none ↔ ∀ i ∈ rows, select i = none := by
  induction rows with
  | nil => simp [findTable]
  | cons i rest ih =>
    simp only [findTable, orElse_none, Option.map_eq_none_iff, ih, List.mem_cons]
    exact ⟨fun ⟨here, later⟩ j present => by
      rcases present with rfl | listed
      · exact here
      · exact later j listed,
      fun absent => ⟨absent i (.inl rfl), fun j listed => absent j (.inr listed)⟩⟩

/-- Every written subtree has exhausted the ordinary head matcher
with the available equality and identity evidence. -/
def OrdinaryNormal (matching : OrdinaryHeadMatching) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → ParameterDecorated scope member → Prop
  | _, _, _, _, _, .given .. | _, _, _, _, _, .variable .. => True
  | _, _, _, _, _, .lambda _ term | _, _, _, _, _, .convert _ _ term | _, _, _, _, _, .pathAbstract term
  | _, _, _, _, _, .pathApply _ _ term _ _ _ | _, _, _, _, _, .unglue _ term => term.OrdinaryNormal matching
  | _, _, _, _, _, .apply form fn arg =>
    contractOrdinaryHead matching (.apply form fn arg) = none ∧ fn.OrdinaryNormal matching ∧ arg.OrdinaryNormal matching
  | _, _, _, _, _, .first form operand =>
    contractOrdinaryHead matching (.first form operand) = none ∧ operand.OrdinaryNormal matching
  | _, _, _, _, _, .second form operand =>
    contractOrdinaryHead matching (.second form operand) = none ∧ operand.OrdinaryNormal matching
  | _, _, _, _, _, .pair _ left right | _, _, _, _, _, .glue _ left right _
  | _, _, _, _, _, .ascribeRussell _ left right => left.OrdinaryNormal matching ∧ right.OrdinaryNormal matching
  | _, _, _, _, _, .pathAbstractAt ends body _ =>
    (ends false).OrdinaryNormal matching ∧ (ends true).OrdinaryNormal matching ∧ body.OrdinaryNormal matching
  | _, _, _, _, _, .compose _ _ _ _ cap walls _ =>
    cap.OrdinaryNormal matching ∧ ∀ i, (walls i).OrdinaryNormal matching

theorem locateOrdinary_none_iff {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} (matching : OrdinaryHeadMatching) (term : ParameterDecorated scope member) :
    term.locateOrdinary matching = none ↔ term.OrdinaryNormal matching := by
  induction term <;>
    simp_all only [locateOrdinary, OrdinaryNormal, orElse_none, Option.map_eq_none_iff, findTable_none,
      List.mem_finRange, forall_const, iff_self]

def SelectedOrdinaryStep {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (matching : OrdinaryHeadMatching)
    (first next : ParameterDecorated scope member) : Prop :=
  ∃ found, first.locateOrdinary matching = some found ∧ next = found.term

structure OrdinaryRun {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (matching : OrdinaryHeadMatching)
    (source : ParameterDecorated scope member) where
  result : Replacement source
  path : ReductionPath (SelectedOrdinaryStep matching) source result.term
  done : Bool
  exact : done = true ↔ result.term.locateOrdinary matching = none

/-- Bounded iteration gives a finite trace with the exact observed
result. An exhausted budget is distinguished from a locator reporting
that it has no further supported contraction. -/
def runOrdinary {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} (matching : OrdinaryHeadMatching) :
    (budget : Nat) → (source : ParameterDecorated scope member) → OrdinaryRun matching source
  | budget, source =>
    match selected : source.locateOrdinary matching with
    | none => ⟨.refl source, .refl source, true, ⟨fun _ => selected, fun _ => rfl⟩⟩
    | some found =>
      match budget with
      | 0 => ⟨.refl source, .refl source, false, ⟨by simp, fun contradiction => by
          have same := selected.symm.trans contradiction
          contradiction⟩⟩
      | remaining + 1 =>
        let continuation := runOrdinary matching remaining found.term
        ⟨found.thenMove continuation.result, .more ⟨found, selected, rfl⟩ continuation.path,
          continuation.done, continuation.exact⟩

theorem runOrdinary_done_iff {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} (matching : OrdinaryHeadMatching) (budget : Nat)
    (source : ParameterDecorated scope member) :
    (runOrdinary matching budget source).done = true ↔
      (runOrdinary matching budget source).result.term.OrdinaryNormal matching :=
  (runOrdinary matching budget source).exact.trans (locateOrdinary_none_iff matching _)

theorem runOrdinary_fixed {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} (matching : OrdinaryHeadMatching) (budget : Nat)
    (source : ParameterDecorated scope member) (normal : source.OrdinaryNormal matching) :
    (runOrdinary matching budget source).result.term = source := by
  have absent := (locateOrdinary_none_iff matching source).mpr normal
  unfold runOrdinary
  split
  · rfl
  · rename_i _ found
    rw [absent] at found
    contradiction

theorem runOrdinary_reading {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} (matching : OrdinaryHeadMatching) (budget : Nat)
    (source : ParameterDecorated scope member) :
    (runOrdinary matching budget source).result.term.inferredMember = source.inferredMember :=
  (runOrdinary matching budget source).result.reading

theorem runOrdinary_mixed_reading {old new : Presheaf.{0}} {scope : Telescope old count}
    {type : Small old} {member : Section type} (source : ParameterDecorated scope member)
    (target : Telescope new newCount) (change : Map new old) (here there : OrdinaryHeadMatching)
    (beforeBudget afterBudget : Nat) :
    (runOrdinary there afterBudget ((runOrdinary here beforeBudget source).result.term.pull target change)).result.term.inferredMember =
      (runOrdinary there afterBudget (source.pull target change)).result.term.inferredMember := by
  rw [runOrdinary_reading there, runOrdinary_reading there]
  simp only [inferredMember, pull_formation, (runOrdinary here beforeBudget source).result.formation]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated
