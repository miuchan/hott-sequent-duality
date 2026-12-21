import CubicalNativeNatNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open LexicalRussell.Direct.CutSource.NativeCutProof (replacePremise)

namespace StepSearch

inductive Answer (Witness : Type u) (Absent : Prop) where
  | found : Witness → Answer Witness Absent
  | absent : Absent → Answer Witness Absent

abbrev Inspection {P : Type u} (relation : P → P → Prop) (before : P) :=
  Answer {after : P // relation before after} (∀ after, ¬ relation before after)

abbrev RootQuery (roots : RootRelation) :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true s a), Inspection roots.moves before

private def table : {n : Nat} → {Witness : Fin n → Type u} →
    ((i : Fin n) → Option (Witness i)) → Option (Sigma Witness)
  | 0, _, _ => none
  | n+1, _, entries =>
    ((entries 0).map fun proof => ⟨0, proof⟩).orElse fun _ =>
      (table (fun i : Fin n => entries i.succ)).map fun result => ⟨result.fst.succ, result.snd⟩

private theorem replace_here {I : Type} [DecidableEq I] {Field : I → Type u}
    (fields : (i : I) → Field i) (index : I) (entry : Field index) :
    replacePremise fields index entry index = entry := by
  unfold replacePremise
  rw [dite_eq_left rfl]

private abbrev Candidate {P : Type u} (relation : P → P → Prop) (before : P) :=
  {after : P // relation before after}

private def rootCandidate {roots : RootRelation} (query : RootQuery roots)
    {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true s a) : Option (Candidate (CompatibleStep roots) before) :=
  match query before with
  | .found ⟨after, move⟩ => some ⟨after, .root move⟩
  | .absent _ => none

/-- Search the actual finite native proof contexts. The root checker
is consulted at each visited node; a candidate retains its rebuilt
native derivation and its exact compatible-step proof. -/
def scan {roots : RootRelation} (query : RootQuery roots) :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
      (proof : NativeJudgement true s a) → Option (Candidate (CompatibleStep roots) proof)
  | _, _, _, _, _, proof => (rootCandidate query proof).orElse fun _ =>
    match proof with
    | .supplied _ _ | .variable _ _ => none
    | .substitute rfl cut child => (scan query child).map fun ⟨_, move⟩ => ⟨_, .underCut cut move⟩
    | .lambda form body => (scan query body).map fun ⟨_, move⟩ => ⟨_, .lambda form move⟩
    | .apply form left right =>
      ((scan query left).map fun ⟨_, move⟩ => ⟨_, .applyFn form right move⟩).orElse fun _ =>
        (scan query right).map fun ⟨_, move⟩ => ⟨_, .applyArg form left move⟩
    | .pair form left right =>
      ((scan query left).map fun ⟨_, move⟩ => ⟨_, .pairLeft form right move⟩).orElse fun _ =>
        (scan query right).map fun ⟨_, move⟩ => ⟨_, .pairRight form left move⟩
    | .first form child => (scan query child).map fun ⟨_, move⟩ => ⟨_, .first form move⟩
    | .second form child => (scan query child).map fun ⟨_, move⟩ => ⟨_, .second form move⟩
    | .convert form iso child => (scan query child).map fun ⟨_, move⟩ => ⟨_, .convert form iso move⟩
    | .path body => (scan query body).map fun ⟨_, move⟩ => ⟨_, .path move⟩
    | .pathAt ends body fit =>
      ((scan query body).map fun ⟨_, move⟩ => ⟨_, .pathBody ends fit move⟩).orElse fun _ =>
        (table (fun i : Fin 2 => scan query (ends (i.val != 0)))).map fun ⟨i, ⟨entry, move⟩⟩ =>
          let side := i.val != 0
          ⟨.pathAt (replacePremise ends side entry) body fit,
            .pathEndpoint body fit side (by simpa only [replace_here] using move) (by
              intro j unchanged
              simp only [replacePremise, dite_eq_right unchanged])⟩
    | .pathApply form line child position =>
      (scan query child).map fun ⟨_, move⟩ => ⟨_, .pathApply form line position move⟩
    | .kan (arity := arity) faces form cap walls fit =>
      ((scan query cap).map fun ⟨_, move⟩ => ⟨_, .kanCap faces form walls fit move⟩).orElse fun _ =>
        (table (fun i : Fin arity => scan query (walls i))).map fun ⟨i, ⟨entry, move⟩⟩ =>
          ⟨.kan faces form cap (replacePremise walls i entry) fit,
            .kanWall faces form cap fit i (by simpa only [replace_here] using move) (by
              intro j unchanged
              simp only [replacePremise, dite_eq_right unchanged])⟩
    | .glue formed base part fit =>
      ((scan query base).map fun ⟨_, move⟩ => ⟨_, .glueBase formed part fit move⟩).orElse fun _ =>
        (scan query part).map fun ⟨_, move⟩ => ⟨_, .gluePart formed base fit move⟩
    | .unglue formed child => (scan query child).map fun ⟨_, move⟩ => ⟨_, .unglue formed move⟩
    | .russell meaning code value =>
      ((scan query code).map fun ⟨_, move⟩ => ⟨_, .russellCode meaning value move⟩).orElse fun _ =>
        (scan query value).map fun ⟨_, move⟩ => ⟨_, .russellValue meaning code move⟩
termination_by structural _ _ _ _ _ proof => proof

private theorem some_orElse {P : Type u} (left : Option P) (right : Unit → Option P) :
    (left.orElse right).isSome = (left.isSome || (right ()).isSome) := by
  cases left <;> rfl

private theorem rootCandidate_complete {roots : RootRelation} (query : RootQuery roots)
    {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {before after : NativeJudgement true s a} (step : roots.moves before after) :
    (rootCandidate query before).isSome = true := by
  unfold rootCandidate
  split
  · rfl
  · rename_i denied selected
    exact (denied after step).elim

private theorem table_complete {n : Nat} {Witness : Fin n → Type u}
    (entries : (i : Fin n) → Option (Witness i)) (i : Fin n)
    (present : (entries i).isSome = true) : (table entries).isSome = true := by
  induction n with
  | zero => exact i.elim0
  | succ n prior =>
    cases i using Fin.cases
    · simp [table, present]
    · rename_i old
      have below := prior (fun i => entries i.succ) old present
      simp [table, below]

/-- Every possible compatible step witnesses nonemptiness of the
deterministic search. In particular the failure test is definitive. -/
theorem scan_complete {roots : RootRelation} (query : RootQuery roots)
    {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {before after : NativeJudgement true s a} (step : CompatibleStep roots before after) :
    (scan query before).isSome = true := by
  induction step with
  | root head =>
    rw [scan.eq_def, some_orElse, rootCandidate_complete query head]
    rfl
  | underCut code _ child => simp [scan, child]
  | lambda form _ child => simp [scan, child]
  | applyFn form argument _ child => simp [scan, child]
  | applyArg form function _ child => simp [scan, child]
  | pairLeft form tail _ child => simp [scan, child]
  | pairRight form head _ child => simp [scan, child]
  | first form _ child => simp [scan, child]
  | second form _ child => simp [scan, child]
  | convert form iso _ child => simp [scan, child]
  | path _ child => simp [scan, child]
  | pathBody ends fit _ child => simp [scan, child]
  | @pathEndpoint c n s family member ends body fit original _ side _ _ child =>
    have found : (table (fun i : Fin 2 => scan query (original (i.val != 0)))).isSome = true := by
      cases side
      · exact table_complete (fun i : Fin 2 => scan query (original (i.val != 0))) 0 child
      · exact table_complete (fun i : Fin 2 => scan query (original (i.val != 0))) 1 child
    simp [scan, found]
  | pathApply form line position _ child => simp [scan, child]
  | kanCap faces form walls fit _ child => simp [scan, child]
  | @kanWall c n s arity faces ambient form cap sides base fit original _ row _ _ child =>
    have found := table_complete (fun i => scan query (original i)) row child
    simp [scan, found]
  | glueBase formed side fit _ child => simp [scan, child]
  | gluePart formed head fit _ child => simp [scan, child]
  | unglue formed _ child => simp [scan, child]
  | russellCode meaning body _ child => simp [scan, child]
  | russellValue meaning head _ child => simp [scan, child]

def inspect {roots : RootRelation} (query : RootQuery roots)
    {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true s a) : Inspection (CompatibleStep roots) before :=
  match result : scan query before with
  | some hit => .found hit
  | none => .absent fun after step => by
    have found := scan_complete query step
    rw [result] at found
    contradiction

/-- Structural cut dispatch uses the original cut constructor and the
computable explicit-cut count. A cut without a cut-free operand is
searched in its operand instead. -/
def cutCandidate :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
      (proof : NativeJudgement true s a) → Option (Candidate innermostCutRoots.moves proof)
  | _, _, target, _, _, .substitute rfl cut child =>
    if clear : child.explicitCuts = 0 then
      let body := child.normalizeCuts
      have same : body.allowCuts = child :=
        (InnermostCut.eq_normal_of_terminal child ((InnermostCut.terminal_iff child).mpr clear)).symm
      let contracted := (body.eliminateAlong target _).allowCuts
      some ⟨contracted, (congrArg (NativeJudgement.substitute rfl cut) same) ▸ InnermostCutRoot.contract cut body⟩
    else none
  | _, _, _, _, _, _ => none

private theorem cutCandidate_complete {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {before after : NativeJudgement true s a} (step : innermostCutRoots.moves before after) :
    (cutCandidate before).isSome = true := by
  change InnermostCutRoot before after at step
  cases step with
  | contract code body => simp [cutCandidate, allowCuts_count]

def cutQuery : RootQuery innermostCutRoots := fun before =>
  match result : cutCandidate before with
  | some hit => .found hit
  | none => .absent fun _ step => by
    have found := cutCandidate_complete step
    rw [result] at found
    contradiction

end StepSearch
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization

open NativeJudgement (CompatibleStep RootRelation innermostCutRoots)
open NativeJudgement.StepSearch (Inspection RootQuery)
open RecursiveSystemTerms (pack)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

private inductive IntroductionTag where
  | lambda | pair | path | pathAt | glue | other
  deriving BEq

private def introductionTag : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement true s a → IntroductionTag
  | _, _, _, _, _, .lambda _ _ => .lambda
  | _, _, _, _, _, .pair _ _ _ => .pair
  | _, _, _, _, _, .path _ => .path
  | _, _, _, _, _, .pathAt _ _ _ => .pathAt
  | _, _, _, _, _, .glue _ _ _ _ => .glue
  | _, _, _, _, _, _ => .other

/-- A semantic principal check is needed only on these actual native
constructor shapes. In particular ordinary variables, introductions
and conversion wrappers are searched structurally without a query. -/
def principalHead : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement true s a → Bool
  | _, _, _, _, _, .apply _ function _ => introductionTag function == .lambda
  | _, _, _, _, _, .first _ operand => introductionTag operand == .pair
  | _, _, _, _, _, .second _ operand => introductionTag operand == .pair
  | _, _, _, _, _, .pathApply _ _ line _ => introductionTag line == .path || introductionTag line == .pathAt
  | _, _, _, _, _, .unglue _ glued => introductionTag glued == .glue
  | _, _, _, _, _, .kan _ _ _ _ _ => true
  | _, _, _, _, _, _ => false

private theorem packed_principalHead {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {first next : NativeCutProof s}
    (step : (((ComputedPathBeta first next ∨ OrdinaryBeta first next) ∨ DeclaredPathRoot first next) ∨
      (GlueBeta first next ∨ KanFullBeta first next)) ∨ LeafRoot first next) :
    principalHead first.proof = true := by
  rcases step with (((computed | ordinary) | declared) | (glue | kan)) | nat
  · cases computed
    rfl
  · cases ordinary <;> rfl
  · cases declared <;> rfl
  · cases glue <;> rfl
  · cases kan
    rfl
  · cases nat <;> rfl

theorem principalHead_required {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (step : strategyRoots.moves first next) : principalHead first = true :=
  packed_principalHead (first := pack first) (next := pack next) step

/-- A local principal check returns a proof and concrete reduct, or
certifies that no principal root is available. It is queried only at
syntactically admissible heads; ordinary structural cuts are handled
without this interface. -/
abbrev PrincipalQuery :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true s a), principalHead before = true → Inspection strategyRoots.moves before

def strategyQuery (principal : PrincipalQuery) : RootQuery (innermostCutRoots.union strategyRoots) :=
  fun before =>
    match NativeJudgement.StepSearch.cutQuery before with
    | .found ⟨result, cutStep⟩ => .found ⟨result, .inl cutStep⟩
    | .absent noCut =>
      if eligible : principalHead before = true then
        match principal before eligible with
        | .found ⟨result, move⟩ => .found ⟨result, .inr move⟩
        | .absent noPrincipal => .absent fun target step => step.elim (noCut target) (noPrincipal target)
      else
        .absent fun target step => step.elim (noCut target) (fun move => eligible (principalHead_required move))

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

private noncomputable def rank (input : NativeCutProof s) : Nat × Nat :=
  (sizeOf input.proof.tree, input.proof.explicitCuts)

private theorem rank_decreases {first next : NativeCutProof s} (step : Strategy first next) :
    Prod.Lex (· < ·) (· < ·) (rank next) (rank first) := by
  rcases step with structural | principal
  · cases structural with
    | atProof move =>
      unfold rank
      rw [move.tree_eq]
      exact Prod.Lex.right _ move.decreases
  · exact Prod.Lex.left _ _ (principal.decreases_tree
      (RootRelation.union_decreasesTree boundaryPrincipalRoots_decreasesTree leafRoots_decreasesTree))

structure Result (first : NativeCutProof s) where
  terminal : NativeCutProof s
  trace : ReductionPath Strategy first terminal
  noMove : ∀ next, ¬ ContextualNatBoundaryComputation terminal next

/-- Iterate the deterministic structural traversal using the original
proof-tree/cut rank. Failure of this strategy search guarantees a
terminal for the entire combined native relation. -/
def runSearch (principal : PrincipalQuery) (first : NativeCutProof s) : Result first :=
  match NativeJudgement.StepSearch.inspect (strategyQuery principal) first.proof with
  | .absent noStep =>
    ⟨first, .refl _, fun next moves => by
      obtain ⟨candidate, progress⟩ := strategy_progress moves
      cases contextualComputation_iff_compatible.mp progress with
      | atProof step => exact noStep _ step⟩
  | .found ⟨proof, reduction⟩ =>
    let next := pack proof
    have step : Strategy first next :=
      contextualComputation_iff_compatible.mpr (by
        cases first
        exact .atProof reduction)
    let finish := runSearch principal next
    ⟨finish.terminal, .more step finish.trace, finish.noMove⟩
termination_by rank first
decreasing_by exact rank_decreases step

theorem Result.reads {first : NativeCutProof s} (result : Result first) :
    result.terminal.inferredMember = first.inferredMember :=
  (natBoundary_trace_reads (result.trace.lift id
    (fun step => ReductionPath.single (strategy_includes step)))).symm

def Result.reading {first : NativeCutProof s} (result : Result first) : SurfaceReading s :=
  result.terminal.normalReading

theorem Result.reading_exact {first : NativeCutProof s} (result : Result first) :
    ofReading result.reading = result.terminal := by
  rw [Result.reading, ofReading_normalReading]
  have noCut : ∀ next, ¬ NativeJudgement.InnermostCut result.terminal.proof next := by
    intro next step
    exact result.noMove (pack next) (.inl (.atProof step))
  exact congrArg (NativeCutProof.mk result.terminal.type result.terminal.member)
    (NativeJudgement.InnermostCut.eq_normal_of_terminal result.terminal.proof noCut).symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization
