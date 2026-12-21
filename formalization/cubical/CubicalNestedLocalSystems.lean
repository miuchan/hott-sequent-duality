import CubicalRecursiveLocalSystems

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems

open BoundSides (CubeSub Dimension Profile profileDimension)
open LocalSystems (Branch System)

variable {family : Family} {d e : Nat}

mutual

/-- Point systems can occur at any position of the recursive program,
including a side whose enclosing mask makes that system total. -/
inductive Expr : Family → Nat → Type 1
  | ordinary {family : Family} {d : Nat} : Term family d → Expr family d
  | unary {source target : Family} {d : Nat} : Unary source target → Expr source d → Expr target d
  | binary {left right target : Family} {d : Nat} :
      Binary left right target → Expr left d → Expr right d → Expr target d
  | compose {family : Family} {d : Nat} :
      family.context.Code (d+1) → Expr family d → Lines family d → Expr family d
  | system {family : Family} {d : Nat} : family.context.Code d → Points family d → Expr family d

inductive Lines : Family → Nat → Type 1
  | nil {family : Family} {d : Nat} : Lines family d
  | cons {family : Family} {d : Nat} :
      Dimension d → Expr family (d+1) → Lines family d → Lines family d

inductive Points : Family → Nat → Type 1
  | nil {family : Family} {d : Nat} : Points family d
  | cons {family : Family} {d : Nat} :
      Dimension d → Expr family d → Points family d → Points family d

end

structure CheckedTerm (family : Family) (d : Nat) where
  program : Term family d
  code : family.Code d
  accepted : program.inferCode = some code

def certify (program : Term family d) : Option (CheckedTerm family d) :=
  match found : program.inferCode with
  | none => none
  | some code => some ⟨program, code, found⟩

structure PointRow (family : Family) (d : Nat) where
  guard : Dimension d
  result : CheckedTerm family d

/-- The finite system compares the codes of already checked chart
programs. Its selected program can still retain its own derivation. -/
def codeSystem (base : family.context.Code d) (rows : List (PointRow family d)) : System family d :=
  ⟨base, rows.map (fun row => ⟨row.guard, .given row.result.code⟩)⟩

private def fullRow (rows : List (PointRow family d)) : Option (PointRow family d) :=
  rows.find? (fun row => (.face row.guard : GeneratedGuard d).check CubeSub.identity)

def finishSystem (base : family.context.Code d) (rows : List (PointRow family d)) :
    Option (CheckedTerm family d) :=
  if (codeSystem base rows).check then (fullRow rows).map PointRow.result else none

private theorem fullRow_active (base : family.context.Code d) (rows : List (PointRow family d)) :
    (fullRow rows).isSome = true ↔ (Extent.formula (codeSystem base rows).face).holds CubeSub.identity := by
  rw [fullRow, List.find?_isSome, (codeSystem base rows).face_active]
  constructor
  · rintro ⟨row, listed, full⟩
    exact ⟨⟨row.guard, .given row.result.code⟩, List.mem_map.mpr ⟨row, listed, rfl⟩,
      (GeneratedGuard.check_iff _ _).mp full⟩
  · rintro ⟨branch, member, active⟩
    obtain ⟨row, listed, rfl⟩ := List.mem_map.mp member
    exact ⟨row, listed, (GeneratedGuard.check_iff _ _).mpr active⟩

theorem finishSystem_iff (base : family.context.Code d) (rows : List (PointRow family d)) :
    (finishSystem base rows).isSome = true ↔
      (codeSystem base rows).Valid ∧ (Extent.formula (codeSystem base rows).face).holds CubeSub.identity := by
  by_cases valid : (codeSystem base rows).check = true
  · rw [finishSystem, ite_eq_left valid, Option.isSome_map, fullRow_active, and_iff_right]
    exact ((codeSystem base rows).check_iff).mp valid
  · rw [finishSystem, ite_eq_right valid]
    exact ⟨fun impossible => False.elim (Bool.noConfusion impossible),
      fun found => (valid (((codeSystem base rows).check_iff).mpr found.1)).elim⟩

theorem finishSystem_member (base : family.context.Code d) (rows : List (PointRow family d))
    {result : CheckedTerm family d} (accepted : finishSystem base rows = some result) :
    ∃ row ∈ rows, row.result = result ∧ (Extent.formula row.guard).holds CubeSub.identity := by
  unfold finishSystem at accepted
  split at accepted
  · obtain ⟨row, found, equality⟩ := Option.map_eq_some_iff.mp accepted
    have selected := List.find?_some
      (p := fun row : PointRow family d => (.face row.guard : GeneratedGuard d).check CubeSub.identity) found
    exact ⟨row, List.mem_of_find?_eq_some found, equality, (GeneratedGuard.check_iff _ _).mp selected⟩
  · cases accepted

theorem finishSystem_over (base : family.context.Code d) (rows : List (PointRow family d))
    {result : CheckedTerm family d} (accepted : finishSystem base rows = some result) :
    family.type.family.projection.apply (family.codes.denote result.code) = family.context.denote base := by
  have valid := ((finishSystem_iff base rows).mp (by simp [accepted])).1
  obtain ⟨row, listed, same, active⟩ := finishSystem_member base rows accepted
  let branch : Branch family d := ⟨row.guard, .given row.result.code⟩
  have inSystem : branch ∈ (codeSystem base rows).branches := List.mem_map.mpr ⟨row, listed, rfl⟩
  obtain ⟨code, read, above⟩ := valid.over branch inSystem CubeSub.identity active
  change some (family.codes.rename row.result.code CubeSub.identity) = some code at read
  rw [← Option.some.inj read] at above
  rw [family.codes.rename_denote, family.type.family.total.identity, family.context.family.identity] at above
  rw [← same]
  exact above

/-- After further restriction the selected full branch and every
other active prepared branch denote the same actual member. -/
theorem finishSystem_agrees (base : family.context.Code d) (rows : List (PointRow family d))
    {result : CheckedTerm family d} (accepted : finishSystem base rows = some result)
    (sub : CubeSub d e) {branch : PointRow family d} (listed : branch ∈ rows)
    (active : (Extent.formula branch.guard).holds sub) :
    family.restrict (family.codes.denote result.code) sub =
      family.restrict (family.codes.denote branch.result.code) sub := by
  have valid := ((finishSystem_iff base rows).mp (by simp [accepted])).1
  obtain ⟨chosen, present, same, onChosen⟩ := finishSystem_member base rows accepted
  let first : Branch family d := ⟨chosen.guard, .given chosen.result.code⟩
  let next : Branch family d := ⟨branch.guard, .given branch.result.code⟩
  have activeChosen : (Extent.formula chosen.guard).holds sub := (Extent.formula _).stable onChosen sub
  obtain ⟨l, r, left, right, value⟩ := valid.overlap first (List.mem_map.mpr ⟨chosen, present, rfl⟩)
    next (List.mem_map.mpr ⟨branch, listed, rfl⟩) sub activeChosen active
  change some (family.codes.rename chosen.result.code sub) = some l at left
  change some (family.codes.rename branch.result.code sub) = some r at right
  rw [← Option.some.inj left, ← Option.some.inj right] at value
  simpa only [family.codes.rename_denote, same] using value

def atCharts (face : Dimension d) (read : Profile d → Option α) : Option (List (Profile d × α)) :=
  (FaceCharts.canonical face).mapM fun chart => (read chart).map (fun value => (chart, value))

mutual

/-- The finite compiler recurses only into strict source subterms,
with an accumulated signed map that includes the selected chart. -/
def Expr.elaborate : {family : Family} → {d e : Nat} → Expr family d → CubeSub d e → Option (CheckedTerm family e)
  | _, _, _, .ordinary term, sub => certify (RecursiveMasks.lower term sub)
  | _, _, _, .unary rule child, sub => do
    let value ← child.elaborate sub
    certify (.unary rule value.program)
  | _, _, _, .binary rule left right, sub => do
    let first ← left.elaborate sub
    let next ← right.elaborate sub
    certify (.binary rule first.program next.program)
  | family, _, _, .compose base cap sides, sub => do
    let value ← cap.elaborate sub
    let wall ← sides.elaborate sub
    certify (.compose (family.context.rename base sub.lift) value.program wall)
  | family, _, _, .system base branches, sub => do
    let rows ← branches.elaborate sub
    finishSystem (family.context.rename base sub) rows

def Lines.elaborate : {family : Family} → {d e : Nat} → Lines family d → CubeSub d e → Option (Rows family e)
  | _, _, _, .nil, _ => some .nil
  | _, _, _, .cons face body rest, sub => do
    let charts ← atCharts (face.subst sub) fun chart =>
      body.elaborate (sub.thenDo (GeneratedGuard.clampClause chart)).lift
    let tail ← rest.elaborate sub
    return charts.foldr (fun (chart, result) tail =>
      .cons (profileDimension chart) result.program tail) tail

def Points.elaborate : {family : Family} → {d e : Nat} → Points family d → CubeSub d e →
    Option (List (PointRow family e))
  | _, _, _, .nil, _ => some []
  | _, _, _, .cons face body rest, sub => do
    let charts ← atCharts (face.subst sub) fun chart =>
      body.elaborate (sub.thenDo (GeneratedGuard.clampClause chart))
    let tail ← rest.elaborate sub
    return (charts.map fun (chart, result) => ⟨profileDimension chart, result⟩) ++ tail

end

def Expr.inferAt (expression : Expr family d) (sub : CubeSub d e) : Option (family.Code e) :=
  (expression.elaborate sub).map CheckedTerm.code

def Expr.normalAt (expression : Expr family d) (sub : CubeSub d e) : Option (Term family e) :=
  (expression.elaborate sub).map (fun found => .given found.code)

def Expr.compileAt (expression : Expr family d) (sub : CubeSub d e) :
    Option (CheckedKanJudgement.AcceptedJudgement family.context.family family.type e) :=
  (expression.elaborate sub).bind (fun found => found.program.compile)

theorem Expr.compileAt_accepted (expression : Expr family d) (sub : CubeSub d e) :
    (expression.compileAt sub).isSome = true ↔ (expression.inferAt sub).isSome = true := by
  cases result : expression.elaborate sub with
  | none => simp [Expr.compileAt, Expr.inferAt, result]
  | some found =>
    have comp := found.program.compile_accepted.mpr (by simp [found.accepted])
    simpa [Expr.compileAt, Expr.inferAt, result] using comp

theorem Expr.system_over (base : family.context.Code d) (branches : Points family d)
    (sub : CubeSub d e) {result : CheckedTerm family e}
    (accepted : (Expr.system base branches).elaborate sub = some result) :
    family.type.family.projection.apply (family.codes.denote result.code) =
      family.context.family.restrict (family.context.denote base) sub := by
  have solved := Option.bind_eq_some_iff.mp accepted
  obtain ⟨rows, _, agreed⟩ := solved
  exact (finishSystem_over _ rows agreed).trans (family.context.rename_denote base sub)

theorem Expr.normalAt_exact (expression : Expr family d) (sub : CubeSub d e)
    {code : family.Code e} (ready : expression.inferAt sub = some code) :
    expression.normalAt sub = some (.given code) ∧
      ∃ found, expression.elaborate sub = some found ∧ found.program.CutSteps (.given code) := by
  obtain ⟨found, inferred, exactCode⟩ := Option.map_eq_some_iff.mp ready
  subst code
  exact ⟨by simp [Expr.normalAt, inferred], found, inferred, found.program.cutNormal_reaches found.accepted⟩

theorem Expr.system_exact (base : family.context.Code d) (branches : Points family d) (sub : CubeSub d e) :
    ((Expr.system base branches).elaborate sub).isSome = true ↔
      ∃ rows, branches.elaborate sub = some rows ∧
        (codeSystem (family.context.rename base sub) rows).Valid ∧
        (Extent.formula (codeSystem (family.context.rename base sub) rows).face).holds CubeSub.identity := by
  change ((branches.elaborate sub).bind (finishSystem (family.context.rename base sub))).isSome = true ↔ _
  cases checked : branches.elaborate sub with
  | none => simp
  | some rows => simpa using finishSystem_iff (family.context.rename base sub) rows

theorem table_member (read : Profile d → Option α) (charts : List (Profile d))
    {table : List (Profile d × α)}
    (accepted : charts.mapM (fun chart => (read chart).map (fun value => (chart, value))) = some table)
    (c : Profile d) (value : α) :
    (c, value) ∈ table ↔ c ∈ charts ∧ read c = some value := by
  induction charts generalizing table with
  | nil =>
    cases Option.some.inj accepted
    simp
  | cons first tail ih =>
    cases atHead : read first with
    | none => simp [atHead] at accepted
    | some found =>
      cases atTail : tail.mapM (fun chart => (read chart).map (fun x => (chart, x))) with
      | none => simp [atHead, atTail] at accepted
      | some entries =>
        have exactTable : (first, found) :: entries = table := by simpa [atHead, atTail] using accepted
        subst table
        rw [List.mem_cons, ih atTail, List.mem_cons]
        constructor
        · rintro (same | ⟨listed, checked⟩)
          · cases same
            exact ⟨Or.inl rfl, atHead⟩
          · exact ⟨Or.inr listed, checked⟩
        · rintro ⟨same | listed, checked⟩
          · subst c
            exact Or.inl (congrArg (fun x => (first, x)) (Option.some.inj (checked.symm.trans atHead)))
          · exact Or.inr ⟨listed, checked⟩

theorem table_defined (read : Profile d → Option α) (charts : List (Profile d)) :
    (charts.mapM (fun chart => (read chart).map (fun value => (chart, value)))).isSome = true ↔
      ∀ c ∈ charts, (read c).isSome = true := by
  induction charts with
  | nil => simp
  | cons first rest ih =>
    rw [List.mapM_cons]
    cases head : read first <;>
      cases tail : rest.mapM (fun chart => (read chart).map (fun value => (chart, value))) <;>
      simp [head, tail, ← ih]

def Points.written : Points family d → List (Dimension d × Expr family d)
  | .nil => []
  | .cons face body tail => (face, body) :: tail.written

theorem Points.elaborate_defined : (branches : Points family d) → (sub : CubeSub d e) →
    (branches.elaborate sub).isSome = true ↔
      ∀ row ∈ branches.written, ∀ c ∈ FaceCharts.canonical (row.1.subst sub),
        (row.2.elaborate (sub.thenDo (GeneratedGuard.clampClause c))).isSome = true
  | .nil, _ => by simp [Points.written, Points.elaborate]
  | .cons face body rest, sub => by
    have head := table_defined (fun c => body.elaborate (sub.thenDo (GeneratedGuard.clampClause c)))
      (FaceCharts.canonical (face.subst sub))
    change (atCharts (face.subst sub) (fun c => body.elaborate
      (sub.thenDo (GeneratedGuard.clampClause c)))).isSome = true ↔ _ at head
    have decomposes : ((Points.cons face body rest).elaborate sub).isSome = true ↔
        (atCharts (face.subst sub) (fun c => body.elaborate (sub.thenDo (GeneratedGuard.clampClause c)))).isSome = true ∧
          (rest.elaborate sub).isSome = true := by
      cases checkedHead : atCharts (face.subst sub)
        (fun c => body.elaborate (sub.thenDo (GeneratedGuard.clampClause c))) <;>
          cases checkedTail : rest.elaborate sub <;>
          simp [Points.elaborate, checkedHead, checkedTail]
    rw [decomposes, head, elaborate_defined rest sub]
    constructor
    · rintro ⟨first, tail⟩ row listed chart active
      rcases List.mem_cons.mp listed with rfl | inTail
      · exact first chart active
      · exact tail row inTail chart active
    · intro all
      exact ⟨fun c active => all (face, body) List.mem_cons_self c active,
        fun row listed c active => all row (List.mem_cons_of_mem _ listed) c active⟩

theorem Points.elaborated_member : (branches : Points family d) → (sub : CubeSub d e) →
    {rows : List (PointRow family e)} → branches.elaborate sub = some rows → (row : PointRow family e) →
    row ∈ rows ↔ ∃ original ∈ branches.written, ∃ chart ∈ FaceCharts.canonical (original.1.subst sub),
      row.guard = profileDimension chart ∧
      original.2.elaborate (sub.thenDo (GeneratedGuard.clampClause chart)) = some row.result
  | .nil, _, _, checked, _ => by
    cases Option.some.inj checked
    simp [Points.written]
  | .cons face body rest, sub, rows, checked, row => by
    let evaluate := fun c => body.elaborate (sub.thenDo (GeneratedGuard.clampClause c))
    cases head : atCharts (face.subst sub) (fun c => body.elaborate (sub.thenDo (GeneratedGuard.clampClause c))) with
    | none => simp [Points.elaborate, head] at checked
    | some table =>
      cases tail : rest.elaborate sub with
      | none => simp [Points.elaborate, head, tail] at checked
      | some restRows =>
        have got : (table.map fun (chart, result) =>
            (⟨profileDimension chart, result⟩ : PointRow family e)) ++ restRows = rows := by
          simpa [Points.elaborate, head, tail] using checked
        cases got
        rw [List.mem_append, List.mem_map, elaborated_member rest sub tail row]
        have firstPart :
          (∃ entry, entry ∈ table ∧
            (⟨profileDimension entry.1, entry.2⟩ : PointRow family e) = row) ↔
          ∃ c ∈ FaceCharts.canonical (face.subst sub), row.guard = profileDimension c ∧
            evaluate c = some row.result := by
          constructor
          · rintro ⟨⟨c, result⟩, listed, rfl⟩
            have present := (table_member evaluate _ head c result).mp listed
            exact ⟨c, present.1, rfl, present.2⟩
          · rintro ⟨c, listed, guard, found⟩
            exact ⟨(c, row.result), (table_member evaluate _ head c row.result).mpr ⟨listed, found⟩, by
              cases row
              simp_all⟩
        rw [firstPart]
        simp [Points.written, evaluate]

theorem Points.elaborated_extent (branches : Points family d) (sub : CubeSub d e)
    {rows : List (PointRow family e)} (prepared : branches.elaborate sub = some rows)
    (base : family.context.Code e) (probe : CubeSub e f) :
    (Extent.formula (codeSystem base rows).face).holds probe ↔
      ∃ branch ∈ branches.written, (Extent.formula branch.1).holds (sub.thenDo probe) := by
  rw [(codeSystem base rows).face_active probe]
  constructor
  · rintro ⟨compiled, haveCompiled, active⟩
    obtain ⟨row, listed, rfl⟩ := List.mem_map.mp haveCompiled
    obtain ⟨written, known, chart, inChart, guard, _⟩ := (branches.elaborated_member sub prepared row).mp listed
    refine ⟨written, known, ?_⟩
    have pulled := (FaceCharts.covers_iff _ probe).mpr ⟨chart, inChart, guard ▸ active⟩
    rw [← Extent.formula_pull] at pulled
    exact pulled
  · rintro ⟨written, listed, active⟩
    have pulled : (Extent.formula (written.1.subst sub)).holds probe := by
      rw [← Extent.formula_pull]
      exact active
    obtain ⟨chart, inChart, onChart⟩ := (FaceCharts.covers_iff _ _).mp pulled
    have all := (branches.elaborate_defined sub).mp (by simp [prepared]) written listed chart inChart
    obtain ⟨result, read⟩ := Option.isSome_iff_exists.mp all
    let row : PointRow family e := ⟨profileDimension chart, result⟩
    have present := (branches.elaborated_member sub prepared row).mpr
      ⟨written, listed, chart, inChart, rfl, read⟩
    exact ⟨⟨row.guard, .given row.result.code⟩, List.mem_map.mpr ⟨row, present, rfl⟩, onChart⟩

/-- The source coverage obligation is checked exactly at the current
cube, after elaborating all its active chart bodies. -/
theorem Expr.system_scope (base : family.context.Code d) (branches : Points family d) (sub : CubeSub d e) :
    ((Expr.system base branches).elaborate sub).isSome = true ↔
      ∃ rows, branches.elaborate sub = some rows ∧ (codeSystem (family.context.rename base sub) rows).Valid ∧
        ∃ branch ∈ branches.written, (Extent.formula branch.1).holds sub := by
  rw [Expr.system_exact]
  constructor
  · rintro ⟨rows, ready, compatible, full⟩
    have support := (branches.elaborated_extent sub ready _ CubeSub.identity).mp full
    rw [cube_right_identity] at support
    exact ⟨rows, ready, compatible, support⟩
  · rintro ⟨rows, ready, compatible, full⟩
    refine ⟨rows, ready, compatible, (branches.elaborated_extent sub ready _ CubeSub.identity).mpr ?_⟩
    rw [cube_right_identity]
    exact full

def Lines.written : Lines family d → List (Dimension d × Expr family (d+1))
  | .nil => []
  | .cons face body tail => (face, body) :: tail.written

theorem Lines.elaborate_defined : (sides : Lines family d) → (sub : CubeSub d e) →
    (sides.elaborate sub).isSome = true ↔
      ∀ side ∈ sides.written, ∀ c ∈ FaceCharts.canonical (side.1.subst sub),
        (side.2.elaborate (sub.thenDo (GeneratedGuard.clampClause c)).lift).isSome = true
  | .nil, _ => by simp [Lines.written, Lines.elaborate]
  | .cons face body rest, sub => by
    let read := fun c => body.elaborate (sub.thenDo (GeneratedGuard.clampClause c)).lift
    have head : (atCharts (face.subst sub) read).isSome = true ↔
        ∀ c ∈ FaceCharts.canonical (face.subst sub), (read c).isSome = true :=
      table_defined _ _
    have both : ((Lines.cons face body rest).elaborate sub).isSome = true ↔
        (atCharts (face.subst sub) read).isSome = true ∧ (rest.elaborate sub).isSome = true := by
      cases h : atCharts (face.subst sub)
        (fun c => body.elaborate (sub.thenDo (GeneratedGuard.clampClause c)).lift) <;>
        cases t : rest.elaborate sub <;> simp [Lines.elaborate, h, t]
    rw [both, head, elaborate_defined rest sub]
    constructor
    · rintro ⟨first, tail⟩ row listed chart active
      rcases List.mem_cons.mp listed with rfl | inTail
      · exact first chart active
      · exact tail row inTail chart active
    · intro all
      exact ⟨fun c active => all (face, body) List.mem_cons_self c active,
        fun row listed c active => all row (List.mem_cons_of_mem _ listed) c active⟩

private theorem prepend_chart_codes (charts : List (Profile d × CheckedTerm family (d+1)))
    {tail : Rows family d} {rest : List (AnnotatedJudgementCheck.Row family.codes.language d)}
    (checked : tail.inferCode = some rest) :
    (charts.foldr (fun (chart, result) tail => Rows.cons (profileDimension chart) result.program tail)
      tail).inferCode = some ((charts.map fun (chart, result) => ⟨profileDimension chart, result.code⟩) ++ rest) := by
  induction charts with
  | nil => exact checked
  | cons entry tailCharts ih =>
    obtain ⟨chart, result⟩ := entry
    simp [Rows.inferCode, result.accepted, ih]

theorem Lines.elaborated_codes : (sides : Lines family d) → (sub : CubeSub d e) →
    {program : Rows family e} → sides.elaborate sub = some program →
    ∃ rows : List (AnnotatedJudgementCheck.Row family.codes.language e), program.inferCode = some rows ∧
      ∀ row, row ∈ rows ↔ ∃ source ∈ sides.written, ∃ chart ∈ FaceCharts.canonical (source.1.subst sub),
        ∃ result, row.guard = profileDimension chart ∧ row.line = result.code ∧
          source.2.elaborate (sub.thenDo (GeneratedGuard.clampClause chart)).lift = some result
  | .nil, _, _, accepted => by
    cases Option.some.inj accepted
    exact ⟨[], rfl, by simp [Lines.written]⟩
  | .cons face body rest, sub, program, accepted => by
    let evaluate := fun c => body.elaborate (sub.thenDo (GeneratedGuard.clampClause c)).lift
    cases head : atCharts (face.subst sub) (fun c => body.elaborate (sub.thenDo (GeneratedGuard.clampClause c)).lift) with
    | none => simp [Lines.elaborate, head] at accepted
    | some table =>
      cases tail : rest.elaborate sub with
      | none => simp [Lines.elaborate, head, tail] at accepted
      | some restProgram =>
        have programEq : table.foldr (fun (chart, result) tail => Rows.cons (profileDimension chart) result.program tail)
            restProgram = program := by simpa [Lines.elaborate, head, tail] using accepted
        subst program
        obtain ⟨restCodes, read, meaning⟩ := elaborated_codes rest sub tail
        refine ⟨_, prepend_chart_codes table read, ?_⟩
        intro row
        rw [List.mem_append, List.mem_map, meaning row]
        have firstPart : (∃ entry, entry ∈ table ∧
            (⟨profileDimension entry.1, entry.2.code⟩ : AnnotatedJudgementCheck.Row family.codes.language e) = row) ↔
          ∃ chart ∈ FaceCharts.canonical (face.subst sub), ∃ result,
            row.guard = profileDimension chart ∧ row.line = result.code ∧ evaluate chart = some result := by
          constructor
          · rintro ⟨⟨chart, result⟩, listed, rfl⟩
            have actual := (table_member evaluate _ head chart result).mp listed
            exact ⟨chart, actual.1, result, rfl, rfl, actual.2⟩
          · rintro ⟨chart, active, result, guard, value, found⟩
            exact ⟨(chart, result), (table_member evaluate _ head chart result).mpr ⟨active, found⟩,
              by cases row; simp_all⟩
        rw [firstPart]
        simp [Lines.written, evaluate]

theorem Points.body_smaller : (branches : Points family d) → {b : Dimension d × Expr family d} →
    b ∈ branches.written → sizeOf b.2 < sizeOf branches
  | .nil, _, listed => by simp [Points.written] at listed
  | .cons face expr tail, target, listed => by
    rw [Points.written, List.mem_cons] at listed
    rcases listed with equal | found
    · subst target
      change sizeOf expr < sizeOf (Points.cons face expr tail)
      rw [Points.cons.sizeOf_spec]
      omega
    · have smaller := body_smaller tail found
      rw [Points.cons.sizeOf_spec]
      omega

theorem Lines.body_smaller : (sides : Lines family d) → {b : Dimension d × Expr family (d+1)} →
    b ∈ sides.written → sizeOf b.2 < sizeOf sides
  | .nil, _, listed => by simp [Lines.written] at listed
  | .cons face expr tail, target, listed => by
    rw [Lines.written, List.mem_cons] at listed
    rcases listed with equal | found
    · subst target
      change sizeOf expr < sizeOf (Lines.cons face expr tail)
      rw [Lines.cons.sizeOf_spec]
      omega
    · have smaller := body_smaller tail found
      rw [Lines.cons.sizeOf_spec]
      omega


namespace Example

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat

private def height : Dimension 2 := .literal 1 true

private def point : Expr numerals 2 :=
  .system () (.cons height (.ordinary (.given 7)) .nil)

private def nested : Expr numerals 1 :=
  .compose () (.ordinary (.given 7)) (.cons (.literal 0 true) point .nil)

#guard (point.inferAt CubeSub.identity).isNone
#guard (nested.inferAt CubeSub.identity : Option Nat) == some 7
#guard (nested.compileAt CubeSub.identity).isSome
#guard ((nested.normalAt CubeSub.identity).bind Term.inferCode : Option Nat) == some 7

private def increment : Unary numerals numerals where
  value := ⟨fun value => ⟨(), value.2 + 1⟩, fun _ _ => rfl⟩
  code value := value + 1
  sound _ := rfl

private def nestedArgument : Expr numerals 1 :=
  .unary increment (.system () (.cons .top nested .nil))

#guard (nestedArgument.inferAt CubeSub.identity : Option Nat) == some 8

private def conflict : Expr numerals 1 :=
  .system () (.cons .top (.ordinary (.given 7)) (.cons (.literal 0 true) (.ordinary (.given 8)) .nil))

#guard (conflict.inferAt CubeSub.identity).isNone

end Example

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems
