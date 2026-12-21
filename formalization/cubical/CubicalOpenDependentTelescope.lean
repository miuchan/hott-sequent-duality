import CubicalOpenDependentResult

namespace NatCubical.Glue.Sections.OpenDependentTelescope

open BoundSides (CubeSub)
open ComposedKanInference (Family)
open ComposedKanInference.NestedSystems (CheckedTerm Expr)
open ComposedKanInference.NestedSystems.OpenPrograms
  (OpenExpr Environment Variable canonicalSchedule related_members)
open ComposedKanInference.NestedSystems.OpenPrograms.CutReadback (capture capture_infer graph)
open OpenDependentResult (Motive Source Result bodyEnvironment pairAt pairAt_iff pair_data principal_some)
open ReadyCuts (Process)

variable {domain : Family} (middle : Motive domain) (last : Motive middle.family)

/-- Two dependent binders with an open ordinary environment. The final
body can read both previously computed values. Its motive is formed
over the whole total space of the middle motive. -/
structure Program (Γ : List Family) (d : Nat) where
  first : Source middle Γ d
  next : OpenExpr (middle.family :: domain :: Γ) last.family d

structure Output (e : Nat) where
  first : Result middle e
  second : Result last e
  connected : second.argument.val = first.project

theorem Output.second_type (result : Output middle last e) :
    (last.selected result.second.argument).type = last.type.classify.apply result.first.project := by
  exact (last.selected_code result.second.argument).trans (congrArg last.type.classify.apply result.connected)

theorem Output.second_over (result : Output middle last e) :
    last.type.family.projection.apply result.second.project = result.first.project :=
  result.second.atArgument.trans result.connected

private def savedArgument (first : Result middle e) : Expr domain e :=
  .ordinary (.known ⟨first.argCode, .ready (.atom first.argument)⟩)

private def savedMiddle (first : Result middle e) : Motive.Stored first.payload :=
  ⟨first.project, first.back⟩

private def middleTerm (first : Result middle e) : CheckedTerm middle.family e :=
  ⟨.known ⟨first.payload, .ready (.atom (savedMiddle middle first))⟩, first.payload, rfl⟩

private def storedEnvironment (first : Result middle e) (env : Environment Γ d)
    (sub : CubeSub d e) : Environment (middle.family :: domain :: Γ) e :=
  Environment.extend
    (Environment.extend (Environment.reindex env sub) (savedArgument middle first))
    (capture (middleTerm middle first) (savedMiddle middle first))

/-- The second cut checks and visits a new body over the actual
middle value, with the intrinsic connection retained in its output. -/
def finish (first : Result middle e) (checked : CheckedTerm last.family e) :
    Process.{0,0} (Option (Output middle last e)) :=
  let here := middleTerm middle first
  let actual := savedMiddle middle first
  let found := pairAt last here actual checked
  if accepted : found.isSome = true then
    let pair := found.get accepted
    let facts := pair_data last here actual checked (Option.some_get accepted).symm
    .visit (graph checked) fun stored =>
      .done (some ⟨first, OpenDependentResult.land last here actual checked pair facts.1 facts.2 stored, rfl⟩)
  else .done none

/-- Read the first actual cut result before lowering the next open
body. The stored middle result is captured as a value, not recomputed. -/
def execute (program : Program middle last Γ d) (env : Environment Γ d) (sub : CubeSub d e) :
    Process.{0,0} (Option (Output middle last e)) :=
  (OpenDependentResult.execute middle program.first env sub).checkedBind fun first =>
    (program.next.process sub (storedEnvironment middle first env sub)).checkedBind (finish middle last first)

abbrev Reading (e : Nat) := domain.At e × middle.family.At e × last.family.At e

def Output.read (output : Output middle last e) : Reading middle last e :=
  (output.first.argument.val, output.first.project, output.second.project)

private def endEnvironment (program : Program middle last Γ d) (env : Environment Γ d) :
    Environment (middle.family :: domain :: Γ) d :=
  let initial : Environment (domain :: Γ) d := bodyEnvironment middle program.first env
  Environment.extend initial (program.first.body.instantiate initial)

private def indexTest (motive : Motive X) (index : X.Code e) (code : motive.family.Code e) : Bool :=
  X.codes.language.equal (motive.codes.encode code) index

private theorem indexTest_iff (motive : Motive X) (index : X.Code e) (code : motive.family.Code e) :
    indexTest motive index code = true ↔
      motive.type.family.projection.apply (motive.codes.denote code) = X.codes.denote index := by
  rw [indexTest, X.codes.language.equal_iff, motive.codes.sound]

private def codeRead (a : domain.Code e) (b : middle.family.Code e) (c : last.family.Code e) :
    Option (Reading middle last e) :=
  if indexTest last b c then some (domain.codes.denote a, middle.codes.denote b, last.codes.denote c) else none

/-- Fused lexical substitution with the two precise dependent fibre
checks. The ordinary expressions are interpreted by the same checker. -/
def principal (program : Program middle last Γ d) (env : Environment Γ d) (sub : CubeSub d e) :
    Option (Reading middle last e) := do
  let a ← program.first.argument.inferAt env sub
  let b ← program.first.body.inferAt (bodyEnvironment middle program.first env) sub
  if indexTest middle a b then
    let c ← program.next.inferAt (endEnvironment middle last program env) sub
    codeRead middle last a b c
  else none


private def initialCodes (program : Program middle last Γ d) (env : Environment Γ d) (sub : CubeSub d e) :
    Option (domain.Code e × middle.family.Code e) := do
  let a ← program.first.argument.inferAt env sub
  let b ← program.first.body.inferAt (bodyEnvironment middle program.first env) sub
  if indexTest middle a b then some (a, b) else none

private theorem prefix_exact (program : Program middle last Γ d) (env : Environment Γ d) (sub : CubeSub d e)
    (keys : domain.Code e × middle.family.Code e) :
    initialCodes middle last program env sub = some keys ↔
      program.first.argument.inferAt env sub = some keys.1 ∧
      program.first.body.inferAt (bodyEnvironment middle program.first env) sub = some keys.2 ∧
      middle.type.family.projection.apply (middle.codes.denote keys.2) = domain.codes.denote keys.1 := by
  simp only [initialCodes, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a, readA, b, readB, found⟩
    have passed : indexTest middle a b = true := by
      by_cases good : indexTest middle a b = true
      · exact good
      · simp [good] at found
    rw [ite_eq_left passed] at found
    obtain rfl := Option.some.inj found
    exact ⟨readA, readB, (indexTest_iff middle a b).mp passed⟩
  · rintro ⟨a, b, indexed⟩
    exact ⟨_, a, _, b, by rw [ite_eq_left ((indexTest_iff middle _ _).mpr indexed)]⟩

private theorem prefix_read (program : Program middle last Γ d) (env : Environment Γ d) (sub : CubeSub d e) :
    (initialCodes middle last program env sub).map (fun pair => (domain.codes.denote pair.1, middle.codes.denote pair.2)) =
      OpenDependentResult.principal middle program.first env sub := by
  cases chosen : initialCodes middle last program env sub with
  | none =>
    cases principalFound : OpenDependentResult.principal middle program.first env sub with
    | none => rfl
    | some value =>
      obtain ⟨a, b, readA, readB, indexed, _⟩ := (principal_some middle program.first env sub value).mp principalFound
      have available := (prefix_exact middle last program env sub (a,b)).mpr ⟨readA, readB, indexed⟩
      rw [chosen] at available
      contradiction
  | some pair =>
    obtain ⟨readA, readB, indexed⟩ := (prefix_exact middle last program env sub pair).mp chosen
    exact ((principal_some middle program.first env sub _).mpr
      ⟨pair.1, pair.2, readA, readB, indexed, rfl⟩).symm

private theorem principal_prefix (program : Program middle last Γ d) (env : Environment Γ d) (sub : CubeSub d e) :
    principal middle last program env sub =
      (initialCodes middle last program env sub).bind (fun pair =>
        (program.next.inferAt (endEnvironment middle last program env) sub).bind (codeRead middle last pair.1 pair.2)) := by
  unfold principal initialCodes
  cases program.first.argument.inferAt env sub <;>
    cases program.first.body.inferAt (bodyEnvironment middle program.first env) sub <;> try rfl
  rename_i a b
  by_cases yes : indexTest middle a b = true <;> simp [yes]

private theorem finish_read (first : Result middle e) (checked : CheckedTerm last.family e) :
    (finish middle last first checked).result.map (Output.read middle last) =
      codeRead middle last first.argCode first.payload checked.code := by
  by_cases available : (pairAt last (middleTerm middle first) (savedMiddle middle first) checked).isSome = true
  · have indexed : indexTest last first.payload checked.code = true :=
      (indexTest_iff last _ _).mpr (((pairAt_iff last (middleTerm middle first)
        (savedMiddle middle first) checked).mp available).trans first.back)
    unfold finish codeRead
    rw [dite_eq_left available, ite_eq_left indexed]
    let here := middleTerm middle first
    let actual := savedMiddle middle first
    let pair := (pairAt last here actual checked).get available
    let facts := pair_data last here actual checked (Option.some_get available).symm
    let result := OpenDependentResult.land last here actual checked pair facts.1 facts.2 (graph checked).canonical
    change some (first.argument.val, first.project, result.project) = _
    exact congrArg some (Prod.ext first.argument.property (Prod.ext first.back result.back))
  · have missing : indexTest last first.payload checked.code ≠ true := fun passes =>
      available ((pairAt_iff last (middleTerm middle first) (savedMiddle middle first) checked).mpr
        (((indexTest_iff last _ _).mp passes).trans first.back.symm))
    unfold finish codeRead
    rw [dite_eq_right available, ite_eq_right missing]
    rfl

private theorem codeRead_congr {a a' : domain.Code e} {b b' : middle.family.Code e} {c c' : last.family.Code e}
    (head : domain.codes.denote a = domain.codes.denote a')
    (center : middle.codes.denote b = middle.codes.denote b')
    (tail : last.codes.denote c = last.codes.denote c') :
    codeRead middle last a b c = codeRead middle last a' b' c' := by
  have casesEqual : indexTest last b c = indexTest last b' c' := by
    apply Bool.eq_iff_iff.mpr
    rw [indexTest_iff, indexTest_iff, center, tail]
  unfold codeRead
  rw [casesEqual, head, center, tail]


private theorem savedArgument_infer (first : Result middle e) (probe : CubeSub e f) :
    (savedArgument middle first).inferAt probe = some (domain.codes.rename first.argCode probe) := rfl

private theorem stored_along (program : Program middle last Γ d) (env : Environment Γ d) (sub : CubeSub d e)
    (first : Result middle e) (a : domain.Code e) (b : middle.family.Code e)
    (acceptedA : program.first.argument.inferAt env sub = some a)
    (acceptedB : program.first.body.inferAt (bodyEnvironment middle program.first env) sub = some b)
    (aSame : domain.codes.denote first.argCode = domain.codes.denote a)
    (bSame : middle.codes.denote first.payload = middle.codes.denote b) :
    Environment.Along (endEnvironment middle last program env) (storedEnvironment middle first env sub) sub := by
  intro family name f probe
  cases name with
  | here =>
    obtain ⟨new, accepted, meaning⟩ := program.first.body.inferAt_stable
      (bodyEnvironment middle program.first env) sub probe acceptedB
    change ((capture (middleTerm middle first) (savedMiddle middle first)).inferAt probe).map middle.codes.denote =
      (program.first.body.inferAt (bodyEnvironment middle program.first env) (sub.thenDo probe)).map middle.codes.denote
    exact (congrArg (Option.map middle.codes.denote)
      (capture_infer (middleTerm middle first) (savedMiddle middle first) probe)).trans
      ((congrArg some ((middle.codes.rename_denote first.payload probe).trans
        ((congrArg (fun value => middle.family.restrict value probe) bSame).trans meaning.symm))).trans
          (congrArg (Option.map middle.codes.denote) accepted).symm)
  | there prior =>
    cases prior with
    | here =>
      obtain ⟨new, accepted, meaning⟩ := program.first.argument.inferAt_stable env sub probe acceptedA
      change ((savedArgument middle first).inferAt probe).map domain.codes.denote =
        (program.first.argument.inferAt env (sub.thenDo probe)).map domain.codes.denote
      rw [savedArgument_infer, accepted, Option.map_some, Option.map_some, domain.codes.rename_denote, meaning, aSame]
    | there old => exact Environment.along_reindex env sub old probe

private theorem next_read (program : Program middle last Γ d) (env : Environment Γ d) (sub : CubeSub d e)
    (first : Result middle e) (a : domain.Code e) (b : middle.family.Code e)
    (acceptedA : program.first.argument.inferAt env sub = some a)
    (acceptedB : program.first.body.inferAt (bodyEnvironment middle program.first env) sub = some b)
    (aSame : domain.codes.denote first.argCode = domain.codes.denote a)
    (bSame : middle.codes.denote first.payload = middle.codes.denote b) :
    ((program.next.process sub (storedEnvironment middle first env sub)).result.map
      (fun checked => last.codes.denote checked.code)) =
      (program.next.inferAt (endEnvironment middle last program env) sub).map last.codes.denote := by
  rw [program.next.process_exact]
  simpa only [OpenExpr.inferAt, Expr.inferAt, Option.map_map, Function.comp_def] using
    related_members (program.next.evaluate_exact canonicalSchedule sub
      (stored_along middle last program env sub first a b acceptedA acceptedB aSame bSame))

/-- Fusion β for the two open dependent cuts. The result of the
scheduled computation is the same actual triple as double lexical
substitution, with both dependent incidence checks. -/
theorem beta (program : Program middle last Γ d) (env : Environment Γ d) (sub : CubeSub d e) :
    (execute middle last program env sub).run.map (Output.read middle last) = principal middle last program env sub := by
  have firstRead := (OpenDependentResult.beta middle program.first env sub).trans (prefix_read middle last program env sub).symm
  rw [Process.run_exact] at firstRead
  rw [Process.run_exact, principal_prefix, execute, Process.result_checkedBind]
  cases stored : (OpenDependentResult.execute middle program.first env sub).result with
  | none =>
    rw [stored] at firstRead
    cases names : initialCodes middle last program env sub with
    | none => rfl
    | some => rw [names] at firstRead; contradiction
  | some first =>
    rw [stored] at firstRead
    cases names : initialCodes middle last program env sub with
    | none => rw [names] at firstRead; contradiction
    | some pair =>
      rw [names] at firstRead
      have readNames := Option.some.inj firstRead
      have aSame := first.argument.property.symm.trans (congrArg Prod.fst readNames)
      have bSame := first.back.symm.trans (congrArg Prod.snd readNames)
      obtain ⟨checkedA, checkedB, _⟩ := (prefix_exact middle last program env sub pair).mp names
      let lowering := program.next.process sub (storedEnvironment middle first env sub)
      have reading := next_read middle last program env sub first pair.1 pair.2 checkedA checkedB aSame bSame
      change (lowering.checkedBind (finish middle last first)).result.map (Output.read middle last) = _
      rw [Process.result_checkedBind]
      cases lowered : lowering.result with
      | none =>
        change lowering.result.map _ = _ at reading
        rw [lowered] at reading
        cases main : program.next.inferAt (endEnvironment middle last program env) sub with
        | none => rfl
        | some => rw [main] at reading; contradiction
      | some checked =>
        change lowering.result.map _ = _ at reading
        rw [lowered] at reading
        cases main : program.next.inferAt (endEnvironment middle last program env) sub with
        | none => rw [main] at reading; contradiction
        | some code =>
          rw [main] at reading
          change (finish middle last first checked).result.map (Output.read middle last) =
            codeRead middle last pair.1 pair.2 code
          exact (finish_read middle last first checked).trans
            (codeRead_congr middle last aSame bSame (Option.some.inj reading))


private theorem principal_some (program : Program middle last Γ d) (env : Environment Γ d) (sub : CubeSub d e)
    (values : Reading middle last e) :
    principal middle last program env sub = some values ↔
      ∃ a b c, program.first.argument.inferAt env sub = some a ∧
        program.first.body.inferAt (bodyEnvironment middle program.first env) sub = some b ∧
        program.next.inferAt (endEnvironment middle last program env) sub = some c ∧
        middle.type.family.projection.apply (middle.codes.denote b) = domain.codes.denote a ∧
        last.type.family.projection.apply (last.codes.denote c) = middle.codes.denote b ∧
        values = (domain.codes.denote a, middle.codes.denote b, last.codes.denote c) := by
  simp only [principal_prefix, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨pair, observed, c, final, found⟩
    obtain ⟨a, b, matched⟩ := (prefix_exact middle last program env sub pair).mp observed
    have test : indexTest last pair.2 c = true := by
      by_cases tested : indexTest last pair.2 c = true
      · exact tested
      · simp [codeRead, tested] at found
    rw [codeRead, ite_eq_left test] at found
    exact ⟨pair.1, pair.2, c, a, b, final, matched, (indexTest_iff last _ _).mp test,
      (Option.some.inj found).symm⟩
  · rintro ⟨a, b, c, first, second, third, middleAt, lastAt, exactRead⟩
    refine ⟨(a,b), (prefix_exact middle last program env sub _).mpr ⟨first, second, middleAt⟩, c, third, ?_⟩
    rw [codeRead, ite_eq_left ((indexTest_iff last _ _).mpr lastAt), exactRead]

private theorem movedIndex (motive : Motive X)
    {a : X.Code e} {b : motive.family.Code e} {a' : X.Code f} {b' : motive.family.Code f}
    (map : CubeSub e f)
    (named : motive.type.family.projection.apply (motive.codes.denote b) = X.codes.denote a)
    (arg : X.codes.denote a' = X.restrict (X.codes.denote a) map)
    (body : motive.codes.denote b' = motive.family.restrict (motive.codes.denote b) map) :
    motive.type.family.projection.apply (motive.codes.denote b') = X.codes.denote a' :=
  (congrArg motive.type.family.projection.apply body).trans
    ((motive.type.family.projection.natural (motive.codes.denote b) map).symm.trans
      ((congrArg (fun value => X.restrict value map) named).trans arg.symm))

private theorem movedFamily (motive : Motive X) {a : X.Code e} {a' : X.Code f}
    (old : Motive.Stored a) (next : Motive.Stored a') (sub : CubeSub e f)
    (same : next.val = X.restrict old.val sub) :
    (motive.selected old).type.reindex (cubeMap sub) = (motive.selected next).type := by
  change (motive.type.reindex (nameMap old.val)).reindex (cubeMap sub) =
    motive.type.reindex (nameMap next.val)
  exact (motive.type.reindex_compose (nameMap old.val) (cubeMap sub)).trans
    ((congrArg motive.type.reindex (nameMap_restrict old.val sub).symm).trans
      (congrArg motive.type.classify.apply same.symm))

/-- Signed rechecking preserves all three actual values and both whole
Russell codes, with their chosen Kan structures. -/
theorem recheck (program : Program middle last Γ d) (env : Environment Γ d) (sub : CubeSub d e)
    (probe : CubeSub e f) {output : Output middle last e}
    (found : (execute middle last program env sub).run = some output) :
    ∃ next : Output middle last f,
      (execute middle last program env (sub.thenDo probe)).run = some next ∧
      next.first.argument.val = domain.restrict output.first.argument.val probe ∧
      next.first.project = middle.family.restrict output.first.project probe ∧
      next.second.project = last.family.restrict output.second.project probe ∧
      (middle.selected output.first.argument).type.reindex (cubeMap probe) = (middle.selected next.first.argument).type ∧
      (last.selected output.second.argument).type.reindex (cubeMap probe) = (last.selected next.second.argument).type := by
  have exact := beta middle last program env sub
  rw [found] at exact
  obtain ⟨a, b, c, readA, readB, readC, indexB, indexC, before⟩ :=
    (principal_some middle last program env sub (output.read middle last)).mp exact.symm
  obtain ⟨a', foundA, movedA⟩ := program.first.argument.inferAt_stable env sub probe readA
  obtain ⟨b', foundB, movedB⟩ := program.first.body.inferAt_stable
    (bodyEnvironment middle program.first env) sub probe readB
  obtain ⟨c', foundC, movedC⟩ := program.next.inferAt_stable (endEnvironment middle last program env) sub probe readC
  have nextPrincipal : principal middle last program env (sub.thenDo probe) =
      some (domain.codes.denote a', middle.codes.denote b', last.codes.denote c') :=
    (principal_some middle last program env (sub.thenDo probe) _).mpr ⟨a', b', c', foundA, foundB, foundC,
      movedIndex middle probe indexB movedA movedB, movedIndex last probe indexC movedB movedC, rfl⟩
  have read := (beta middle last program env (sub.thenDo probe)).trans nextPrincipal
  obtain ⟨next, nextFound, after⟩ := Option.map_eq_some_iff.mp read
  have sameA := (congrArg Prod.fst after).trans
    (movedA.trans (congrArg (fun value => domain.restrict value probe) (congrArg Prod.fst before).symm))
  have sameB := (congrArg (fun x : Reading middle last f => x.2.1) after).trans
    (movedB.trans (congrArg (fun value => middle.family.restrict value probe)
      (congrArg (fun x : Reading middle last e => x.2.1) before).symm))
  have sameC := (congrArg (fun x : Reading middle last f => x.2.2) after).trans
    (movedC.trans (congrArg (fun value => last.family.restrict value probe)
      (congrArg (fun x : Reading middle last e => x.2.2) before).symm))
  refine ⟨next, nextFound, sameA, sameB, sameC,
    movedFamily middle output.first.argument next.first.argument probe sameA, ?_⟩
  exact movedFamily last output.second.argument next.second.argument probe
    (next.connected.trans (sameB.trans (congrArg (fun value => middle.family.restrict value probe) output.connected.symm)))

theorem terminal_read (program : Program middle last Γ d) (env : Environment Γ d) (sub : CubeSub d e)
    {state : Process.State.{0,0} (Option (Output middle last e))}
    (steps : Process.Steps (.prepare (execute middle last program env sub)) state)
    (terminal : Process.Terminal state) :
    ∃ output, state = .finished output ∧
      output.map (Output.read middle last) = principal middle last program env sub :=
  ⟨_, Process.terminal_output steps terminal, beta middle last program env sub⟩


namespace Example

open BoundSides (Dimension)
open VertexLabelKernel (Vertex)
open ComposedKanInference (Term Binary)
open AnnotatedJudgementCheck (CodedMap)
open MovingFaceGlueInference (glueFamily glueCodes)
open MovingGluePiKernel (forgetInterval tailMap tailLift)

private abbrev Grade : Bool → Type
  | false => Fin 1
  | true => Fin 3

private instance (flag : Bool) : DecidableEq (Grade flag) := by
  cases flag <;> (unfold Grade; infer_instance)
private abbrev gradeBEq (flag : Bool) : BEq (Grade flag) := inferInstance
private theorem gradeLawful (flag : Bool) : @LawfulBEq (Grade flag) (gradeBEq flag) := by
  unfold gradeBEq
  infer_instance
private instance : BEq ((flag : Bool) → Grade flag) :=
  VertexLabelPiKernel.finiteFunctionBEq [false, true] gradeBEq
private instance : LawfulBEq ((flag : Bool) → Grade flag) :=
  VertexLabelPiKernel.finiteFunctionLawful [false, true] (fun flag => by cases flag <;> simp) gradeBEq gradeLawful

private def firstDefault : (flag : Bool) → Grade flag
  | false => 0
  | true => 0

private def upper (large : Bool) : (flag : Bool) → Grade flag
  | false => 0
  | true => if large then 2 else 1

private noncomputable abbrev product := MovingGluePiKernel.presentation firstDefault
private noncomputable abbrev firstMotive := Motive.ofProduct product

private def number : (flag : Bool) → Grade flag → Nat
  | false, v => v.val
  | true, v => v.val

private def tag (pair : Sigma Grade) := number pair.1 pair.2 == 2

private noncomputable def tableTag :
    Map (VertexLabelSigmaKernel.tail Grade firstDefault).family.total (VertexLabelKernel.language Bool).family :=
  ⟨fun member => ⟨(), fun v => number (member.1.2 v) (member.2 v) == 2⟩, fun _ _ => rfl⟩

-- The final grade depends on the computed middle payload, including
-- when the original Glue argument stays exactly the same.
private noncomputable def tagCode : CodedMap firstMotive.codes.language (VertexLabelKernel.language Bool) where
  map := (tailMap firstDefault).value.thenMap tableTag
  encode value v := tag (value.source v)
  sound value := by
    have read := (tailLift firstDefault).lift_value (glueCodes.denote value.site)
      ((VertexLabelSigmaKernel.tailCodes Grade firstDefault).denote value.source) value.over
    exact congrArg tableTag.apply read.symm

private abbrev LastGrade : Bool → Type
  | false => Fin 1
  | true => Fin 4

private instance (flag : Bool) : DecidableEq (LastGrade flag) := by
  cases flag <;> (unfold LastGrade; infer_instance)

private def finalLabel : (flag : Bool) → LastGrade flag
  | false => 0
  | true => 3

private noncomputable abbrev lastOld := VertexLabelSigmaKernel.tail LastGrade finalLabel

private noncomputable def lastMotive : Motive firstMotive.family where
  type := lastOld.reindex tagCode.map
  formation := .pull (.given lastOld) tagCode.map
  codes := NamedKernelPullback.pullCodes tagCode (VertexLabelSigmaKernel.tailCodes LastGrade finalLabel)
  kernel := NamedKernelPullback.pullKernel tagCode (VertexLabelSigmaKernel.tailCodes LastGrade finalLabel)
    (VertexLabelSigmaKernel.tailKernel LastGrade finalLabel)

private noncomputable def finishing :
    Binary glueFamily firstMotive.family lastMotive.family where
  valid a b := firstMotive.type.family.projection.apply b = a
  check a b := glueCodes.equal b.site a
  check_iff _ _ := glueCodes.equal_iff _ _
  evaluate _ b _ := ⟨b, fun v => finalLabel ((tagCode.map.apply b).2 v)⟩
  code _ b _ := ⟨b, fun v => ⟨tagCode.encode b v, finalLabel (tagCode.encode b v)⟩, tagCode.sound b⟩
  sound _ b _ := by
    let lift := lastOld.family.reindexLift tagCode.map
    apply lift.ext
    · rfl
    · have read := lift.lift_value (firstMotive.codes.denote b)
        ((VertexLabelSigmaKernel.tailCodes LastGrade finalLabel).denote
          (fun v => ⟨tagCode.encode b v, finalLabel (tagCode.encode b v)⟩)) (tagCode.sound b)
      exact read.trans (congrArg (fun point : (VertexLabelKernel.language Bool).family.At _ =>
        (⟨point, fun v => finalLabel (point.2 v)⟩ : lastOld.family.total.At _)) (tagCode.sound b))
  valid_restrict fit sub :=
    (firstMotive.type.family.projection.natural _ sub).symm.trans
      (congrArg (fun value => glueFamily.restrict value sub) fit)
  natural _ _ := rfl

private noncomputable abbrev Γ := [product.functionFamily, glueFamily]
private def signed : Dimension 1 := .join (.literal 0 true) (.literal 0 false)
private def moving : Dimension 2 := .meet (.literal 0 true) (signed.subst CubeSub.weaken)

private noncomputable def argumentValue : Term glueFamily 1 :=
  .compose moving (.given (.bottom, fun _ => false))
    (.cons (.literal 0 true) (.given (moving, fun v => v 0)) .nil)

private noncomputable def functionCode (site : Dimension d)
    (table : VertexLabelPiKernel.FunctionTable Grade d) : product.functionFamily.Code d :=
  (⟨site, table, rfl⟩ :
    NamedKernelPullback.PullCode forgetInterval (VertexLabelPiKernel.presentation firstDefault).functions d)

private noncomputable def functionValue (large : Bool) : Term product.functionFamily 1 :=
  .compose moving (.given (functionCode .bottom fun _ => firstDefault))
    (.cons (.literal 0 true) (.given (functionCode moving fun v => if v 0 then upper large else firstDefault)) .nil)

private def empty : Environment [] 1 := fun {_} name => nomatch name

private noncomputable def environment (large : Bool) : Environment Γ 1 :=
  Environment.extend (Environment.extend empty (Expr.ordinary argumentValue)) (Expr.ordinary (functionValue large))

private noncomputable def program : Program firstMotive lastMotive Γ 1 where
  first :=
    { argument := .cut (.var (.there .here)) (.var .here)
      body := .binary product.rule (.var (.there .here)) (.var .here) }
  next := .binary finishing (.var (.there .here)) (.var .here)

private noncomputable def execution (large : Bool) := execute firstMotive lastMotive program (environment large) CubeSub.identity

private theorem done (large : Bool) : (execution large).run.isSome = true := by
  have exact := congrArg Option.isSome (beta firstMotive lastMotive program (environment large) CubeSub.identity)
  rw [Option.isSome_map] at exact
  cases large <;> exact exact.trans rfl

private noncomputable def output (large : Bool) : Output firstMotive lastMotive 1 :=
  (execution large).run.get (done large)

private theorem outputFound (large : Bool) : (execution large).run = some (output large) :=
  (Option.some_get (done large)).symm

private noncomputable def lexicalA (large : Bool) : glueFamily.Code 1 :=
  (program.first.argument.inferAt (environment large) CubeSub.identity).get (by cases large <;> rfl)

private noncomputable def lexicalB (large : Bool) : firstMotive.family.Code 1 :=
  (program.first.body.inferAt (bodyEnvironment firstMotive program.first (environment large))
    CubeSub.identity).get (by cases large <;> rfl)

private noncomputable def lexicalC (large : Bool) : lastMotive.family.Code 1 :=
  (program.next.inferAt (endEnvironment firstMotive lastMotive program (environment large))
    CubeSub.identity).get (by cases large <;> rfl)

private theorem exactResult (large : Bool) :
    (output large).read firstMotive lastMotive =
      (glueCodes.denote (lexicalA large), firstMotive.codes.denote (lexicalB large), lastMotive.codes.denote (lexicalC large)) := by
  have actual := beta firstMotive lastMotive program (environment large) CubeSub.identity
  change (execution large).run.map (Output.read firstMotive lastMotive) = _ at actual
  rw [outputFound] at actual
  cases large <;> exact Option.some.inj actual

/-- Two independently computed function values keep the same Glue
argument, but their different middle labels select different last grades. -/
theorem payload_changes_last :
    (output false).first.argument.val = (output true).first.argument.val ∧
    (lexicalB false).source (fun _ => true) = ⟨true, 1⟩ ∧
    (lexicalB true).source (fun _ => true) = ⟨true, 2⟩ ∧
    (lexicalC false).source (fun _ => true) = ⟨false, 0⟩ ∧
    (lexicalC true).source (fun _ => true) = ⟨true, 3⟩ :=
  ⟨(congrArg Prod.fst (exactResult false)).trans (congrArg Prod.fst (exactResult true)).symm, rfl, rfl, rfl, rfl⟩


/-- At the same closed argument, changing the computed middle
payload changes the actual selected final fibre from one label to four. -/
theorem selected_fibres_differ :
    ∃ small large : Output firstMotive lastMotive 0,
      (execute firstMotive lastMotive program (environment false) (CubeSub.identity.thenDo (CubeSub.close true))).run =
        some small ∧
      (execute firstMotive lastMotive program (environment true) (CubeSub.identity.thenDo (CubeSub.close true))).run =
        some large ∧
      small.first.argument.val = large.first.argument.val ∧
      (lastMotive.selected small.second.argument).type.family.fibre (genericCube 0) = (Vertex 0 → Fin 1) ∧
      (lastMotive.selected large.second.argument).type.family.fibre (genericCube 0) = (Vertex 0 → Fin 4) := by
  let probe : CubeSub 1 0 := CubeSub.close true
  obtain ⟨small, foundSmall, argSmall, middleSmall, _, _, _⟩ :=
    recheck firstMotive lastMotive program (environment false) CubeSub.identity probe (outputFound false)
  obtain ⟨large, foundLarge, argLarge, middleLarge, _, _, _⟩ :=
    recheck firstMotive lastMotive program (environment true) CubeSub.identity probe (outputFound true)
  have common := (payload_changes_last).1
  have smallExact : (output false).first.project = firstMotive.codes.denote (lexicalB false) :=
    congrArg (fun values : Reading firstMotive lastMotive 1 => values.2.1) (exactResult false)
  have largeExact : (output true).first.project = firstMotive.codes.denote (lexicalB true) :=
    congrArg (fun values : Reading firstMotive lastMotive 1 => values.2.1) (exactResult true)
  refine ⟨small, large, foundSmall, foundLarge, argSmall.trans
    ((congrArg (fun value => glueFamily.restrict value probe) common).trans argLarge.symm), ?_, ?_⟩
  · change lastMotive.type.family.fibre ((nameMap small.second.argument.val).apply (genericCube 0)) = _
    rw [nameMap_generic, small.connected, middleSmall, smallExact]
    rfl
  · change lastMotive.type.family.fibre ((nameMap large.second.argument.val).apply (genericCube 0)) = _
    rw [nameMap_generic, large.connected, middleLarge, largeExact]
    rfl


private noncomputable def wrongMiddle : Program firstMotive lastMotive Γ 1 :=
  { program with next := (.binary finishing (.var (.there .here))
      (.closed (.ordinary (.given (lexicalB false))))) }

/-- Keeping the same first Glue argument does not let a result over
a different middle payload pass the exact second binding check. -/
theorem wrong_middle_rejected :
    (wrongMiddle.next.inferAt (endEnvironment firstMotive lastMotive wrongMiddle (environment true))
      CubeSub.identity).isSome = true ∧
    (execute firstMotive lastMotive wrongMiddle (environment true) CubeSub.identity).run = none := by
  refine ⟨rfl, ?_⟩
  have actual := beta firstMotive lastMotive wrongMiddle (environment true) CubeSub.identity
  have rejected : principal firstMotive lastMotive wrongMiddle (environment true) CubeSub.identity = none := rfl
  rw [rejected] at actual
  cases value : (execute firstMotive lastMotive wrongMiddle (environment true) CubeSub.identity).run
  · rfl
  · rw [value] at actual
    contradiction

end Example

end NatCubical.Glue.Sections.OpenDependentTelescope
