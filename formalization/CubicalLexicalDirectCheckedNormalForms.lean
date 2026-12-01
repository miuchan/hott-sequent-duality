import CubicalLexicalDirectCheckedConfluence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

abbrev CheckedNormal (host : Host) (state : ScriptClass scope decls) : Prop :=
  ∀ next, ¬ QuotientScriptStep (checkedScriptWithCutRepair host) state next

/-- A reached representative retains the entire inferred member, including
its type and formation, at the original scope. -/
structure CheckedNormalResult (host : Host) (source : CutSource scope decls)
    (reading : SurfaceReading scope) (terminal : CutSource scope decls) : Prop where
  path : ContextSteps (checkedScriptWithCutRepair host) source terminal
  checked : ∃ after, Derives host terminal after ∧ reading.inferredMember = after.inferredMember
  terminalClass : CheckedNormal host (scriptClass terminal)

theorem checkedNormalResult_exists {source : CutSource scope decls} {reading : SurfaceReading scope}
    (accepted : Derives host source reading) : ∃ terminal, CheckedNormalResult host source reading terminal := by
  obtain ⟨terminal, after, path, checked, preserves, normal⟩ :=
    checkedScriptWithCutRepair_reaches_normal_preserving accepted
  exact ⟨terminal, path, ⟨after, checked, preserves⟩, normal⟩

theorem CheckedNormalResult.quotientPath {source terminal : CutSource scope decls} {reading : SurfaceReading scope}
    (result : CheckedNormalResult host source reading terminal) :
    ReductionPath (QuotientScriptStep (checkedScriptWithCutRepair host)) (scriptClass source) (scriptClass terminal) :=
  result.path.lift scriptClass (fun move => .single ⟨_, _, move, rfl, rfl⟩)

theorem checkedScript_conversion_iff_normal_eq (host : Host)
    (administration : CheckedAdministrativeBoundaryJoins host)
    (opposite : CheckedOppositeEndpointJoins host) (overlaps : CheckedFullKanOverlaps host)
    {first next normalFirst normalNext : ScriptClass scope decls}
    (fromFirst : ReductionPath (QuotientScriptStep (checkedScriptWithCutRepair host)) first normalFirst)
    (fromNext : ReductionPath (QuotientScriptStep (checkedScriptWithCutRepair host)) next normalNext)
    (firstTerminal : CheckedNormal host normalFirst) (nextTerminal : CheckedNormal host normalNext) :
    ScriptClassConversion (checkedScriptComputations host) first next ↔ normalFirst = normalNext := by
  have joins (source target : ScriptClass scope decls) :=
    scriptConversion_iff_join_of_confluence (checkedCut_confluent host administration opposite overlaps) source target
  constructor
  · intro equality
    have same := (checkedScriptWithCutRepair_conversion_iff host first next).mpr equality
    have normalToFirst := (joins normalFirst first).mpr ⟨normalFirst, .refl _, fromFirst⟩
    have nextToNormal := (joins next normalNext).mpr ⟨normalNext, fromNext, .refl _⟩
    obtain ⟨_, left, right⟩ := (joins normalFirst normalNext).mp
      (normalToFirst.trans (same.trans nextToNormal))
    exact (ReductionPath.eq_of_normal firstTerminal left).trans
      (ReductionPath.eq_of_normal nextTerminal right).symm
  · intro same
    exact (checkedScript_conversion_iff_cutRepair_join host administration opposite overlaps first next).mpr
      ⟨normalFirst, fromFirst, same.symm ▸ fromNext⟩

/-- The normal comparison applies to any checked source representatives and
any two reached terminal representatives. -/
theorem checkedScript_conversion_iff_reached_normal_eq (host : Host)
    (administration : CheckedAdministrativeBoundaryJoins host)
    (opposite : CheckedOppositeEndpointJoins host) (overlaps : CheckedFullKanOverlaps host)
    {first next normalFirst normalNext : CutSource scope decls} {readFirst readNext : SurfaceReading scope}
    (left : CheckedNormalResult host first readFirst normalFirst)
    (right : CheckedNormalResult host next readNext normalNext) :
    ScriptClassConversion (checkedScriptComputations host) (scriptClass first) (scriptClass next) ↔
      scriptClass normalFirst = scriptClass normalNext :=
  checkedScript_conversion_iff_normal_eq host administration opposite overlaps
    left.quotientPath right.quotientPath left.terminalClass right.terminalClass

/-- Sound checked steps transport acceptance in either direction.
This remains true when their representatives differ at a script change. -/
theorem QuotientScriptStep.accepted_iff_of_sound {rule : RootRelation} (sound : RootSound rule host)
    {first next : ScriptClass scope decls} (move : QuotientScriptStep rule first next) :
    ScriptClassAccepted host first ↔ ScriptClassAccepted host next := by
  obtain ⟨source, target, edge, starts, ends⟩ := move
  have equality := edge.toEquality sound
  constructor
  · intro accepted
    obtain ⟨_, actual⟩ := accepted.representative starts
    obtain ⟨after, checked, _⟩ := equality.transport actual
    exact ⟨target, after, ends, checked⟩
  · intro accepted
    obtain ⟨_, actual⟩ := accepted.representative ends
    obtain ⟨before, checked, _⟩ := equality.symm.transport actual
    exact ⟨source, before, starts, checked⟩

theorem acceptedScript_conversion_iff_of_sound {rule : RootRelation} (sound : RootSound rule host)
    (first next : AcceptedScriptClass host scope decls) :
    AcceptedScriptClassConversion host rule first next ↔ ScriptClassConversion rule first.val next.val := by
  constructor
  · intro path
    refine ReductionPath.lift (fun state : AcceptedScriptClass host scope decls => state.val) ?_ path
    intro _ _ edge
    exact .single edge
  · have lift {start finish : ScriptClass scope decls} (path : ScriptClassConversion rule start finish)
        {startAt : ScriptClassAccepted host start} {finishAt : ScriptClassAccepted host finish} :
        AcceptedScriptClassConversion host rule ⟨start, startAt⟩ ⟨finish, finishAt⟩ := by
      induction path with
      | refl => exact .refl _
      | @more a b c edge _ ih =>
        have middleAt : ScriptClassAccepted host b :=
          edge.elim (fun forward => (forward.accepted_iff_of_sound sound).mp startAt)
            (fun backward => (backward.accepted_iff_of_sound sound).mpr startAt)
        exact .more edge (ih (startAt := middleAt))
    intro path
    exact lift path

theorem rawScript_accepted_conversion_iff_reached_normal_eq (host : Host)
    (preserves : AnnotationPreservesAcceptedReading host)
    (administration : CheckedAdministrativeBoundaryJoins host)
    (opposite : CheckedOppositeEndpointJoins host) (overlaps : CheckedFullKanOverlaps host)
    {first next normalFirst normalNext : CutSource scope decls} {readFirst readNext : SurfaceReading scope}
    (firstAt : Derives host first readFirst) (nextAt : Derives host next readNext)
    (left : CheckedNormalResult host first readFirst normalFirst)
    (right : CheckedNormalResult host next readNext normalNext) :
    AcceptedScriptClassConversion host (scriptComputationWithEndpointAndFrameRepairs host)
        ⟨scriptClass first, ⟨first, readFirst, rfl, firstAt⟩⟩
        ⟨scriptClass next, ⟨next, readNext, rfl, nextAt⟩⟩ ↔
      scriptClass normalFirst = scriptClass normalNext :=
  (checkedScript_conversion_iff_between_accepted preserves _ _).trans
    ((acceptedScript_conversion_iff_of_sound (checkedScriptComputations_sound host) _ _).trans
      (checkedScript_conversion_iff_reached_normal_eq host administration opposite overlaps left right))

/-- On checked endpoints the independently defined contextual relation
observes exactly equality of the complete inferred members. The principal
certificate is indexed by both checked endpoints. -/
theorem ContextualEquality.iff_inferredMember_eq {first next : CutSource scope decls}
    {readFirst readNext : SurfaceReading scope}
    (left : Derives host first readFirst) (right : Derives host next readNext) :
    ContextualEquality host first next ↔ readFirst.inferredMember = readNext.inferredMember := by
  constructor
  · intro same
    have observed := same.observe_eq
    rw [← observe_exact, ← observe_exact, left.accepts, right.accepts] at observed
    exact Option.some.inj observed
  · intro same
    exact .principal ⟨readFirst, readNext, left, right, same⟩

private theorem reading_eq_of_scriptClass_eq {first next : CutSource scope decls}
    {readFirst readNext : SurfaceReading scope}
    (left : Derives host first readFirst) (right : Derives host next readNext)
    (same : scriptClass first = scriptClass next) : readFirst.inferredMember = readNext.inferredMember := by
  have scripts := Quotient.exact (s := scriptSetoid scope decls) same
  exact congrArg SurfaceReading.inferredMember (sameReading (scripts.recheck left) right)

/-- The exact additional statement needed for reflective comparison with
contextual equality: checked terminal representatives with equal complete
readings must belong to one script class. -/
def CheckedTerminalReadingSeparation (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {first next : CutSource localScope localDecls}
    {readFirst readNext : SurfaceReading localScope},
    Derives host first readFirst → Derives host next readNext →
    CheckedNormal host (scriptClass first) → CheckedNormal host (scriptClass next) →
    readFirst.inferredMember = readNext.inferredMember → scriptClass first = scriptClass next

theorem contextualEquality_of_reached_normal_eq {first next normalFirst normalNext : CutSource scope decls}
    {readFirst readNext : SurfaceReading scope}
    (firstAt : Derives host first readFirst) (nextAt : Derives host next readNext)
    (left : CheckedNormalResult host first readFirst normalFirst)
    (right : CheckedNormalResult host next readNext normalNext)
    (same : scriptClass normalFirst = scriptClass normalNext) : ContextualEquality host first next := by
  obtain ⟨_, checkedFirst, keepsFirst⟩ := left.checked
  obtain ⟨_, checkedNext, keepsNext⟩ := right.checked
  exact (ContextualEquality.iff_inferredMember_eq firstAt nextAt).mpr
    (keepsFirst.trans ((reading_eq_of_scriptClass_eq checkedFirst checkedNext same).trans keepsNext.symm))

/-- Separation at checked terminal inputs is equivalent to reflection of
contextual equality by all reached normal results. -/
theorem checkedTerminalReadingSeparation_iff (host : Host) :
    CheckedTerminalReadingSeparation host ↔
      ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
        {localDecls : VariableDeclarations localScope}
        {first next normalFirst normalNext : CutSource localScope localDecls}
        {readFirst readNext : SurfaceReading localScope},
        Derives host first readFirst → Derives host next readNext →
        CheckedNormalResult host first readFirst normalFirst →
        CheckedNormalResult host next readNext normalNext →
        (ContextualEquality host first next ↔ scriptClass normalFirst = scriptClass normalNext) := by
  constructor
  · intro separates _ _ _ _ _ _ _ _ _ _ firstAt nextAt left right
    refine ⟨?_, contextualEquality_of_reached_normal_eq firstAt nextAt left right⟩
    intro equality
    obtain ⟨_, checkedFirst, keepsFirst⟩ := left.checked
    obtain ⟨_, checkedNext, keepsNext⟩ := right.checked
    have same := (ContextualEquality.iff_inferredMember_eq firstAt nextAt).mp equality
    exact separates checkedFirst checkedNext left.terminalClass right.terminalClass
      (keepsFirst.symm.trans (same.trans keepsNext))
  · intro reflects _ _ _ _ first next readFirst readNext firstAt nextAt firstNormal nextNormal same
    have atFirst : CheckedNormalResult host first readFirst first :=
      ⟨.refl _, ⟨readFirst, firstAt, rfl⟩, firstNormal⟩
    have atNext : CheckedNormalResult host next readNext next :=
      ⟨.refl _, ⟨readNext, nextAt, rfl⟩, nextNormal⟩
    exact (reflects firstAt nextAt atFirst atNext).mp
      ((ContextualEquality.iff_inferredMember_eq firstAt nextAt).mpr same)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
