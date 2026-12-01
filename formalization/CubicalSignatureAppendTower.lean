import CubicalSignatureAppendAcceptedModel

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open LedgerIteration ConstructorCharts ScheduledTarget
open Signature
open AppendCommutation (code namedEquation namedCell scoped_equation_exact scoped_cell_exact
  namedEquation_face_send namedEquation_arrow_send cell_lower_commutes equation_lower_replay)

universe m

namespace Tower

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} (before : Table.Checked sorts old) (after : Table.Checked sorts new)
  (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

set_option hygiene false in
local notation "Joined" => Table.appendChecked old new sorts before after
set_option hygiene false in
local notation "Inject" => Table.oldTyped old new sorts before after

/-- Preserve the face and sort projection as well as the selected
    operation and right-hand side of an inherited typed equation. -/
def widenEquation {i d} (eqn : Signature.Equation before.signature i d) :
    Signature.Equation (Joined).signature i d :=
  ⟨Inject eqn.op, eqn.face, eqn.project, code before after eqn.result⟩

private abbrev indexEquation {T H : Type m} {sig : Signature J} {heads : Names H sig.Operation}
    {i d} (written : DeclarativeRaw.Named.Equation T heads i d) (checked : written.Checked) :
    Signature.Equation sig i d :=
  ⟨checked.op.val, written.face checked.op, written.arrow checked.op, checked.body.code⟩

include sortEq in
private theorem indexEquation_exact (complete : solver.Complete) {i d}
    {first : DeclarativeRaw.Named.Equation VarLabel before.names i d}
    {next : DeclarativeRaw.Named.Equation VarLabel (Joined).names i d}
    (same : next = namedEquation before after first)
    (left : first.Checked) (right : next.Checked) :
    indexEquation next right = widenEquation before after (indexEquation first left) := by
  cases same
  rw [scoped_equation_exact before after sortEq solver complete left right]
  change Signature.Equation.mk _ ((namedEquation before after first).face (Table.sendReference before after left.op))
    ((namedEquation before after first).arrow (Table.sendReference before after left.op))
    (code before after left.body.code) = _
  rw [namedEquation_face_send, namedEquation_arrow_send]
  rfl

private abbrev cellEquation {T H : Type m} {sig : Signature J} {heads : Names H sig.Operation}
    {d} {written : DeclarativeRaw.Named.Cell T heads d} (checked : written.Checked)
    (dimension : (sig.head checked.op.val).cube = d + 1) (side : Bool) : Signature.Equation sig (sig.head checked.op.val).sort d :=
  (IdentityConstructor.mk dimension (fun direction => (checked.ends direction).code)).equation side

include sortEq in
private theorem cellEquation_exact (complete : solver.Complete) {d}
    {first : DeclarativeRaw.Named.Cell VarLabel before.names d}
    {next : DeclarativeRaw.Named.Cell VarLabel (Joined).names d}
    (same : next = namedCell before after first)
    (left : first.Checked) (right : next.Checked)
    (firstDimension : (before.signature.head left.op.val).cube = d + 1)
    (nextDimension : ((Joined).signature.head right.op.val).cube = d + 1)
    (side : Bool) :
    ∃ sortEq : ((Joined).signature.head right.op.val).sort = (before.signature.head left.op.val).sort,
      (sortEq ▸ cellEquation right nextDimension side) = widenEquation before after (cellEquation left firstDimension side) := by
  cases same
  have agree := scoped_cell_exact before after sortEq solver complete left right
  subst right
  exact ⟨rfl, rfl⟩

private theorem equation_retag {sig : Signature J} {written : Presentation sig} {i k d}
    (law : written.Law i d) (same : i = k) :
    written.equation (same ▸ law) = (same ▸ written.equation law) := by
  cases same
  rfl

section ScopedSources

variable {raw : Body (J := J) old} {additions : Additions (J := J) old new}
  {first : DeclarativeRaw.Named.Source VarLabel before.names}
  {next : DeclarativeRaw.Named.Source VarLabel (Joined).names}
  {oldPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := before.signature) C}
  {newPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (Joined).signature) C}
  (early : first.Accepted oldPolicy) (later : next.Accepted newPolicy)
  (oldRead : raw.lower before sortEq solver = some first)
  (newRead : (Body.append old new raw additions).lower (Joined) sortEq solver = some next)

set_option hygiene false in
local notation "Early" => early.certificate.lower
set_option hygiene false in
local notation "Later" => later.certificate.lower

include oldRead newRead in
/-- The actual accepted joined source has every original equation with
    exactly its inherited observation and lowered code. -/
theorem inherited_equation (complete : solver.Complete)
    {i d} (law : (Early).Law i d) :
    ∃ inherited : (Later).Law i d,
      (Later).equation inherited = widenEquation before after ((Early).equation law) := by
  obtain ⟨firstArgs, firstLaws, _, eachFirst, firstExact⟩ := raw.lower_exact before sortEq solver oldRead
  obtain ⟨nextArgs, nextLaws, _, eachNext, nextExact⟩ :=
    (Body.append old new raw additions).lower_exact (Joined) sortEq solver newRead
  subst first
  subst next
  cases law with
  | @index i d name =>
    let firstRule := firstLaws ⟨i, d, name⟩
    let nextRule := nextLaws ⟨i, d, .inl name⟩
    have same : nextRule = namedEquation before after firstRule :=
      Option.some.inj ((eachNext ⟨i, d, .inl name⟩).symm.trans
        (equation_lower_replay before after sortEq (raw.index name) firstRule (eachFirst ⟨i,d,name⟩)))
    exact ⟨.index (.inl name), indexEquation_exact before after sortEq solver complete same
      (early.named.indices ⟨i,d,name⟩) (later.named.indices ⟨i,d,.inl name⟩)⟩
  | endpoint name side =>
    let firstCell := early.named.cells name
    let nextCell := later.named.cells (.inl name)
    have same := cell_lower_commutes before after (raw.identity name)
    obtain ⟨sortEq, exactEquation⟩ := cellEquation_exact before after sortEq solver complete same firstCell nextCell
      (early.guards.2.2.1 name) (later.guards.2.2.1 (.inl name)) side
    let endpoint := Presentation.Law.endpoint (written := Later) (.inl name) side
    refine ⟨sortEq ▸ endpoint, ?_⟩
    exact (equation_retag endpoint sortEq).trans exactEquation

end ScopedSources

section AcceptedSources

variable {raw : Body (J := J) old} {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}}
  {firstPolicy : ∀ header : Table.Checked sorts old,
    DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  {original : Compiled raw sortEq solver firstPolicy}
  {after : Table.Checked sorts new} {additions : Additions (J := J) old new}
  {complete : solver.Complete}
  {newPolicy : DeclarativeRaw.Named.Source.GuardPolicy
    (sig := (Table.appendChecked old new sorts original.headers after).signature) C}
  {overlays : SharedPolicy.SharedSupport original.headers after solver complete (firstPolicy original.headers)}
  {coverage : SharedPolicy.Coverage}
  (accepted : AcceptedModel.Checked original after additions complete newPolicy overlays coverage)

/-- A model of the checked append satisfies the original laws on all
    assigned rows of its reduct, including both inherited cell faces. -/
theorem reduct_computes {Y : Diagram.{m,m,m} J} (target : AcceptedModel.JoinedRows (original := original) (after := after) Y)
    (laws : (AcceptedModel.written accepted).RowsCompute target) :
    original.result.certificate.lower.RowsCompute (Relative.reduct original.headers after target) := by
  intro i d law
  dsimp only
  intro row
  obtain ⟨inherited, exactEquation⟩ := inherited_equation original.headers after sortEq solver
    original.result (AcceptedModel.compiled accepted).result original.bodyRead accepted.scope.lowered complete law
  let eqn := original.result.certificate.lower.equation law
  let computes (observed : Signature.Equation
      (Table.appendChecked old new sorts original.headers after).signature i d) : Prop :=
    ∀ row : target.Row observed.op,
      DemandTerm.Eval target (fun slot => target.input row slot) (observed.result.lower C)
        ((observed.lower C).observe (target.output row))
  have evaluated : computes (widenEquation original.headers after eqn) :=
    (congrArg computes exactEquation) ▸ laws inherited
  exact (AcceptedModel.widened_evaluation_iff (original := original) (after := after) eqn.result _).mp (evaluated row)

end AcceptedSources

section SuccessiveAppends

variable {raw : Body (J := J) old} {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}}
  {firstPolicy : ∀ header : Table.Checked sorts old,
    DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  {original : Compiled raw sortEq solver firstPolicy}
  {middle : Table.Checked sorts new} {firstAdditions : Additions (J := J) old new}
  {complete : solver.Complete}
  {middlePolicy : DeclarativeRaw.Named.Source.GuardPolicy
    (sig := (Table.appendChecked old new sorts original.headers middle).signature) C}
  {firstSupport : SharedPolicy.SharedSupport original.headers middle solver complete (firstPolicy original.headers)}
  {firstCoverage : SharedPolicy.Coverage}
  (first : AcceptedModel.Checked original middle firstAdditions complete middlePolicy firstSupport firstCoverage)
  {Root Label : Type m} {last : Table SortLabel VarLabel Token Root Label} {after : Table.Checked sorts last}
  {secondAdditions : Additions (J := J) (Table.append old new) last}
  {lastPolicy : DeclarativeRaw.Named.Source.GuardPolicy
    (sig := (Table.appendChecked (Table.append old new) last sorts (AcceptedModel.compiled first).headers after).signature) C}
  {secondSupport : SharedPolicy.SharedSupport (AcceptedModel.compiled first).headers after solver complete
    (SharedPolicy.compilerPolicy original.headers middle solver complete (firstPolicy original.headers)
      middlePolicy firstSupport firstCoverage (AcceptedModel.compiled first).headers)}
  {secondCoverage : SharedPolicy.Coverage}
  (second : AcceptedModel.Checked (AcceptedModel.compiled first) after secondAdditions complete lastPolicy
    secondSupport secondCoverage)

variable {X Y : Diagram.{m,m,m} J}
  (seed : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (original.headers.signature.profile C) X)

set_option hygiene false in
local notation "LastModel" => AcceptedModel.JoinedRows (original := AcceptedModel.compiled first) (after := after)

noncomputable abbrev twiceFree := AcceptedModel.Free second (AcceptedModel.rows first seed)
noncomputable abbrev twiceRows := AcceptedModel.rows second (AcceptedModel.rows first seed)

def restrictTwice (target : LastModel Y) :
    DemandInterpretation.{m,m,m,m,m,m,m,m,m} (original.headers.signature.profile C) Y :=
  Relative.reduct original.headers middle (Relative.reduct (AcceptedModel.compiled first).headers after target)

noncomputable def twiceUnit : DiagramMap X (twiceFree first second seed) :=
  composeMap (AcceptedModel.unit first seed) (AcceptedModel.unit second (AcceptedModel.rows first seed))

/-- After two accepted appends, compose the units on the literal original
    rows, without identifying any distinct row witnesses. -/
noncomputable def twiceUnitRows :
    DemandInterpretation.Map seed (restrictTwice first (twiceRows first second seed)) (twiceUnit first second seed) :=
  composeRows (AcceptedModel.unitRows first seed) (AcceptedModel.restrictRows
    (original := original) (after := middle) (AcceptedModel.unitRows second (AcceptedModel.rows first seed)))

/-- Two successive independently accepted appends are relatively free
    over the original assigned rows, in the actual final compiled
    language. The middle full model and its laws are derived by reduct. -/
theorem initial_over_original_rows (target : LastModel Y)
    (targetFull : FullTarget target ((AcceptedModel.written second).domains.templates C))
    (targetComputes : (AcceptedModel.written second).RowsCompute target)
    (base : DiagramMap X Y) (originalRows : DemandInterpretation.Map seed (restrictTwice first target) base) :
    ∃ extended : DiagramMap (twiceFree first second seed) Y,
      Nonempty (DemandInterpretation.Map (twiceRows first second seed) target extended) ∧
      composeMap (twiceUnit first second seed) extended = base ∧
      ∀ other, DemandInterpretation.Map (twiceRows first second seed) target other →
        composeMap (twiceUnit first second seed) other = base → other = extended := by
  let middleRows := AcceptedModel.rows first seed
  let middleTarget := Relative.reduct (AcceptedModel.compiled first).headers after target
  let middleFull := AcceptedModel.reduct_full second target targetFull
  let middleLaws : (AcceptedModel.written first).RowsCompute middleTarget :=
    reduct_computes second target targetComputes
  let firstFactor := AcceptedModel.factor first seed middleTarget middleFull middleLaws base originalRows
  let secondFactor := AcceptedModel.factor second middleRows target targetFull targetComputes
    firstFactor.map firstFactor.preserve
  refine ⟨secondFactor.map, ⟨secondFactor.preserve⟩, ?_, ?_⟩
  · exact (congrArg (composeMap (AcceptedModel.unit first seed)) secondFactor.agrees).trans firstFactor.agrees
  · intro other carries agrees
    let intermediate : AcceptedModel.Factor first seed middleTarget base :=
      ⟨composeMap (AcceptedModel.unit second middleRows) other,
        composeRows (AcceptedModel.unitRows second middleRows) (AcceptedModel.restrictRows
          (original := AcceptedModel.compiled first) (after := after) carries), agrees⟩
    have middle_agrees := AcceptedModel.factor_unique first seed middleTarget middleFull middleLaws base originalRows intermediate
    let final : AcceptedModel.Factor second middleRows target firstFactor.map := ⟨other, carries, middle_agrees⟩
    exact AcceptedModel.factor_unique second middleRows target targetFull targetComputes
      firstFactor.map firstFactor.preserve final

namespace OneShot

set_option hygiene false in
local notation "FinalSignature" =>
  (Table.appendChecked (Table.append old new) last sorts (AcceptedModel.compiled first).headers after).signature

/-- Use the same checked final presentation, and start with the actual
    original rows and empty tables for both batches of new operations. -/
def seedState : State ((FinalSignature).profile C) where
  carrier := X
  live := {
    records := Relative.seedRows (AcceptedModel.compiled first).headers after
      (Relative.seedRows original.headers middle seed)
    templates := ((AcceptedModel.written second).domains).templates C
    prior := ⟨fun _ _ => False⟩ }

set_option hygiene false in
local notation "Seed" => seedState first second seed
set_option hygiene false in
local notation "Theory" => MultiSortedBoundaries.canonicalTheory (Signature.Presentation.lower C (AcceptedModel.written second)) Seed

noncomputable abbrev Free := ((Theory).canonicalChain Seed).colimit
noncomputable abbrev rows : LastModel (Free first second seed) := (Theory).canonicalRecords Seed

noncomputable def unit : DiagramMap X (Free first second seed) := ((Theory).canonicalSeed Seed).map

noncomputable def unitRows : DemandInterpretation.Map seed (restrictTwice first (rows first second seed))
    (unit first second seed) :=
  AcceptedModel.restrictRows (original := original) (after := middle)
    (AcceptedModel.restrictRows (original := AcceptedModel.compiled first) (after := after) ((Theory).canonicalSeed Seed).rows)

theorem full : FullTarget (rows first second seed) ((AcceptedModel.written second).domains.templates C) :=
  (Theory).canonical_full Seed

theorem computes : (AcceptedModel.written second).RowsCompute (rows first second seed) :=
  (ConsequentLaws.rows_compute_iff _ _ (full first second seed) (AcceptedModel.compiled second).result.certificate.typed).mpr
    ((Theory).canonical_guarded_model Seed)

private def liftSeed {target : LastModel Y} {base : DiagramMap X Y}
    (originalRows : DemandInterpretation.Map seed (restrictTwice first target) base) : SoundStage Seed target where
  map := base
  rows :=
    let middleLift := Relative.liftSeed (whole := first.scope) (guards := first.guards) originalRows
    (Relative.liftSeed (whole := second.scope) (guards := second.guards) middleLift.rows).rows
  sound impossible := impossible.elim

/-- The one-shot free model has the same relative universal property
    as the sequential construction over the original assigned rows. -/
theorem initial (target : LastModel Y)
    (targetFull : FullTarget target ((AcceptedModel.written second).domains.templates C))
    (targetComputes : (AcceptedModel.written second).RowsCompute target)
    (base : DiagramMap X Y) (originalRows : DemandInterpretation.Map seed (restrictTwice first target) base) :
    ∃ extended : DiagramMap (Free first second seed) Y,
      Nonempty (DemandInterpretation.Map (rows first second seed) target extended) ∧
      composeMap (unit first second seed) extended = base ∧
      ∀ other, DemandInterpretation.Map (rows first second seed) target other →
        composeMap (unit first second seed) other = base → other = extended :=
  (Theory).initial_over_seed Seed target targetFull (liftSeed first second seed originalRows)
    ((ConsequentLaws.rows_compute_iff _ _ targetFull (AcceptedModel.compiled second).result.certificate.typed).mp targetComputes)

end OneShot

private def diagramIdentity {Y : Diagram.{m,m,m} J} : DiagramMap Y Y where
  component i := Map.identityMap (Y.carrier i)
  commutes _ _ := rfl

private def rowIdentity {Y : Diagram.{m,m,m} J} (model : LastModel Y) :
    DemandInterpretation.Map model model diagramIdentity where
  row row := row
  input _ _ := rfl
  output _ := rfl

/-- The comparison is strict on both sets of constructor rows. Its
    inverses and its agreement with the seed are equations of diagram maps. -/
structure Comparison where
  toOneShot : DiagramMap (twiceFree first second seed) (OneShot.Free first second seed)
  toSuccessive : DiagramMap (OneShot.Free first second seed) (twiceFree first second seed)
  sendRows : DemandInterpretation.Map (twiceRows first second seed) (OneShot.rows first second seed) toOneShot
  receiveRows : DemandInterpretation.Map (OneShot.rows first second seed) (twiceRows first second seed) toSuccessive
  sendAgrees : composeMap (twiceUnit first second seed) toOneShot = OneShot.unit first second seed
  receiveAgrees : composeMap (OneShot.unit first second seed) toSuccessive = twiceUnit first second seed
  successiveInverse : composeMap toOneShot toSuccessive = diagramIdentity
  oneShotInverse : composeMap toSuccessive toOneShot = diagramIdentity

/-- The two ways of freely adjoining the checked operations give
    isomorphic diagrams over the old carrier, with strict interpretations
    in both directions in the same final compiled presentation. -/
theorem successive_oneShot_comparison : Nonempty (Comparison first second seed) := by
  let oldUnit := twiceUnit first second seed
  let oneUnit := OneShot.unit first second seed
  let twoRows := twiceRows first second seed
  let oneRows := OneShot.rows first second seed
  have twoFull := AcceptedModel.full second (AcceptedModel.rows first seed)
  have twoComputes : (AcceptedModel.written second).RowsCompute twoRows :=
    AcceptedModel.computes second (AcceptedModel.rows first seed)
  have oneFull := OneShot.full first second seed
  have oneComputes : (AcceptedModel.written second).RowsCompute oneRows := OneShot.computes first second seed
  obtain ⟨send, ⟨sendRows⟩, sendAgrees, _⟩ := initial_over_original_rows first second seed oneRows oneFull oneComputes
    oneUnit (OneShot.unitRows first second seed)
  obtain ⟨receive, ⟨receiveRows⟩, receiveAgrees, _⟩ := OneShot.initial first second seed twoRows twoFull twoComputes
    oldUnit (twiceUnitRows first second seed)
  refine ⟨⟨send, receive, sendRows, receiveRows, sendAgrees, receiveAgrees, ?_, ?_⟩⟩
  · obtain ⟨_, _, _, unique⟩ := initial_over_original_rows first second seed twoRows twoFull twoComputes
      oldUnit (twiceUnitRows first second seed)
    have compositeAgrees : composeMap oldUnit (composeMap send receive) = oldUnit :=
      (congrArg (fun f => composeMap f receive) sendAgrees).trans receiveAgrees
    exact (unique _ (composeRows sendRows receiveRows) compositeAgrees).trans (unique _ (rowIdentity first twoRows) rfl).symm
  · obtain ⟨_, _, _, unique⟩ := OneShot.initial first second seed oneRows oneFull oneComputes
      oneUnit (OneShot.unitRows first second seed)
    have compositeAgrees : composeMap oneUnit (composeMap receive send) = oneUnit :=
      (congrArg (fun f => composeMap f send) receiveAgrees).trans sendAgrees
    exact (unique _ (composeRows receiveRows sendRows) compositeAgrees).trans (unique _ (rowIdentity first oneRows) rfl).symm

/-- The underlying comparison maps are unique over the original carrier. -/
theorem Comparison.unique_maps (left right : Comparison first second seed) :
    left.toOneShot = right.toOneShot ∧ left.toSuccessive = right.toSuccessive := by
  obtain ⟨_, _, _, forward⟩ := initial_over_original_rows first second seed (OneShot.rows first second seed)
    (OneShot.full first second seed) (OneShot.computes first second seed)
    (OneShot.unit first second seed) (OneShot.unitRows first second seed)
  obtain ⟨_, _, _, backward⟩ := OneShot.initial first second seed (twiceRows first second seed)
    (AcceptedModel.full second (AcceptedModel.rows first seed)) (AcceptedModel.computes second (AcceptedModel.rows first seed))
    (twiceUnit first second seed) (twiceUnitRows first second seed)
  exact ⟨(forward _ left.sendRows left.sendAgrees).trans (forward _ right.sendRows right.sendAgrees).symm,
    (backward _ left.receiveRows left.receiveAgrees).trans (backward _ right.receiveRows right.receiveAgrees).symm⟩

end SuccessiveAppends

end Tower

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
