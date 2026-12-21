import CubicalSignatureIndependentAppend
import CubicalSignatureRelativeAppend
import CubicalSignatureIndependentSourceExample

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.RelativeExample

open LedgerIteration ConstructorCharts ScheduledTarget
open BoundSides (CubeSub)
open DeclarativeRaw.Named (Names)
open DeclarativeRaw (Assembly)
open Signature

universe u

noncomputable section

private def selected {A : Type u} {tested : Option A} {success : A} (_ : tested = some success) : A := success
private abbrev original := selected Independent.Example.checked_whole_source
private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain
private abbrev Name := Independent.Example.Name

private def headerTable {SortLabel VarLabel Token Root RootLabel : Type}
    {table : Table SortLabel VarLabel Token Root RootLabel} {sortNames : Names SortLabel sorts.Obj}
    (_ : Table.Checked sortNames table) := table

private def hostSorts {SortLabel VarLabel Token Root RootLabel : Type}
    {table : Table SortLabel VarLabel Token Root RootLabel} {sortNames : Names SortLabel sorts.Obj}
    (_ : Table.Checked sortNames table) := sortNames

private abbrev olderTable := headerTable original.headers
private abbrev sortNames := hostSorts original.headers
private abbrev written := original.result.certificate.lower
private abbrev older := original.headers.signature

private def rootNames : Names Unit PUnit where
  lookup _ := some PUnit.unit
  denotes _ node := PUnit.unit = node
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def noNames {A : Type} : Names Name A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def newHeader : Written Unit Name Bool PEmpty :=
  .product PUnit noNames (fun _ => .literal () 0) (.result noNames (.literal () 0))

private def freshTable : Table Unit Name Bool PUnit Unit := ⟨rootNames, fun _ => newHeader⟩

private def argumentShape : Arity sorts := (.empty : Arity sorts).small () 0

private def newTelescope : Telescope sorts .empty :=
  .smallProduct PUnit (fun _ => ()) (fun _ => 0) (.result () 0)

private def freshHeaders : Table.Checked sortNames freshTable :=
  ⟨fun _ => ⟨newTelescope, .product .result,
    .product (fun _ => .literal rfl) (.result (.literal rfl))⟩⟩

private abbrev fresh := freshHeaders.signature
private def freshOp : fresh.Operation := ⟨PUnit.unit, PUnit.unit⟩
private def freshRaw : freshTable.RawOperation := ⟨PUnit.unit, PUnit.unit⟩

/-- The raw append uses the actual compiled old header, including its
    external branch and its function-indexed argument family. -/
theorem retained_head_lookup (choice : Bool) :
    ((Table.appendChecked olderTable freshTable sortNames original.headers freshHeaders).names.lookup
      (Table.oldName ((), [choice]))).isSome = true := by
  exact (congrArg Option.isSome (Table.lookup_old_typed olderTable freshTable sortNames original.headers freshHeaders
    ((), [choice]))).trans (by cases choice <;> rfl)

private abbrev joined := Table.append olderTable freshTable

private theorem new_reference (reference : joined.RawReference (Table.newName ((), []))) :
    reference.val = Table.newRaw olderTable freshTable freshRaw :=
  Option.some.inj (reference.property.symm.trans
    ((Table.lookup_new_raw olderTable freshTable ((), [])).trans rfl))

private def rawSlot : (freshTable.rawLayout freshRaw).Slot := .inr PUnit.unit

private def rawNames : Names Name (freshTable.rawLayout freshRaw).Slot where
  lookup
    | .base => some rawSlot
    | _ => none
  denotes label address := match label with
    | .base => rawSlot = address
    | _ => False
  exact label _ := by
    cases label
    · simp
    · exact ⟨Option.some.inj, congrArg some⟩
    · simp

inductive NewLaw : sorts.Obj → Nat → Type
  | computation : NewLaw () 0

private def rawAdditions : Independent.Additions (J := sorts) olderTable freshTable where
  arguments actual := by
    rcases actual with ⟨root, selected⟩
    cases root
    cases selected
    exact .extend .empty noNames (fun _ => none)
  IndexLaw := NewLaw
  index {_ _} law := by
    cases law
    exact ⟨Table.newName ((), []), ⟨(), 0, (), CubeSub.identity⟩,
      fun reference => (new_reference reference).symm ▸ rawNames, fun _ => .var .base⟩
  Identity := PEmpty
  identity name := name.elim

private def bodyOf
    {body : Independent.Body (J := sorts) olderTable}
    {solver : Assembly} {sortEq : DecidableEq sorts.Obj}
    {policy : ∀ header : Table.Checked sortNames olderTable,
      DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) chain}
    (_ : Independent.Compiled body sortEq solver policy) := body

private abbrev oldBody := bodyOf original

private def appendedBody : Independent.Body (J := sorts) joined :=
  Independent.Body.append olderTable freshTable oldBody rawAdditions

theorem old_raw_endpoint_replayed (side : Bool) :
    let oldCell := oldBody.identity PUnit.unit
    let originalRef : olderTable.RawReference oldCell.subject := ⟨_, rfl⟩
    (appendedBody.identity (Sum.inl PUnit.unit)).endpoint (Table.sendOld olderTable freshTable originalRef) side =
      (oldCell.endpoint originalRef side).embed olderTable freshTable := by
  dsimp only
  exact congrArg (fun reference => (oldBody.identity PUnit.unit).endpoint reference side |>.embed olderTable freshTable)
    (Table.oldReference_send olderTable freshTable _)

private abbrev larger := Append.combined fresh older

private def formalSlot : argumentShape.scope.Variable := .inr PUnit.unit

private def widened : Append.Additions fresh older where
  domains actual := by
    rcases actual with ⟨head, selected⟩
    cases head
    cases selected
    exact .extend .empty (fun _ => none)
  IndexLaw := NewLaw
  index {_ _} law := by
    cases law
    exact ⟨Append.added (old := older) fresh freshOp, CubeSub.identity, (), .var formalSlot⟩
  Identity := PEmpty
  cell := PEmpty.elim
  dimension := PEmpty.elim
  face name := name.elim

private abbrev growing := widened.presentation written

private theorem typed : ConsequentLaws.Typed (C := chain) growing := by
  intro i d law
  cases law with
  | index name =>
    rcases name with (oldName | newName)
    · cases oldName
      exact .var _
    · cases newName
      exact .var _
  | endpoint name side =>
    rcases name with (oldName | impossible)
    · cases oldName
      cases side <;> exact .var _
    · exact impossible.elim

private abbrev labels := SignatureVaryingInfinitary.naturalDiagram sorts
private noncomputable abbrev previous := written.model chain labels
private noncomputable abbrev greater := widened.records written previous
private noncomputable abbrev incl := widened.unit written previous

private noncomputable def someOldPoint : ((ConsequentLaws.canonicalAt written chain labels).carrier ()).At 0 :=
  ((ConsequentLaws.seedInclusion written chain labels).component ()).apply (d := 0) (5 : Nat)

private noncomputable def someNewPoint : ((widened.Free written previous).carrier ()).At 0 :=
  (incl.component ()).apply someOldPoint

/-- The new unary operation has an actual row at an old included
    argument. Its written calculation identifies the output with that
    very argument in the free extension. -/
theorem new_unary_computes :
    ∃ row : greater.Row (Append.added (old := older) fresh freshOp),
      greater.input row formalSlot = someNewPoint ∧ greater.output row = someNewPoint := by
  have full := widened.free_full written previous
  let env : argumentShape.scope.Env (widened.Free written previous)
    | .inl impossible => impossible.elim
    | .inr _ => someNewPoint
  obtain ⟨row, inputs⟩ := full.eligible (op := Append.added (old := older) fresh freshOp) env (by
    intro check
    rcases check with (impossible | missing)
    · exact impossible.elim
    · cases missing.property)
  let law := Signature.Presentation.Law.index (written := growing) (Sum.inr NewLaw.computation)
  have calculated := widened.free_laws written previous typed law row
  have atVariable := LedgerIteration.TargetEvaluation.inspect greater (fun slot => greater.input row slot) calculated
  change greater.input row formalSlot =
    ((widened.Free written previous).arrow ()).apply
      (((widened.Free written previous).carrier ()).restrict (greater.output row) (CubeSub.identity : CubeSub 0 0)) at atVariable
  have output : ((widened.Free written previous).arrow ()).apply
      (((widened.Free written previous).carrier ()).restrict (greater.output row) (CubeSub.identity : CubeSub 0 0)) =
      greater.output row :=
    ((widened.Free written previous).identity _).trans
      (((widened.Free written previous).carrier ()).identity (greater.output row))
  exact ⟨row, inputs formalSlot, output.symm.trans (atVariable.symm.trans (inputs formalSlot))⟩

private abbrev oldCell := written.cell PUnit.unit
private abbrev oldScope := (older.head oldCell).inputs.scope

private def oldInput : oldScope.Env (ConsequentLaws.canonicalAt written chain labels) := fun slot =>
  ((ConsequentLaws.seedInclusion written chain labels).component (oldScope.sort slot)).apply
    (d := oldScope.cube slot) (5 : Nat)

private theorem oldFull : FullTarget previous (written.domains.templates chain) :=
  let seed := written.domains.seed chain labels
  ((written.lower chain).canonicalTheory seed).canonical_full seed

private theorem oldReady : (written.domains.context oldCell).Valid previous oldInput := by
  refine ⟨⟨True.intro, fun impossible => by cases impossible.property⟩, ?_⟩
  rintro ⟨slot, _⟩
  let name : argumentShape.scope.Variable := .inr PUnit.unit
  exact .project () (.restrict CubeSub.identity (.var name))

private theorem actual_old :
    ∃ row : previous.Row oldCell, ∀ slot, previous.input row slot = oldInput slot :=
  oldFull.eligible (op := oldCell) oldInput (((written.domains.context oldCell).valid_iff_checks previous oldFull.functional oldInput).mp oldReady)

private def earlierRow : previous.Row oldCell := Classical.choose actual_old

/-- The old endpoint remains the same compiled expression on the
    actual old row carried into the relative free extension. -/
theorem original_endpoint_computes_after_append (side : Bool) :
    let law := Signature.Presentation.Law.endpoint (written := written) PUnit.unit side
    let eq := written.equation law
    let lifted := (widened.unitRows written previous).row earlierRow
    DemandTerm.Eval greater (DemandScope.Env.map incl (fun slot => previous.input earlierRow slot : oldScope.Env _))
      ((Append.code fresh eq.result).lower chain) ((eq.lower chain).observe ((Append.reduct fresh greater).output lifted)) := by
  have computations : written.RowsCompute previous := ConsequentLaws.canonical_computes written labels original.result.certificate.typed
  let env : oldScope.Env (ConsequentLaws.canonicalAt written chain labels) := fun slot => previous.input earlierRow slot
  have value := widened.uses_old_row written previous oldFull.functional computations
    (Signature.Presentation.Law.endpoint (written := written) PUnit.unit side) earlierRow env
    (fun slot => Code.var slot) (fun slot => .var slot)
  cases side <;> exact value

end

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.RelativeExample
