import CubicalSignatureAdaptiveRoofPathComparison

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model imageModel)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {A B D : Diagram.{m,m,m} J}

def RowSeparated (rows : Rows (C := C) sig D) : Prop :=
  ∀ {op} (first next : rows.Row op), (∀ slot, rows.input first slot = rows.input next slot) → first = next

section Pullback

variable {first : DiagramMap A D} {next : DiagramMap B D}
  {source : Rows (C := C) sig A} {target : Rows (C := C) sig B} {common : Rows (C := C) sig D}
  (left : DemandInterpretation.Map source common first) (right : DemandInterpretation.Map target common next)

/-- A separated common model makes the input-paired pullback
    commute on the actual row witnesses. -/
theorem pullback_rows_agree (separated : RowSeparated common) {op}
    (record : DemandInterpretation.Pullback.Row (f := first) (g := next) (x := source) (y := target) op) :
    left.row record.left = right.row record.right :=
  separated _ _ (fun slot => (left.input record.left slot).trans
    ((record.agrees slot).trans (right.input record.right slot).symm))

end Pullback

variable {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations)

theorem imageModel_separated (a : Model covers sortEq) : RowSeparated (imageModel covers a).rows := by
  intro op first next inputs
  apply Subtype.ext
  exact Prod.ext (funext inputs) ((imageModel covers a).full.1.functional first next inputs)

section Roofs

variable {X Y : Diagram.{m,m,m} J}
  (source : Rows (C := C) header.signature X) (target : Rows (C := C) header.signature Y)

set_option hygiene false in
local notation "Whole" => WholeRoof (sortEq := sortEq) covers cof source target

variable {left right common : Whole}
    (first : WholeHom covers cof source target left common)
    (next : WholeHom covers cof source target right common)

/-- The strict common refinement, with both maps to the shared roof
    commuting on actual operation rows as well as the carriers. -/
structure CommonRefinement where
  roof : Whole
  toLeft : WholeHom covers cof source target roof left
  toRight : WholeHom covers cof source target roof right
  commutes : WholeHom.comp covers toLeft first = WholeHom.comp covers toRight next

private theorem projection_triangle {W : Diagram.{m,m,m} J} (leg : DiagramMap common.1.carrier W)
    (firstLeg : DiagramMap left.1.carrier W) (nextLeg : DiagramMap right.1.carrier W)
    (firstTriangle : composeMap first.value leg = firstLeg) (nextTriangle : composeMap next.value leg = nextLeg) :
    composeMap (DiagramPullback.right first.value next.value) nextLeg =
      composeMap (DiagramPullback.left first.value next.value) firstLeg :=
  (congrArg (composeMap (DiagramPullback.right first.value next.value)) nextTriangle).symm.trans
    ((congrArg (fun compare => composeMap compare leg) (DiagramPullback.commutes first.value next.value)).symm.trans
      (congrArg (composeMap (DiagramPullback.left first.value next.value)) firstTriangle))

/-- Pulling back two refinements into an apex with separated rows
    gives a strict common refinement. A certified right comparison
    supplies the relative cube lifts of its left projection. -/
noncomputable def commonRefinement (separated : RowSeparated common.2.rows)
    (certified : LeftLeg cof next.value) : CommonRefinement covers cof source target first next := by
  let functional : TargetEvaluation.Functional common.2.rows := common.2.full.1.functional
  let projectLeft := DiagramPullback.left first.value next.value
  let projectRight := DiagramPullback.right first.value next.value
  let paired := DemandInterpretation.Pullback.records first.carries next.carries functional
  let rowsLeft := DemandInterpretation.Pullback.leftRows first.carries next.carries functional
  let rowsRight := DemandInterpretation.Pullback.rightRows first.carries next.carries functional
  let span : Span cof X Y :=
    ⟨DiagramPullback.diagram first.value next.value, composeMap projectLeft left.1.left, composeMap projectLeft left.1.right,
      (LeftLeg.pullback certified first.value).compose left.1.lifting⟩
  let roof : Whole := ⟨span,
    ⟨paired,
      ⟨DemandInterpretation.Pullback.full first.carries next.carries functional left.2.full.1 right.2.full.1,
        ConsequentLaws.pullback_computes _ first.carries next.carries functional left.2.full.2 right.2.full.2⟩,
      composeRows rowsLeft left.2.left, composeRows rowsLeft left.2.right⟩⟩
  let toLeft : WholeHom covers cof source target roof left :=
    ⟨projectLeft, rowsLeft, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let toRight : WholeHom covers cof source target roof right :=
    ⟨projectRight, rowsRight,
      projection_triangle covers cof source target first next common.1.left left.1.left right.1.left first.left next.left,
      projection_triangle covers cof source target first next common.1.right left.1.right right.1.right first.right next.right,
      fun op entry => (next.leftRows op entry.right).symm.trans
        ((congrArg (common.2.left.row (op := op)) (pullback_rows_agree first.carries next.carries separated entry)).symm.trans
          (first.leftRows op entry.left)),
      fun op entry => (next.rightRows op entry.right).symm.trans
        ((congrArg (common.2.right.row (op := op)) (pullback_rows_agree first.carries next.carries separated entry)).symm.trans
          (first.rightRows op entry.left))⟩
  refine ⟨roof, toLeft, toRight, ?_⟩
  apply WholeHom.ext covers
  · exact DiagramPullback.commutes first.value next.value
  · intro op entry
    exact pullback_rows_agree first.carries next.carries separated entry

private theorem paired_row_ext {op : header.signature.Operation}
    {a b : DemandInterpretation.Pullback.Row (f := first.value) (g := next.value)
      (x := left.2.rows) (y := right.2.rows) op}
    (leftEq : a.left = b.left) (rightEq : a.right = b.right) : a = b := by
  cases a
  cases b
  cases leftEq
  cases rightEq
  rfl

variable (separated : RowSeparated common.2.rows) (certified : LeftLeg cof next.value)

set_option hygiene false in
local notation "Joined" => commonRefinement covers cof source target first next separated certified

/-- The constructed common refinement is terminal among the exact
    commuting full refinements over this pair of arrows. -/
theorem factor_common_refinement {candidate : Whole} (toLeft : WholeHom covers cof source target candidate left)
    (toRight : WholeHom covers cof source target candidate right)
    (commutes : WholeHom.comp covers toLeft first = WholeHom.comp covers toRight next) :
    ∃ compare : WholeHom covers cof source target candidate (Joined).roof,
      WholeHom.comp covers compare (Joined).toLeft = toLeft ∧ WholeHom.comp covers compare (Joined).toRight = toRight ∧
      ∀ other : WholeHom covers cof source target candidate (Joined).roof,
        WholeHom.comp covers other (Joined).toLeft = toLeft → WholeHom.comp covers other (Joined).toRight = toRight →
        other = compare := by
  have square : composeMap toLeft.value first.value = composeMap toRight.value next.value :=
    congrArg (fun map : WholeHom covers cof source target candidate common => map.value) commutes
  let lift : WholeHom covers cof source target candidate (Joined).roof :=
    ⟨DiagramPullback.lift first.value next.value toLeft.value toRight.value square,
      DemandInterpretation.Pullback.liftRows first.carries next.carries common.2.full.1.functional
        toLeft.carries toRight.carries square,
      toLeft.left, toLeft.right, toLeft.leftRows, toLeft.rightRows⟩
  refine ⟨lift, rfl, rfl, ?_⟩
  intro other leftEq rightEq
  apply WholeHom.ext covers
  · exact DiagramPullback.lift_unique first.value next.value (square := square) other.value
      (congrArg (fun map : WholeHom covers cof source target candidate left => map.value) leftEq)
      (congrArg (fun map : WholeHom covers cof source target candidate right => map.value) rightEq)
  · intro op row
    apply paired_row_ext covers cof source target first next
    · exact congrArg (fun map : WholeHom covers cof source target candidate left => map.carries.row (op := op) row) leftEq
    · exact congrArg (fun map : WholeHom covers cof source target candidate right => map.carries.row (op := op) row) rightEq

end Roofs

section Obstruction

variable {X : Diagram.{m,m,m} J} (seed : Rows (C := C) header.signature X)
  (full : Full (stage (sortEq := sortEq) covers).written seed)

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "Whole" => WholeRoof (sortEq := sortEq) covers cof seed seed

private def markedRows : Rows (C := C) header.signature X where
  Row op := seed.Row op × Bool
  input entry slot := seed.input entry.1 slot
  output entry := seed.output entry.1

private def eraseMark : DemandInterpretation.Map (markedRows seed) seed (CoverModels.identity X) where
  row := Prod.fst
  input _ _ := rfl
  output _ := rfl

private def mark (label : Bool) : DemandInterpretation.Map seed (markedRows seed) (CoverModels.identity X) where
  row entry := (entry, label)
  input _ _ := rfl
  output _ := rfl

include full in
private theorem marked_full : Full Written (markedRows seed) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro op first next same
    exact full.1.functional first.1 next.1 same
  · intro op env checks
    obtain ⟨row, inputs⟩ := full.1.eligible env (fun guard => DemandTest.holds_map (eraseMark seed) (checks guard))
    exact ⟨(row, false), inputs⟩
  · intro op row guard
    exact DemandTest.holds_map (mark seed false) (full.1.reverse row.1 guard)
  · intro i d law
    dsimp only
    intro row
    exact (full.2 law row.1).map (mark seed false)

private def plainSpan : Span cof X X :=
  ⟨X, CoverModels.identity X, CoverModels.identity X, LeftLeg.identity X cof⟩

noncomputable def plainRoof : Whole :=
  ⟨plainSpan cof, Roof.identity full cof⟩

noncomputable def markedRoof : Whole :=
  ⟨plainSpan cof, ⟨markedRows seed, marked_full covers seed full, eraseMark seed, eraseMark seed⟩⟩

/-- Parallel refinements with identical certified carriers can
    differ in the actual rows that they choose. -/
noncomputable def markRefinement (side : Bool) :
    WholeHom covers cof seed seed (plainRoof covers cof seed full) (markedRoof covers cof seed full) :=
  ⟨CoverModels.identity X, mark seed side, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

noncomputable def eraseRefinement :
    WholeHom covers cof seed seed (markedRoof covers cof seed full) (plainRoof covers cof seed full) :=
  ⟨CoverModels.identity X, eraseMark seed, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

noncomputable def mark_certified (side : Bool) : LeftLeg cof (markRefinement covers cof seed full side).value :=
  LeftLeg.identity X cof

theorem mark_erase (side : Bool) :
    WholeHom.comp covers (markRefinement covers cof seed full side) (eraseRefinement covers cof seed full) =
      Refinement.identity covers (plainRoof covers cof seed full).2 := rfl

private theorem noGuardOfNullary {arity : Arity J} (empty : arity = .empty) (context : Context sig arity)
    (guard : context.Guard) : False := by
  subst arity
  cases context
  exact PEmpty.elim guard

/-- For a nullary operation every full roof must provide a row.
    Thus no full strict refinement into the plain roof can equalize
    the two parallel certified maps into the marked roof. -/
theorem certified_pair_no_equalizer {op : header.signature.Operation}
    (nullary : (header.signature.head op).inputs = .empty)
    {candidate : Whole} (prior : WholeHom covers cof seed seed candidate (plainRoof covers cof seed full)) :
    WholeHom.comp covers prior (markRefinement covers cof seed full false) ≠
      WholeHom.comp covers prior (markRefinement covers cof seed full true) := by
  intro equal
  have empty : (header.signature.head op).inputs.scope.Variable = PEmpty :=
    congrArg (fun arity : Arity J => arity.scope.Variable) nullary
  let env : (header.signature.head op).inputs.scope.Env candidate.1.carrier :=
    fun slot => PEmpty.elim (cast empty slot)
  obtain ⟨entry, _⟩ := candidate.2.full.1.eligible (op := op) env (fun guard =>
    (noGuardOfNullary nullary ((Written).domains.context op) guard).elim)
  have contradiction := congrArg (fun arrow : WholeHom covers cof seed seed candidate (markedRoof covers cof seed full) =>
    (arrow.carries.row (op := op) entry).2) equal
  exact Bool.noConfusion contradiction

/-- Postcomposing with the marked-row erasure still gives a relative
    edge-path homotopy. Pre-equalizing strict refinements are stronger. -/
theorem marked_edges_homotopic :
    Nerve.EdgeHomotopy
      (Nerve.EdgePath.edge (D := wholeCategory covers cof seed seed sortEq) (markRefinement covers cof seed full false))
      (Nerve.EdgePath.edge (D := wholeCategory covers cof seed seed sortEq) (markRefinement covers cof seed full true)) :=
  (Nerve.splitting_homotopy (D := wholeCategory covers cof seed seed sortEq) _
    (eraseRefinement covers cof seed full) (mark_erase covers cof seed full false)).trans
    (Nerve.splitting_homotopy (D := wholeCategory covers cof seed seed sortEq) _
      (eraseRefinement covers cof seed full) (mark_erase covers cof seed full true)).symm

end Obstruction

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
