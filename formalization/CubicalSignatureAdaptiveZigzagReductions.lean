import CubicalSignatureAdaptiveZigzagRoofs

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.ZigzagRoofs

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RoofLocalization (Model Strict Transformation)
open RawPrefixRecovery.Models (Rows)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations)

set_option hygiene false in
local notation "Objects" => Model covers sortEq
set_option hygiene false in
local notation "Roof(" a "," b ")" => WholeRoof (sortEq := sortEq) covers cof (Model.rows a) (Model.rows b)

section Unit

variable {a b a' b' : Objects} {first : Roof(a,b)} {next : Roof(a',b')}
  {left : Strict covers a a'} {right : Strict covers b b'}

private theorem row_pair_eq {A B D : Diagram.{m,m,m} J} {f : DiagramMap A D} {g : DiagramMap B D}
    {rowsA : Rows (C := C) header.signature A} {rowsB : Rows (C := C) header.signature B}
    {op : header.signature.Operation}
    {first next : DemandInterpretation.Pullback.Row (f := f) (g := g) (x := rowsA) (y := rowsB) op}
    (sameA : first.left = next.left) (sameB : first.right = next.right) : first = next := by
  cases first
  cases next
  cases sameA
  cases sameB
  rfl

/-- Insert an identity column after a roof by choosing the exact row
    of its right leg in the new pullback coordinate. -/
noncomputable def insertUnit (roof : Roof(a,b)) :
    SpanMap covers cof (Strict.identity covers a) (Strict.identity covers b) roof
      (join covers cof roof (unitRoof covers cof b)) :=
  let strict := Refinement.intoRightUnit covers roof.2 b.full
  ⟨strict.value, strict.carries, strict.left, strict.right, strict.leftRows, strict.rightRows⟩

theorem insertUnit_natural (move : SpanMap covers cof left right first next) :
    (insertUnit covers cof first).vertical covers cof
        (SpanMap.horizontal covers cof move (SpanMap.unitMap covers cof right)) =
      move.vertical covers cof (insertUnit covers cof next) := by
  apply SpanMap.ext covers cof
  · apply DiagramMap.ext_components
    intro i d point
    exact Subtype.ext (Prod.ext rfl
      (congrArg (fun arrow : DiagramMap first.1.carrier b'.carrier => (arrow.component i).apply point) move.rightMap).symm)
  · intro op row
    exact row_pair_eq rfl (move.rightRows op row).symm

end Unit

section Suffix

variable {a b a' b' : Objects}

def Walk.append {shape : List Direction} (prior : Walk covers cof a b shape) :
    {finish : Objects} → {later : List Direction} → Walk covers cof b finish later →
      Walk covers cof a finish (later ++ shape)
  | _, _, .nil => prior
  | _, _, .snoc after direction edge => .snoc (append prior after) direction edge

noncomputable def attachRoof (prior : Roof(a,b)) :
    {finish : Objects} → {later : List Direction} → Walk covers cof b finish later → Roof(a,finish)
  | _, _, .nil => prior
  | _, _, .snoc after direction edge => join covers cof (attachRoof prior after) (edgeRoof covers cof direction edge)

theorem Walk.realize_append {c : Objects} {shape later : List Direction}
    (prior : Walk covers cof a b shape) (next : Walk covers cof b c later) :
    Walk.realize covers cof (append covers cof prior next) = attachRoof covers cof (Walk.realize covers cof prior) next := by
  induction next with
  | nil => rfl
  | snoc prior direction edge ih =>
    exact congrArg (fun earlier => join covers cof earlier (edgeRoof covers cof direction edge)) ih

variable {left : Strict covers a a'} {middle : Strict covers b b'} {first : Roof(a,b)} {next : Roof(a',b')}

noncomputable def attachMap (prior : SpanMap covers cof left middle first next) :
    {finish finish' : Objects} → {later : List Direction} →
    {top : Walk covers cof b finish later} → {bottom : Walk covers cof b' finish' later} →
    {right : Strict covers finish finish'} → Strip covers cof middle top bottom right →
      SpanMap covers cof left right (attachRoof covers cof first top) (attachRoof covers cof next bottom)
  | _, _, _, _, _, _, .nil => prior
  | _, _, _, _, _, _, .snoc after square =>
    SpanMap.horizontal covers cof (attachMap prior after) (edgeMap covers cof _ _ _ _ _ square)

section Insertion

variable (prefixMove : SpanMap covers cof left middle first next)

/-- Once a column is inserted, any finite suffix transports that
    comparison through its actual multi-step pullback. -/
noncomputable def insertWithSuffix {finish : Objects} {later : List Direction}
    (roof : Roof(a,b)) (suffix : Walk covers cof b finish later) :
    SpanMap covers cof (Strict.identity covers a) (Strict.identity covers finish)
      (attachRoof covers cof roof suffix) (attachRoof covers cof (join covers cof roof (unitRoof covers cof b)) suffix) :=
  attachMap covers cof (insertUnit covers cof roof) (Strip.identity covers cof suffix)

/-- The interior insertion is natural in all the vertical maps of the
    suffix, including when its intermediate and endpoint carriers vary. -/
theorem insertWithSuffix_natural {finish finish' : Objects} {later : List Direction}
    {top : Walk covers cof b finish later} {bottom : Walk covers cof b' finish' later}
    {finishMap : Strict covers finish finish'} (suffix : Strip covers cof middle top bottom finishMap) :
    (insertWithSuffix covers cof first top).vertical covers cof
      (attachMap covers cof (SpanMap.horizontal covers cof prefixMove (SpanMap.unitMap covers cof middle)) suffix) =
    (attachMap covers cof prefixMove suffix).vertical covers cof (insertWithSuffix covers cof next bottom) := by
  induction suffix with
  | nil => exact insertUnit_natural covers cof prefixMove
  | @snoc _ _ _ _ _ top bottom middle' right prior direction edge edge' square ih =>
    let step := edgeMap covers cof middle' right direction edge edge' square
    let topId := SpanMap.identity covers cof (edgeRoof covers cof direction edge)
    let bottomId := SpanMap.identity covers cof (edgeRoof covers cof direction edge')
    let buildTop := insertWithSuffix covers cof first top
    let buildBottom := insertWithSuffix covers cof next bottom
    let moveOriginal := attachMap covers cof prefixMove prior
    let moveInserted := attachMap covers cof
      (SpanMap.horizontal covers cof prefixMove (SpanMap.unitMap covers cof middle)) prior
    have rearrange :
        (SpanMap.horizontal covers cof buildTop topId).vertical covers cof
            (SpanMap.horizontal covers cof moveInserted step) =
          (SpanMap.horizontal covers cof moveOriginal step).vertical covers cof
            (SpanMap.horizontal covers cof buildBottom bottomId) :=
      (SpanMap.horizontal_vertical covers cof buildTop topId moveInserted step).symm.trans
        ((congrArg (fun moved => SpanMap.horizontal covers cof moved step) ih).trans
          (SpanMap.horizontal_vertical covers cof moveOriginal step buildBottom bottomId))
    simpa only [insertWithSuffix, Strip.identity, attachMap, edgeMap_identity, attachRoof, step, topId, bottomId, buildTop, buildBottom, moveOriginal, moveInserted] using rearrange

/-- Before presenting a fold the new walk is literally obtained by
    inserting a forward identity in the written finite zigzag. -/
def insertWalk {finish : Objects} {shape later : List Direction}
    (prior : Walk covers cof a b shape) (suffix : Walk covers cof b finish later) :
    Walk covers cof a finish (later ++ (Direction.forward :: shape)) :=
  Walk.append covers cof (.snoc prior .forward (Strict.identity covers b)) suffix

theorem realize_insertWalk {finish : Objects} {shape later : List Direction}
    (prior : Walk covers cof a b shape) (suffix : Walk covers cof b finish later) :
    Walk.realize covers cof (insertWalk covers cof prior suffix) =
      attachRoof covers cof (join covers cof (Walk.realize covers cof prior) (unitRoof covers cof b)) suffix :=
  Walk.realize_append covers cof (.snoc prior .forward (Strict.identity covers b)) suffix

noncomputable def insertWalkRefinement {finish : Objects} {shape later : List Direction}
    (prior : Walk covers cof a b shape) (suffix : Walk covers cof b finish later) :
    WholeHom covers cof a.rows finish.rows
      (Walk.realize covers cof (Walk.append covers cof prior suffix))
      (Walk.realize covers cof (insertWalk covers cof prior suffix)) :=
  (Walk.realize_append covers cof prior suffix).symm ▸
    ((realize_insertWalk covers cof prior suffix).symm ▸
      SpanMap.asRefinement covers cof (insertWithSuffix covers cof (Walk.realize covers cof prior) suffix))

end Insertion

end Suffix

section Simplices

variable {start finish : Objects} {shape : List Direction} {n : Nat}
  (sample : WalkSimplex covers cof start finish shape n)

set_option hygiene false in
local notation "RoofCat" => wholeCategory covers cof start.rows finish.rows sortEq

private noncomputable def insertStrip {top bottom : Walk covers cof start finish shape}
    (rect : Strip covers cof (Strict.identity covers start) top bottom (Strict.identity covers finish)) :
    Strip covers cof (Strict.identity covers start)
      (.snoc top .forward (Strict.identity covers finish))
      (.snoc bottom .forward (Strict.identity covers finish)) (Strict.identity covers finish) :=
  .snoc rect (edgeSquare_identity covers cof .forward (Strict.identity covers finish))

noncomputable def insertSimplex : WalkSimplex covers cof start finish (Direction.forward :: shape) n where
  walk vertex := .snoc (sample.walk vertex) .forward (Strict.identity covers finish)
  edge arrow := insertStrip covers cof (sample.edge arrow)
  edge_id vertex :=
    congrArg (insertStrip covers cof) (sample.edge_id vertex)
  edge_comp first next :=
    congrArg (insertStrip covers cof) (sample.edge_comp first next)

theorem insertSimplex_pull {d : Nat} (raise : Nerve.OrdinalMap d n) :
    insertSimplex covers cof (sample.pull covers cof start finish shape raise) =
      (insertSimplex covers cof sample).pull covers cof start finish (Direction.forward :: shape) raise :=
  rfl

set_option hygiene false in
local notation "Original" => WalkSimplex.realize covers cof start finish shape sample
set_option hygiene false in
local notation "Inserted" =>
  WalkSimplex.realize covers cof start finish (Direction.forward :: shape) (insertSimplex covers cof sample)

/-- End-column insertion acts on entire ordinal simplices, with the
    actual strict unit refinement as its natural transformation. -/
noncomputable def insertionTransformation : Transformation Original Inserted where
  component vertex := SpanMap.asRefinement covers cof (insertUnit covers cof (Walk.realize covers cof (sample.walk vertex)))
  natural arrow := congrArg (SpanMap.asRefinement covers cof)
    (insertUnit_natural covers cof (Strip.realize covers cof (sample.edge arrow.down))).symm

theorem insertionTransformation_pull {d : Nat} (raise : Nerve.OrdinalMap d n) :
    insertionTransformation covers cof (sample.pull covers cof start finish shape raise) =
      Nerve.restrictTransformation (insertionTransformation covers cof sample) raise :=
  rfl

end Simplices

section Merge

variable {a b c a' b' c' : Objects}

noncomputable def composeEdge :
    (direction : Direction) → Edge covers cof a b direction → Edge covers cof b c direction → Edge covers cof a c direction
  | .forward, first, next => Strict.compose covers first next
  | .backward, ⟨first, firstLift⟩, ⟨next, nextLift⟩ =>
    ⟨Strict.compose covers next first, nextLift.compose firstLift⟩

/-- A merged column maps to its two-column pullback expansion by
    choosing precisely the intervening row that its strict map supplies. -/
noncomputable def expandEdge :
    (direction : Direction) → (first : Edge covers cof a b direction) → (next : Edge covers cof b c direction) →
      SpanMap covers cof (Strict.identity covers a) (Strict.identity covers c)
        (edgeRoof covers cof direction (composeEdge covers cof direction first next))
        (join covers cof (edgeRoof covers cof direction first) (edgeRoof covers cof direction next))
  | .forward, first, _ =>
    ⟨DiagramPullback.lift first.carrier (CoverModels.identity b.carrier)
        (CoverModels.identity a.carrier) first.carrier rfl,
      DemandInterpretation.Pullback.liftRows first.rows (Strict.identity covers b).rows b.full.1.functional
        (Strict.identity covers a).rows first.rows rfl,
      rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | .backward, ⟨_first, _⟩, ⟨next, _⟩ =>
    ⟨DiagramPullback.lift (CoverModels.identity b.carrier) next.carrier next.carrier
        (CoverModels.identity c.carrier) rfl,
      DemandInterpretation.Pullback.liftRows (Strict.identity covers b).rows next.rows b.full.1.functional
        next.rows (Strict.identity covers c).rows rfl,
      rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable {left : Strict covers a a'} {middle : Strict covers b b'} {right : Strict covers c c'}
  {direction : Direction}
  {first : Edge covers cof a b direction} {next : Edge covers cof b c direction}
  {first' : Edge covers cof a' b' direction} {next' : Edge covers cof b' c' direction}

theorem composeEdgeSquare (squareFirst : EdgeSquare covers cof left middle direction first first')
    (squareNext : EdgeSquare covers cof middle right direction next next') :
    EdgeSquare covers cof left right direction (composeEdge covers cof direction first next)
      (composeEdge covers cof direction first' next') := by
  cases direction with
  | forward =>
    exact (congrArg (Strict.compose covers first) squareNext).trans
      (congrArg (fun arrow => Strict.compose covers arrow next') squareFirst)
  | backward =>
    exact (congrArg (Strict.compose covers next.1) squareFirst).trans
      (congrArg (fun arrow => Strict.compose covers arrow first'.1) squareNext)

theorem expandEdge_natural (squareFirst : EdgeSquare covers cof left middle direction first first')
    (squareNext : EdgeSquare covers cof middle right direction next next') :
    (expandEdge covers cof direction first next).vertical covers cof
        (SpanMap.horizontal covers cof (edgeMap covers cof left middle direction first first' squareFirst)
          (edgeMap covers cof middle right direction next next' squareNext)) =
      (edgeMap covers cof left right direction (composeEdge covers cof direction first next)
        (composeEdge covers cof direction first' next') (composeEdgeSquare covers cof squareFirst squareNext)).vertical
        covers cof (expandEdge covers cof direction first' next') := by
  cases direction with
  | forward =>
    apply SpanMap.ext covers cof
    · apply DiagramMap.ext_components
      intro i d point
      exact Subtype.ext (Prod.ext rfl
        (congrArg (fun arrow : Strict covers a b' => (arrow.carrier.component i).apply point) squareFirst))
    · intro op entry
      exact row_pair_eq rfl (congrArg (fun arrow : Strict covers a b' => arrow.rows.row (op := op) entry) squareFirst)
  | backward =>
    rcases first with ⟨first, _⟩
    rcases next with ⟨next, _⟩
    rcases first' with ⟨first', _⟩
    rcases next' with ⟨next', _⟩
    apply SpanMap.ext covers cof
    · apply DiagramMap.ext_components
      intro i d point
      exact Subtype.ext (Prod.ext
        (congrArg (fun arrow : Strict covers c b' => (arrow.carrier.component i).apply point) squareNext) rfl)
    · intro op entry
      exact row_pair_eq (congrArg (fun arrow : Strict covers c b' => arrow.rows.row (op := op) entry) squareNext) rfl

end Merge

section EditInContext

variable {a b c d finish : Objects} {before after : List Direction}
  (prior : Walk covers cof a b before) (direction : Direction)
  (first : Edge covers cof b c direction) (next : Edge covers cof c d direction)
  (suffix : Walk covers cof d finish after)

noncomputable def shortWalk : Walk covers cof a finish (after ++ (direction :: before)) :=
  Walk.append covers cof (.snoc prior direction (composeEdge covers cof direction first next)) suffix

def longWalk : Walk covers cof a finish (after ++ (direction :: direction :: before)) :=
  Walk.append covers cof (.snoc (.snoc prior direction first) direction next) suffix

structure MergeComparison where
  common : Roof(a,finish)
  short : WholeHom covers cof a.rows finish.rows
    (Walk.realize covers cof (shortWalk covers cof prior direction first next suffix)) common
  long : WholeHom covers cof a.rows finish.rows
    (Walk.realize covers cof (longWalk covers cof prior direction first next suffix)) common

/-- For any occurrence and finite suffix, the merged and unmerged
    walks have actual strict maps to the same rebracketed roof. -/
noncomputable def compareMerged : MergeComparison covers cof prior direction first next suffix := by
  let base := Walk.realize covers cof prior
  let edge := edgeRoof covers cof direction first
  let following := edgeRoof covers cof direction next
  let common := attachRoof covers cof (join covers cof base (join covers cof edge following)) suffix
  let expand := SpanMap.horizontal covers cof (SpanMap.identity covers cof base) (expandEdge covers cof direction first next)
  let reassociate := Refinement.rebracket covers base.2 edge.2 following.2 b.full.1.functional c.full.1.functional
  let longMap : SpanMap covers cof (Strict.identity covers a) (Strict.identity covers d)
      (join covers cof (join covers cof base edge) following) (join covers cof base (join covers cof edge following)) :=
    ⟨reassociate.value, reassociate.carries, reassociate.left, reassociate.right, reassociate.leftRows, reassociate.rightRows⟩
  refine ⟨common, ?_, ?_⟩
  · have compare : WholeHom covers cof a.rows finish.rows
        (attachRoof covers cof (join covers cof base (edgeRoof covers cof direction (composeEdge covers cof direction first next))) suffix) common :=
      SpanMap.asRefinement covers cof (attachMap covers cof expand (Strip.identity covers cof suffix))
    exact (Walk.realize_append covers cof (.snoc prior direction (composeEdge covers cof direction first next)) suffix).symm ▸ compare
  · have compare : WholeHom covers cof a.rows finish.rows
        (attachRoof covers cof (join covers cof (join covers cof base edge) following) suffix) common :=
      SpanMap.asRefinement covers cof (attachMap covers cof longMap (Strip.identity covers cof suffix))
    exact (Walk.realize_append covers cof (.snoc (.snoc prior direction first) direction next) suffix).symm ▸ compare

noncomputable def mergePath :
    Nerve.EdgePath (wholeCategory covers cof a.rows finish.rows sortEq)
      (Walk.realize covers cof (shortWalk covers cof prior direction first next suffix))
      (Walk.realize covers cof (longWalk covers cof prior direction first next suffix)) :=
  let comparison := compareMerged covers cof prior direction first next suffix
  .thenPath (.edge comparison.short) (.backward comparison.long)

end EditInContext

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.ZigzagRoofs
