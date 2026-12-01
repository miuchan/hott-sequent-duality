import CubicalSignatureAdaptiveRoofRowImage

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.ZigzagRoofs

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RoofLocalization (Model Strict)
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

section Spans

variable {a b c a' b' c' : Objects}

noncomputable def unitRoof (a : Objects) : Roof(a,a) :=
  ⟨_, Roof.identity a.full cof⟩

noncomputable def join (first : Roof(a,b)) (next : Roof(b,c)) : Roof(a,c) :=
  composeRoofs covers b.full.1.functional first next

/-- A map of spans can change both endpoint models. Its two
    squares commute on the actual row functions as well as carriers. -/
structure SpanMap (left : Strict covers a a') (right : Strict covers b b')
    (first : Roof(a,b)) (next : Roof(a',b')) where
  value : DiagramMap first.1.carrier next.1.carrier
  carries : DemandInterpretation.Map first.2.rows next.2.rows value
  leftMap : composeMap value next.1.left = composeMap first.1.left left.carrier
  rightMap : composeMap value next.1.right = composeMap first.1.right right.carrier
  leftRows : ∀ op row, next.2.left.row (op := op) (carries.row (op := op) row) =
    left.rows.row (op := op) (first.2.left.row row)
  rightRows : ∀ op row, next.2.right.row (op := op) (carries.row (op := op) row) =
    right.rows.row (op := op) (first.2.right.row row)

namespace SpanMap

variable {left : Strict covers a a'} {right : Strict covers b b'} {first : Roof(a,b)} {next : Roof(a',b')}

def identity (roof : Roof(a,b)) :
    SpanMap covers cof (Strict.identity covers a) (Strict.identity covers b) roof roof :=
  ⟨CoverModels.identity roof.1.carrier, ⟨id, fun _ _ => rfl, fun _ => rfl⟩,
    rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

noncomputable def unitMap (arrow : Strict covers a a') :
    SpanMap covers cof arrow arrow (unitRoof covers cof a) (unitRoof covers cof a') :=
  ⟨arrow.carrier, arrow.rows, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ext {f g : SpanMap covers cof left right first next} (value : f.value = g.value)
    (rows : ∀ op entry, f.carries.row (op := op) entry = g.carries.row (op := op) entry) : f = g := by
  cases f with
  | mk f carriesF leftF rightF leftRowsF rightRowsF =>
    cases g with
    | mk g carriesG leftG rightG leftRowsG rightRowsG =>
      change f = g at value
      subst g
      cases carriesF with
      | mk read inputs outputs =>
        cases carriesG with
        | mk next nextInputs nextOutputs =>
          have same : @read = @next := funext fun op => funext (rows op)
          cases same
          rfl

def asRefinement {first last : Roof(a,b)}
    (change : SpanMap covers cof (Strict.identity covers a) (Strict.identity covers b) first last) :
    Refinement covers first.2 last.2 :=
  ⟨change.value, change.carries, change.leftMap, change.rightMap, change.leftRows, change.rightRows⟩

noncomputable def vertical {a'' b'' : Objects}
    {outerLeft : Strict covers a' a''} {outerRight : Strict covers b' b''} {last : Roof(a'',b'')}
    (before : SpanMap covers cof left right first next)
    (after : SpanMap covers cof outerLeft outerRight next last) :
    SpanMap covers cof (Strict.compose covers left outerLeft) (Strict.compose covers right outerRight) first last where
  value := composeMap before.value after.value
  carries := composeRows before.carries after.carries
  leftMap := (congrArg (composeMap before.value) after.leftMap).trans
    (congrArg (fun carrier => composeMap carrier outerLeft.carrier) before.leftMap)
  rightMap := (congrArg (composeMap before.value) after.rightMap).trans
    (congrArg (fun carrier => composeMap carrier outerRight.carrier) before.rightMap)
  leftRows op row := (after.leftRows op (before.carries.row row)).trans (congrArg outerLeft.rows.row (before.leftRows op row))
  rightRows op row := (after.rightRows op (before.carries.row row)).trans (congrArg outerRight.rows.row (before.rightRows op row))

end SpanMap

section Horizontal

variable {left : Strict covers a a'} {mid : Strict covers b b'} {right : Strict covers c c'}
  {first : Roof(a,b)} {next : Roof(b,c)} {first' : Roof(a',b')} {next' : Roof(b',c')}
  (across : SpanMap covers cof left mid first first') (along : SpanMap covers cof mid right next next')

set_option hygiene false in
local notation "FirstProjection" => DiagramPullback.left first.1.right next.1.left
set_option hygiene false in
local notation "NextProjection" => DiagramPullback.right first.1.right next.1.left

private theorem middle_square :
    composeMap (composeMap FirstProjection across.value) first'.1.right =
      composeMap (composeMap NextProjection along.value) next'.1.left := by
  apply DiagramMap.ext_components
  intro i d point
  exact (congrArg (fun map : DiagramMap first.1.carrier b'.carrier => (map.component i).apply point.val.1)
    across.rightMap).trans
      ((congrArg (mid.carrier.component i).apply point.property.symm).trans
        (congrArg (fun map : DiagramMap next.1.carrier b'.carrier => (map.component i).apply point.val.2)
          along.leftMap).symm)

/-- Actual pullback lifting in a rectangle of spans, with a
    potentially changing middle boundary. -/
noncomputable def SpanMap.horizontal :
    SpanMap covers cof left right (join covers cof first next) (join covers cof first' next') where
  value := DiagramPullback.lift first'.1.right next'.1.left (composeMap FirstProjection across.value)
    (composeMap NextProjection along.value) (middle_square covers cof across along)
  carries := DemandInterpretation.Pullback.liftRows first'.2.right next'.2.left b'.full.1.functional
    (composeRows (DemandInterpretation.Pullback.leftRows first.2.right next.2.left b.full.1.functional) across.carries)
    (composeRows (DemandInterpretation.Pullback.rightRows first.2.right next.2.left b.full.1.functional) along.carries)
    (middle_square covers cof across along)
  leftMap := DiagramMap.ext_components fun i _ point => congrArg
    (fun map : DiagramMap first.1.carrier a'.carrier => (map.component i).apply point.val.1) across.leftMap
  rightMap := DiagramMap.ext_components fun i _ point => congrArg
    (fun map : DiagramMap next.1.carrier c'.carrier => (map.component i).apply point.val.2) along.rightMap
  leftRows op row := across.leftRows op row.left
  rightRows op row := along.rightRows op row.right

end Horizontal
theorem SpanMap.horizontal_identity (first : Roof(a,b)) (next : Roof(b,c)) :
    SpanMap.horizontal covers cof (SpanMap.identity covers cof first) (SpanMap.identity covers cof next) =
      SpanMap.identity covers cof (join covers cof first next) := by
  apply SpanMap.ext covers cof
  · exact DiagramMap.ext_components fun _ _ _ => Subtype.ext (Prod.ext rfl rfl)
  · intro op row
    cases row
    rfl

section VerticalHorizontal

variable {a'' b'' c'' : Objects}
  {l : Strict covers a a'} {m : Strict covers b b'} {r : Strict covers c c'}
  {l' : Strict covers a' a''} {m' : Strict covers b' b''} {r' : Strict covers c' c''}
  {first : Roof(a,b)} {next : Roof(b,c)}
  {first' : Roof(a',b')} {next' : Roof(b',c')}
  {first'' : Roof(a'',b'')} {next'' : Roof(b'',c'')}

theorem SpanMap.horizontal_vertical
    (a : SpanMap covers cof l m first first') (b : SpanMap covers cof m r next next')
    (c : SpanMap covers cof l' m' first' first'') (d : SpanMap covers cof m' r' next' next'') :
    SpanMap.horizontal covers cof (a.vertical covers cof c) (b.vertical covers cof d) =
      (SpanMap.horizontal covers cof a b).vertical covers cof (SpanMap.horizontal covers cof c d) := by
  apply SpanMap.ext covers cof
  · exact DiagramMap.ext_components fun _ _ _ => Subtype.ext (Prod.ext rfl rfl)
  · intro op row
    rfl

end VerticalHorizontal

end Spans

inductive Direction where
  | forward
  | backward

def Edge (start finish : Objects) : Direction → Type m
  | .forward => Strict covers start finish
  | .backward => (arrow : Strict covers finish start) × LeftLeg cof arrow.carrier

noncomputable def edgeRoof {start finish : Objects} :
    (direction : Direction) → Edge covers cof start finish direction → Roof(start,finish)
  | .forward, arrow => graphRoof (cof := cof) covers arrow.rows start.full
  | .backward, ⟨arrow, lifting⟩ => reversedGraphRoof covers arrow.rows finish.full lifting

def EdgeSquare {start finish start' finish' : Objects}
    (left : Strict covers start start') (right : Strict covers finish finish') :
    (direction : Direction) → Edge covers cof start finish direction → Edge covers cof start' finish' direction → Prop
  | .forward, top, bottom => Strict.compose covers top right = Strict.compose covers left bottom
  | .backward, top, bottom => Strict.compose covers top.1 left = Strict.compose covers right bottom.1

private theorem strict_rows_eq {a b : Objects} {first next : Strict covers a b} (same : first = next)
    (op : header.signature.Operation) (row : a.rows.Row op) :
    first.rows.row (op := op) row = next.rows.row (op := op) row :=
  congrArg (fun map => map.rows.row (op := op) row) same

noncomputable def edgeMap {start finish start' finish' : Objects}
    (left : Strict covers start start') (right : Strict covers finish finish') :
    (direction : Direction) → (top : Edge covers cof start finish direction) →
      (bottom : Edge covers cof start' finish' direction) →
      EdgeSquare covers cof left right direction top bottom →
      SpanMap covers cof left right (edgeRoof covers cof direction top) (edgeRoof covers cof direction bottom)
  | .forward, _top, _bottom, square =>
    ⟨left.carrier, left.rows, rfl, congrArg Strict.carrier square.symm,
      fun _ _ => rfl, strict_rows_eq covers square.symm⟩
  | .backward, ⟨_top, _⟩, ⟨_bottom, _⟩, square =>
    ⟨right.carrier, right.rows, congrArg Strict.carrier square.symm, rfl,
      strict_rows_eq covers square.symm, fun _ _ => rfl⟩


theorem edgeSquare_identity {start finish : Objects} (direction : Direction)
    (edge : Edge covers cof start finish direction) :
    EdgeSquare covers cof (Strict.identity covers start) (Strict.identity covers finish) direction edge edge := by
  cases direction <;> rfl

theorem edgeMap_identity {start finish : Objects} (direction : Direction)
    (edge : Edge covers cof start finish direction) :
    edgeMap covers cof (Strict.identity covers start) (Strict.identity covers finish) direction edge edge
      (edgeSquare_identity covers cof direction edge) =
      SpanMap.identity covers cof (edgeRoof covers cof direction edge) := by
  cases direction with
  | forward => rfl
  | backward =>
    cases edge
    rfl

section EdgeVertical

variable {start finish start' finish' start'' finish'' : Objects}
  {left : Strict covers start start'} {right : Strict covers finish finish'}
  {left' : Strict covers start' start''} {right' : Strict covers finish' finish''}
  {direction : Direction} {top : Edge covers cof start finish direction}
  {middle : Edge covers cof start' finish' direction} {bottom : Edge covers cof start'' finish'' direction}
  (above : EdgeSquare covers cof left right direction top middle)
  (below : EdgeSquare covers cof left' right' direction middle bottom)

include above below in
theorem edgeSquare_vertical :
    EdgeSquare covers cof (Strict.compose covers left left') (Strict.compose covers right right') direction top bottom := by
  cases direction with
  | forward =>
    exact (congrArg (fun arrow => Strict.compose covers arrow right') above).trans
      (congrArg (Strict.compose covers left) below)
  | backward =>
    exact (congrArg (fun arrow => Strict.compose covers arrow left') above).trans
      (congrArg (Strict.compose covers right) below)

theorem edgeMap_vertical :
    edgeMap covers cof (Strict.compose covers left left') (Strict.compose covers right right') direction top bottom
      (edgeSquare_vertical covers cof above below) =
    (edgeMap covers cof left right direction top middle above).vertical covers cof
      (edgeMap covers cof left' right' direction middle bottom below) := by
  cases direction with
  | forward => rfl
  | backward =>
    cases top
    cases middle
    cases bottom
    rfl

end EdgeVertical

/-- Finite typed zigzags, with the direction profile carried in
    reverse order for structural recursion by adjoining a last edge. -/
inductive Walk (start : Objects) : Objects → List Direction → Type (m+1) where
  | nil : Walk start start []
  | snoc {earlier finish : Objects} {shape : List Direction} (prior : Walk start earlier shape)
      (direction : Direction) (last : Edge covers cof earlier finish direction) : Walk start finish (direction :: shape)

namespace Walk

variable {start : Objects}

noncomputable def realize : {finish : Objects} → {shape : List Direction} →
    Walk covers cof start finish shape → Roof(start,finish)
  | _, _, .nil => unitRoof covers cof start
  | _, _, .snoc prior direction last => join covers cof (realize prior) (edgeRoof covers cof direction last)

end Walk

/-- A full rectangle includes every intermediate strict vertical
    map and both actual row and carrier equalities at each edge. -/
inductive Strip {start start' : Objects} (left : Strict covers start start') :
    {finish finish' : Objects} → {shape : List Direction} →
    Walk covers cof start finish shape → Walk covers cof start' finish' shape →
    Strict covers finish finish' → Type (m+1) where
  | nil : Strip left .nil .nil left
  | snoc {earlier earlier' finish finish' : Objects} {shape : List Direction}
      {top : Walk covers cof start earlier shape} {bottom : Walk covers cof start' earlier' shape}
      {middle : Strict covers earlier earlier'} {right : Strict covers finish finish'}
      (prior : Strip left top bottom middle) {direction : Direction}
      {edge : Edge covers cof earlier finish direction} {edge' : Edge covers cof earlier' finish' direction}
      (square : EdgeSquare covers cof middle right direction edge edge') :
        Strip left (.snoc top direction edge) (.snoc bottom direction edge') right

namespace Strip

variable {start start' : Objects} {left : Strict covers start start'}

/-- Fold the whole rectangle into one strict map of pullback spans. -/
noncomputable def realize :
    {finish finish' : Objects} → {shape : List Direction} →
    {top : Walk covers cof start finish shape} → {bottom : Walk covers cof start' finish' shape} →
    {right : Strict covers finish finish'} →
    Strip covers cof left top bottom right →
    SpanMap covers cof left right (Walk.realize covers cof top) (Walk.realize covers cof bottom)
  | _, _, _, _, _, _, .nil => SpanMap.unitMap covers cof left
  | _, _, _, _, _, _, .snoc prior square =>
    SpanMap.horizontal covers cof (realize prior) (edgeMap covers cof _ _ _ _ _ square)

noncomputable def identity {start : Objects} :
    {finish : Objects} → {shape : List Direction} → (walk : Walk covers cof start finish shape) →
      Strip covers cof (Strict.identity covers start) walk walk (Strict.identity covers finish)
  | _, _, .nil => .nil
  | _, _, .snoc prior direction edge => .snoc (identity prior) (edgeSquare_identity covers cof direction edge)

theorem realize_identity {start finish : Objects} {shape : List Direction} (walk : Walk covers cof start finish shape) :
    realize covers cof (identity covers cof walk) = SpanMap.identity covers cof (Walk.realize covers cof walk) := by
  induction walk with
  | nil => rfl
  | snoc prior direction edge ih =>
    change SpanMap.horizontal covers cof (realize covers cof (identity covers cof prior))
      (edgeMap covers cof _ _ direction edge edge (edgeSquare_identity covers cof direction edge)) = _
    exact (congrArg (fun previous => SpanMap.horizontal covers cof previous
      (edgeMap covers cof _ _ direction edge edge (edgeSquare_identity covers cof direction edge))) ih).trans
      ((congrArg (SpanMap.horizontal covers cof (SpanMap.identity covers cof (Walk.realize covers cof prior)))
        (edgeMap_identity covers cof direction edge)).trans
          (SpanMap.horizontal_identity covers cof (Walk.realize covers cof prior) (edgeRoof covers cof direction edge)))

section Vertical

variable {start'' : Objects} {left' : Strict covers start' start''}

noncomputable def vertical :
    {finish finish' finish'' : Objects} → {shape : List Direction} →
    {top : Walk covers cof start finish shape} → {middle : Walk covers cof start' finish' shape} →
    {bottom : Walk covers cof start'' finish'' shape} →
    {right : Strict covers finish finish'} → {right' : Strict covers finish' finish''} →
    Strip covers cof left top middle right → Strip covers cof left' middle bottom right' →
    Strip covers cof (Strict.compose covers left left') top bottom (Strict.compose covers right right')
  | _, _, _, _, _, _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, _, _, _, _, _, .snoc prior above, .snoc next below =>
    .snoc (vertical prior next) (edgeSquare_vertical covers cof above below)

theorem realize_vertical {finish finish' finish'' : Objects} {shape : List Direction}
    {top : Walk covers cof start finish shape} {middle : Walk covers cof start' finish' shape}
    {bottom : Walk covers cof start'' finish'' shape}
    {right : Strict covers finish finish'} {right' : Strict covers finish' finish''}
    (above : Strip covers cof left top middle right) (below : Strip covers cof left' middle bottom right') :
    realize covers cof (vertical covers cof above below) =
      (realize covers cof above).vertical covers cof (realize covers cof below) := by
  induction above generalizing finish'' with
  | nil =>
    cases below
    rfl
  | snoc prior above ih =>
    cases below with
    | snoc next below =>
      simp only [vertical, realize]
      rw [ih next, edgeMap_vertical]
      exact SpanMap.horizontal_vertical covers cof _ _ _ _

end Vertical

variable {finish : Objects} {shape : List Direction} {top bottom : Walk covers cof start finish shape}

noncomputable def refineRoof (rectangle : Strip covers cof (Strict.identity covers start) top bottom
    (Strict.identity covers finish)) : Refinement covers (Walk.realize covers cof top).2 (Walk.realize covers cof bottom).2 :=
  SpanMap.asRefinement covers cof (realize covers cof rectangle)

noncomputable def refineImage (rectangle : Strip covers cof (Strict.identity covers start) top bottom
    (Strict.identity covers finish)) :
    WholeHom covers cof start.rows finish.rows
      (rowImage covers cof start.rows finish.rows (Walk.realize covers cof top))
      (rowImage covers cof start.rows finish.rows (Walk.realize covers cof bottom)) :=
  imageMap covers cof start.rows finish.rows (refineRoof covers cof rectangle)

/-- The strict comparison of the canonical roofs also commutes with
    the literal decorated row-image projection at both ends. -/
theorem refine_image_project (rectangle : Strip covers cof (Strict.identity covers start) top bottom
    (Strict.identity covers finish)) :
    WholeHom.comp covers (refineRoof covers cof rectangle)
      (projectImage covers cof start.rows finish.rows (Walk.realize covers cof bottom)) =
      WholeHom.comp covers (projectImage covers cof start.rows finish.rows (Walk.realize covers cof top))
        (refineImage covers cof rectangle) :=
  project_natural covers cof start.rows finish.rows (refineRoof covers cof rectangle)

end Strip

section Simplices

variable (start finish : Objects) (shape : List Direction)

set_option hygiene false in
local notation "WalkType" => Walk covers cof start finish shape
set_option hygiene false in
local notation "StrictStrip(" first "," next ")" =>
  Strip covers cof (Strict.identity covers start) first next (Strict.identity covers finish)
set_option hygiene false in
local notation "RoofCat" => wholeCategory covers cof start.rows finish.rows sortEq

/-- An ordinal family of finite zigzags uses actual rectangular
    comparisons, with identity exterior vertical maps. -/
structure WalkSimplex (n : Nat) where
  walk : Fin (n+1) → WalkType
  edge : ∀ {i j}, i ≤ j → StrictStrip(walk i, walk j)
  edge_id : ∀ i, edge (Nat.le_refl i.val) = Strip.identity covers cof (walk i)
  edge_comp : ∀ {i j k} (first : i ≤ j) (next : j ≤ k), edge (Nat.le_trans first next) =
    Strip.vertical covers cof (edge first) (edge next)

namespace WalkSimplex

variable {n : Nat} (simplex : WalkSimplex covers cof start finish shape n)

noncomputable def pull {d : Nat} (raise : Nerve.OrdinalMap d n) : WalkSimplex covers cof start finish shape d where
  walk i := simplex.walk (raise.value i)
  edge move := simplex.edge (raise.mono move)
  edge_id i := simplex.edge_id (raise.value i)
  edge_comp first next := simplex.edge_comp (raise.mono first) (raise.mono next)

/-- Fold an entire simplex of finite rectangles to its actual strict
    refinement simplex, with every long edge preserving both row maps. -/
noncomputable def realize : Nerve.Simplex (RoofCat) n where
  obj i := Walk.realize covers cof (simplex.walk i)
  map move := Strip.refineRoof covers cof (simplex.edge move.down)
  map_id i :=
    (congrArg (Strip.refineRoof covers cof) (simplex.edge_id i)).trans
      (congrArg (SpanMap.asRefinement covers cof) (Strip.realize_identity covers cof (simplex.walk i)))
  map_comp first next :=
    (congrArg (Strip.refineRoof covers cof) (simplex.edge_comp first.down next.down)).trans
      (congrArg (SpanMap.asRefinement covers cof)
        (Strip.realize_vertical covers cof (simplex.edge first.down) (simplex.edge next.down)))

noncomputable def realizeImage : Nerve.Simplex (RoofCat) n :=
  Nerve.map (normalize covers cof start.rows finish.rows) (realize covers cof start finish shape simplex)

theorem realize_pull {d : Nat} (raise : Nerve.OrdinalMap d n) :
    realize covers cof start finish shape (simplex.pull covers cof start finish shape raise) =
      Nerve.restrict (realize covers cof start finish shape simplex) raise :=
  rfl

theorem realizeImage_pull {d : Nat} (raise : Nerve.OrdinalMap d n) :
    realizeImage covers cof start finish shape (simplex.pull covers cof start finish shape raise) =
      Nerve.restrict (realizeImage covers cof start finish shape simplex) raise :=
  rfl

end WalkSimplex

end Simplices

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.ZigzagRoofs
