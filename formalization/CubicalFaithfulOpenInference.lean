import CubicalFaithfulOpenQuotient

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open BoundSides (CubeSub Dimension Profile profileDimension)
open ComposedKanInference (Family Term Rows)
open ComposedKanInference.NestedSystems
open ComposedKanInference.NestedSystems.OpenPrograms
open ComposedKanInference.LocalSystems (Branch System)
open ComposedKanInference.RecursiveMasks (lower writtenRows chartTerms inferAt)
open ComposedKanInference.MaskedWalls (Side)
open GeneratedGuard (clampClause)

variable {original : Family} {d e : Nat}

private def quoteSide (side : Side original d) : Side (family original) d :=
  ⟨side.guard, quoteTerm side.line⟩

private theorem quote_written (sides : List (Side original d)) :
    writtenRows (sides.map quoteSide) = quoteTerms (writtenRows sides) := by
  induction sides with
  | nil => rfl
  | cons side tail ih => simp only [List.map_cons, writtenRows, quoteTerms, quoteSide, ih]

mutual

theorem quote_lower : {original : Family} → {d e : Nat} → (result : Term original d) → (sub : CubeSub d e) →
    lower (quoteTerm result) sub = quoteTerm (lower result sub)
  | _, _, _, .known _, _ | _, _, _, .given _, _ => rfl
  | _, _, _, .unary _ child, sub => by simp only [quoteTerm, lower, quote_lower child sub]
  | _, _, _, .binary _ left right, sub => by simp only [quoteTerm, lower, quote_lower left sub, quote_lower right sub]
  | _, _, _, .compose _ cap rows, sub => by
    simp only [quoteTerm, lower, quote_lower cap sub, quote_charts rows sub, quote_written]
    rfl

theorem quote_charts : {original : Family} → {d e : Nat} → (rows : Rows original d) → (sub : CubeSub d e) →
    chartTerms (quoteTerms rows) sub = (chartTerms rows sub).map quoteSide
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons guard line rest, sub => by
    simp only [quoteTerms, chartTerms, List.map_append, List.map_map, quote_charts rest sub]
    congr 1
    apply List.map_inj_left.mpr
    intro chart _
    change (⟨profileDimension chart, lower (quoteTerm line) (sub.thenDo (clampClause chart)).lift⟩ :
      Side _ _) = ⟨profileDimension chart, quoteTerm (lower line (sub.thenDo (clampClause chart)).lift)⟩
    rw [quote_lower line _]

end

theorem quote_masked_infer (term : Term original d) (sub : CubeSub d e) :
    inferAt (quoteTerm term) sub = (inferAt term sub).map (quote original.codes.language) := by
  unfold inferAt
  rw [quote_lower term sub, quoteTerm_infer]

private def quoteBranch (branch : Branch original d) : Branch (family original) d :=
  ⟨branch.guard, quoteTerm branch.body⟩

private def quoteSystem (system : System original d) : System (family original) d :=
  ⟨quote original.context system.base, system.branches.map quoteBranch⟩

private theorem quote_branch_over (branch : Branch original d) (base : original.context.Code d) (sub : CubeSub d e) :
    (quoteBranch branch).Over (quote original.context base) sub ↔ branch.Over base sub := by
  constructor
  · rintro ⟨code, found, over⟩
    change inferAt (quoteTerm branch.body) sub = some code at found
    rw [quote_masked_infer] at found
    obtain ⟨before, prior, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨before, prior, over⟩
  · rintro ⟨code, found, over⟩
    refine ⟨quote original.codes.language code, ?_, over⟩
    change inferAt (quoteTerm branch.body) sub = _
    rw [quote_masked_infer, found]
    rfl

private theorem quote_system_valid (system : System original d) :
    (quoteSystem system).Valid ↔ system.Valid := by
  constructor
  · intro checked
    constructor
    · intro b member e sub active
      exact (quote_branch_over b system.base sub).mp
        (checked.over (quoteBranch b) (List.mem_map.mpr ⟨b, member, rfl⟩) sub active)
    · intro l inL r inR e sub onL onR
      obtain ⟨a, b, foundA, foundB, equal⟩ :=
        checked.overlap (quoteBranch l) (List.mem_map.mpr ⟨l, inL, rfl⟩)
          (quoteBranch r) (List.mem_map.mpr ⟨r, inR, rfl⟩) sub onL onR
      change inferAt (quoteTerm l.body) sub = some a at foundA
      change inferAt (quoteTerm r.body) sub = some b at foundB
      rw [quote_masked_infer] at foundA foundB
      obtain ⟨oldA, readA, rfl⟩ := Option.map_eq_some_iff.mp foundA
      obtain ⟨oldB, readB, rfl⟩ := Option.map_eq_some_iff.mp foundB
      exact ⟨oldA, oldB, readA, readB, equal⟩
  · intro checked
    constructor
    · intro row listed e sub active
      obtain ⟨b, member, rfl⟩ := List.mem_map.mp listed
      exact (quote_branch_over b system.base sub).mpr (checked.over b member sub active)
    · intro left inLeft right inRight e sub onL onR
      obtain ⟨l, inL, rfl⟩ := List.mem_map.mp inLeft
      obtain ⟨r, inR, rfl⟩ := List.mem_map.mp inRight
      obtain ⟨a, b, first, next, equal⟩ := checked.overlap l inL r inR sub onL onR
      exact ⟨quote original.codes.language a, quote original.codes.language b,
        (quote_masked_infer l.body sub).trans (congrArg (Option.map (quote original.codes.language)) first),
        (quote_masked_infer r.body sub).trans (congrArg (Option.map (quote original.codes.language)) next), equal⟩

private theorem quote_system_check (system : System original d) :
    (quoteSystem system).check = system.check := by
  apply Bool.eq_iff_iff.mpr
  rw [System.check_iff, System.check_iff, quote_system_valid]

private def quoteChecked (result : CheckedTerm original d) : CheckedTerm (family original) d :=
  ⟨quoteTerm result.program, quote original.codes.language result.code,
    (quoteTerm_infer result.program).trans (congrArg (Option.map (quote original.codes.language)) result.accepted)⟩

private theorem certify_none (term : Term original d) (missing : term.inferCode = none) :
    certify term = none := by
  unfold certify
  split
  · rfl
  · rename_i value found
    rw [missing] at found
    cases found

private theorem quote_certify (term : Term original d) :
    certify (quoteTerm term) = (certify term).map quoteChecked := by
  cases accepted : term.inferCode with
  | none =>
    have rejected : (quoteTerm term).inferCode = none := (quoteTerm_infer term).trans
      (congrArg (Option.map (quote original.codes.language)) accepted)
    rw [certify_none _ accepted, certify_none _ rejected]
    rfl
  | some code =>
    rw [certify_code accepted, certify_code ((quoteTerm_infer term).trans
      (congrArg (Option.map (quote original.codes.language)) accepted))]
    rfl

private def quotePointRow (row : PointRow original d) : PointRow (family original) d :=
  ⟨row.guard, quoteChecked row.result⟩

private theorem quoted_codeSystem (base : original.context.Code d) (rows : List (PointRow original d)) :
    codeSystem (quote original.context base) (rows.map quotePointRow) =
      quoteSystem (codeSystem base rows) := by
  simp only [codeSystem, quoteSystem, List.map_map]
  rfl

private def full (row : PointRow original d) : Bool :=
  (.face row.guard : GeneratedGuard d).check CubeSub.identity

private theorem quote_find_full (rows : List (PointRow original d)) :
    (rows.map quotePointRow).find? full = (rows.find? full).map quotePointRow := by
  induction rows with
  | nil => rfl
  | cons first tail ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    have same : full (quotePointRow first) = full first := rfl
    rw [same, ih]
    cases full first <;> rfl

private theorem quote_finish (base : original.context.Code d) (rows : List (PointRow original d)) :
    finishSystem (quote original.context base) (rows.map quotePointRow) =
      (finishSystem base rows).map quoteChecked := by
  change (if (codeSystem (quote original.context base) (rows.map quotePointRow)).check then
    ((rows.map quotePointRow).find? full).map PointRow.result else none) =
    (if (codeSystem base rows).check then (rows.find? full).map PointRow.result else none).map quoteChecked
  rw [quoted_codeSystem, quote_system_check, quote_find_full]
  cases (codeSystem base rows).check <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none,
    Option.map_map] <;> rfl

private theorem quote_table (face : Dimension d) (oldRead : Profile d → Option A)
    (newRead : Profile d → Option B) (convert : A → B)
    (agrees : ∀ chart, newRead chart = (oldRead chart).map convert) :
    atCharts face newRead = (atCharts face oldRead).map
      (List.map (fun item => (item.1, convert item.2))) := by
  unfold atCharts
  induction FaceCharts.canonical face with
  | nil => rfl
  | cons first rest ih =>
    rw [List.mapM_cons, List.mapM_cons, agrees first, ih]
    cases oldRead first <;>
      cases rest.mapM (fun chart => (oldRead chart).map (fun value => (chart, value))) <;> rfl

private theorem quote_fold (charts : List (Profile d × CheckedTerm original (d+1))) (tail : Rows original d) :
    ((charts.map (fun item => (item.1, quoteChecked item.2))).foldr lineOfChart (quoteTerms tail)) =
      quoteTerms (charts.foldr lineOfChart tail) := by
  induction charts with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.map_cons, List.foldr_cons, lineOfChart, quoteTerms, ih]
    rfl

mutual

/-- Quotation preserves complete checking, the selected point-system
row, and the code of the checked conclusion at every signed probe. -/
theorem quote_elaborate : {original : Family} → {d e : Nat} →
    (expression : Expr original d) → (sub : CubeSub d e) →
    (quoteExpr expression).elaborate sub = (expression.elaborate sub).map quoteChecked
  | _, _, _, .ordinary term, sub => by
    simp only [quoteExpr, Expr.elaborate, quote_lower term sub, quote_certify]
  | _, _, _, .unary rule child, sub => by
    simp only [quoteExpr, Expr.elaborate, quote_elaborate child sub]
    cases child.elaborate sub with
    | none => rfl
    | some found => exact quote_certify (.unary rule found.program)
  | _, _, _, .binary rule left right, sub => by
    simp only [quoteExpr, Expr.elaborate, quote_elaborate left sub, quote_elaborate right sub]
    cases left.elaborate sub with
    | none => rfl
    | some first =>
      cases right.elaborate sub with
      | none => rfl
      | some next => exact quote_certify (.binary rule first.program next.program)
  | original, _, _, .compose base cap sides, sub => by
    simp only [quoteExpr, Expr.elaborate, quote_elaborate cap sub, quote_lines_elaborate sides sub]
    cases cap.elaborate sub with
    | none => rfl
    | some found =>
      cases sides.elaborate sub with
      | none => rfl
      | some wall => exact quote_certify (.compose (original.context.rename base sub.lift) found.program wall)
  | original, _, _, .system base points, sub => by
    simp only [quoteExpr, Expr.elaborate, quote_points_elaborate points sub]
    cases points.elaborate sub with
    | none => rfl
    | some rows => exact quote_finish (original.context.rename base sub) rows

theorem quote_lines_elaborate : {original : Family} → {d e : Nat} →
    (sides : Lines original d) → (sub : CubeSub d e) →
    (quoteLines sides).elaborate sub = (sides.elaborate sub).map quoteTerms
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons guard line rest, sub => by
    have table := quote_table (guard.subst sub)
      (fun chart => line.elaborate (sub.thenDo (clampClause chart)).lift)
      (fun chart => (quoteExpr line).elaborate (sub.thenDo (clampClause chart)).lift)
      quoteChecked (fun chart => quote_elaborate line (sub.thenDo (clampClause chart)).lift)
    simp only [quoteLines, Lines.elaborate, table, quote_lines_elaborate rest sub]
    cases atCharts (guard.subst sub) (fun chart => line.elaborate (sub.thenDo (clampClause chart)).lift) with
    | none => rfl
    | some front =>
      cases rest.elaborate sub with
      | none => rfl
      | some tail => exact congrArg some (quote_fold front tail)

theorem quote_points_elaborate : {original : Family} → {d e : Nat} →
    (points : Points original d) → (sub : CubeSub d e) →
    (quotePoints points).elaborate sub = (points.elaborate sub).map (List.map quotePointRow)
  | _, _, _, .nil, _ => rfl
  | original, _, _, .cons guard point rest, sub => by
    have table := quote_table (guard.subst sub)
      (fun chart => point.elaborate (sub.thenDo (clampClause chart)))
      (fun chart => (quoteExpr point).elaborate (sub.thenDo (clampClause chart)))
      quoteChecked (fun chart => quote_elaborate point (sub.thenDo (clampClause chart)))
    simp only [quotePoints, Points.elaborate, table, quote_points_elaborate rest sub]
    cases atCharts (guard.subst sub) (fun chart => point.elaborate (sub.thenDo (clampClause chart))) with
    | none => rfl
    | some front =>
      cases rest.elaborate sub with
      | none => rfl
      | some tail =>
        change some (((front.map (fun pair => (pair.1, quoteChecked pair.2))).map pointOfChart) ++
          tail.map quotePointRow) = some ((front.map pointOfChart ++ tail).map quotePointRow)
        simp only [List.map_append, List.map_map]
        rfl

end

theorem quote_expr_infer (expression : Expr original d) (sub : CubeSub d e) :
    (quoteExpr expression).inferAt sub = (expression.inferAt sub).map (quote original.codes.language) := by
  simp only [Expr.inferAt, quote_elaborate, Option.map_map]
  rfl

mutual

theorem quoteExpr_reindex : {original : Family} → {d e : Nat} →
    (expression : Expr original d) → (sub : CubeSub d e) →
    quoteExpr (expression.reindex sub) = (quoteExpr expression).reindex sub
  | _, _, _, .ordinary term, sub => congrArg Expr.ordinary (quoteTerm_reindex term sub).symm
  | _, _, _, .unary _ child, sub => by simp only [quoteExpr, Expr.reindex, quoteExpr_reindex child sub]
  | _, _, _, .binary _ left right, sub => by
    simp only [quoteExpr, Expr.reindex, quoteExpr_reindex left sub, quoteExpr_reindex right sub]
  | _, _, _, .compose _ cap sides, sub => by
    simp only [quoteExpr, Expr.reindex, quoteExpr_reindex cap sub, quoteLines_reindex sides sub]
    rfl
  | _, _, _, .system _ points, sub => by
    simp only [quoteExpr, Expr.reindex, quotePoints_reindex points sub]
    rfl

theorem quoteLines_reindex : {original : Family} → {d e : Nat} →
    (lines : Lines original d) → (sub : CubeSub d e) →
    quoteLines (lines.reindex sub) = (quoteLines lines).reindex sub
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ line tail, sub => by
    simp only [quoteLines, Lines.reindex, quoteExpr_reindex line sub.lift, quoteLines_reindex tail sub]

theorem quotePoints_reindex : {original : Family} → {d e : Nat} →
    (points : Points original d) → (sub : CubeSub d e) →
    quotePoints (points.reindex sub) = (quotePoints points).reindex sub
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ point tail, sub => by
    simp only [quotePoints, Points.reindex, quoteExpr_reindex point sub, quotePoints_reindex tail sub]

end

def quoteEnvironment : (context : List Family) → Environment context d →
    {image : Family} → Variable (context.map family) image → Expr image d
  | [], _, _, name => nomatch name
  | head :: rest, env, _, name => by
    cases name with
    | here => exact quoteExpr (env .here)
    | there previous =>
      exact quoteEnvironment rest (fun {_} slot => env (.there slot)) previous

theorem quoteEnvironment_at : {context : List Family} → {original : Family} →
    (name : Variable context original) → (env : Environment context d) →
    quoteEnvironment context env (quoteVariable name) = quoteExpr (env name)
  | _, _, .here, _ => rfl
  | _, _, .there name, env => quoteEnvironment_at name (fun {_} slot => env (.there slot))

private theorem quoteEnvironment_extend {context : List Family} (env : Environment context d)
    (head : Expr original d) :
    (quoteEnvironment (original :: context) (env.extend head) :
      Environment ((original :: context).map family) d) =
      (Environment.extend (quoteEnvironment context env) (quoteExpr head) :
      Environment ((original :: context).map family) d) := by
  funext _ name
  cases name <;> rfl

private theorem quoteEnvironment_reindex (context : List Family) (env : Environment context d)
    (sub : CubeSub d e) :
    (quoteEnvironment context (env.reindex sub) : Environment (context.map family) e) =
      (Environment.reindex (quoteEnvironment context env) sub : Environment (context.map family) e) := by
  induction context with
  | nil =>
    funext _ name
    nomatch name
  | cons head tail ih =>
    funext _ name
    cases name with
    | here => exact quoteExpr_reindex (env .here) sub
    | there prior => exact congrFun (congrFun (ih (fun {_} slot => env (.there slot))) _) prior

theorem quote_checkedBody (source target : Family) :
    binary (checkedBody source target) = checkedBody (family source) (family target) := by
  let rule := binary (checkedBody source target)
  have accepted {d : Nat} (left : (family source).Code d) (right : (family target).Code d) :
      rule.check left right = true := (rule.check_iff left right).mpr True.intro
  have result {d : Nat} (left : (family source).Code d) (right : (family target).Code d)
      (valid : rule.valid ((family source).codes.denote left) ((family target).codes.denote right)) :
      rule.code left right valid = right :=
    denote_injective target.codes.language (rule.sound left right valid)
  unfold binary checkedBody
  congr 1
  · funext _ left right
    exact accepted left right
  · funext _ left right valid
    exact result left right valid

mutual

theorem quoteOpen_instantiate : {context : List Family} → {original : Family} → {d : Nat} →
    (term : OpenExpr context original d) → (env : Environment context d) →
    (quoteOpen term).instantiate (quoteEnvironment context env) = quoteExpr (term.instantiate env)
  | _, _, _, .closed _, _ => rfl
  | _, _, _, .var name, env => quoteEnvironment_at name env
  | _, _, _, .unary _ child, env => by
    simp only [quoteOpen, OpenExpr.instantiate, quoteExpr, quoteOpen_instantiate child env]
  | _, _, _, .binary _ left right, env => by
    simp only [quoteOpen, OpenExpr.instantiate, quoteExpr, quoteOpen_instantiate left env, quoteOpen_instantiate right env]
  | _, _, _, .compose _ cap sides, env => by
    simp only [quoteOpen, OpenExpr.instantiate, quoteExpr, quoteOpen_instantiate cap env,
      quoteOpenLines_instantiate sides env]
  | _, _, _, .system _ points, env => by
    simp only [quoteOpen, OpenExpr.instantiate, quoteExpr, quoteOpenPoints_instantiate points env]
  | _, _, _, .cut argument body, env => by
    simp only [quoteOpen, OpenExpr.instantiate, quoteExpr, quoteOpen_instantiate argument env, quote_checkedBody]
    rw [← quoteEnvironment_extend env (argument.instantiate env), quoteOpen_instantiate body]

theorem quoteOpenLines_instantiate : {context : List Family} → {original : Family} → {d : Nat} →
    (lines : OpenLines context original d) → (env : Environment context d) →
    (quoteOpenLines lines).instantiate (quoteEnvironment context env) = quoteLines (lines.instantiate env)
  | _, _, _, .nil, _ => rfl
  | context, _, _, .cons _ line rest, env => by
    simp only [quoteOpenLines, OpenLines.instantiate, quoteLines, quoteOpenLines_instantiate rest env]
    rw [← quoteEnvironment_reindex context env CubeSub.weaken, quoteOpen_instantiate line]

theorem quoteOpenPoints_instantiate : {context : List Family} → {original : Family} → {d : Nat} →
    (points : OpenPoints context original d) → (env : Environment context d) →
    (quoteOpenPoints points).instantiate (quoteEnvironment context env) = quotePoints (points.instantiate env)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ point rest, env => by
    simp only [quoteOpenPoints, OpenPoints.instantiate, quotePoints, quoteOpen_instantiate point env,
      quoteOpenPoints_instantiate rest env]

end

theorem quote_open_infer {context : List Family} (term : OpenExpr context original d)
    (env : Environment context d) (sub : CubeSub d e) :
    (quoteOpen term).inferAt (quoteEnvironment context env) sub =
      (term.inferAt env sub).map (quote original.codes.language) := by
  unfold OpenExpr.inferAt
  rw [quoteOpen_instantiate term env, quote_expr_infer]

theorem quote_open_normal {context : List Family} (term : OpenExpr context original d)
    (env : Environment context d) (sub : CubeSub d e) :
    ((quoteOpen term).normalizeComputations.normal.inferAt (quoteEnvironment context env) sub).map
        (family original).codes.denote =
      (term.inferAt env sub).map original.codes.denote := by
  rw [← (quoteOpen term).normalizeComputations.sound.observe (quoteEnvironment context env) sub,
    quote_open_infer, Option.map_map]
  rfl

theorem quote_open_confluent {context : List Family} (term : OpenExpr context original d)
    {left right : OpenExpr (context.map family) (family original) d}
    (toLeft : SourceComputationSteps (quoteOpen term) left) (toRight : SourceComputationSteps (quoteOpen term) right) :
    SimpleFunctions.ReductionJoin SourceComputationStep left right :=
  sourceComputation_confluent_strict_faithful (quoteOpen_strict term) (quoteOpen_faithful term)
    toLeft toRight

namespace Example

open ComposedKanInference.Example (discreteFamily)

private abbrev scalar := discreteFamily Nat

private def source : OpenExpr [scalar] scalar 1 :=
  .cut (.compose () (.var .here) (.cons (.literal 0 true) (.var .here) .nil))
    (.binary (checkedBody scalar scalar) (.var (.there .here)) (.var .here))

private def environment : Environment [scalar] 1 :=
  Environment.extend emptyEnvironment (.ordinary (.given 7) : Expr scalar 1)

private def endpoint : CubeSub 1 0 := fun _ => .top

#guard ((quoteOpen source).inferAt (quoteEnvironment [scalar] environment) endpoint).map
  (fun code => ((family scalar).codes.denote code).2) == some 7

#guard ((quoteOpen source).normalizeComputations.normal.inferAt
  (quoteEnvironment [scalar] environment) endpoint).map
  (fun code => ((family scalar).codes.denote code).2) == some 7

end Example

end NatCubical.Glue.Sections.FaithfulCodeQuotient
