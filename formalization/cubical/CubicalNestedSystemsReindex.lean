import CubicalNestedLocalSystems

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems

open BoundSides (CubeSub Dimension Profile profileDimension)
open LocalSystems (System Branch)

variable {family : Family} {d e : Nat}

theorem related_map {R : α → β → Prop} {S : γ → δ → Prop}
    {a : Option α} {b : Option β} (same : Option.Rel R a b)
    (first : α → γ) (next : β → δ)
    (preserve : ∀ {x y}, R x y → S (first x) (next y)) :
    Option.Rel S (a.map first) (b.map next) := by
  cases same with
  | none => exact .none
  | some related => exact .some (preserve related)

theorem related_bind {R : α → β → Prop} {S : γ → δ → Prop}
    {a : Option α} {b : Option β} (same : Option.Rel R a b)
    (first : α → Option γ) (next : β → Option δ)
    (preserve : ∀ {x y}, R x y → Option.Rel S (first x) (next y)) :
    Option.Rel S (a.bind first) (b.bind next) := by
  cases same with
  | none => exact .none
  | some related => exact preserve related

inductive Aligned (R : α → β → Prop) : List α → List β → Prop
  | nil : Aligned R [] []
  | cons : R x y → Aligned R xs ys → Aligned R (x :: xs) (y :: ys)

namespace Aligned

theorem maps {R : α → β → Prop} {S : γ → δ → Prop} {xs : List α} {ys : List β}
    (paired : Aligned R xs ys) (first : α → γ) (next : β → δ)
    (preserve : ∀ {x y}, R x y → S (first x) (next y)) :
    Aligned S (xs.map first) (ys.map next) := by
  induction paired with
  | nil => exact .nil
  | cons head _ ih => exact .cons (preserve head) ih

theorem append {R : α → β → Prop} {old new : List α} {first next : List β}
    (heads : Aligned R old first) (tails : Aligned R new next) :
    Aligned R (old ++ new) (first ++ next) := by
  induction heads with
  | nil => exact tails
  | cons head _ ih => exact .cons head ih

private theorem fromRight {R : α → β → Prop} {xs : List α} {ys : List β}
    (paired : Aligned R xs ys) {element : β} (listed : element ∈ ys) :
    ∃ original ∈ xs, R original element := by
  induction paired with
  | nil => exact False.elim (List.not_mem_nil listed)
  | @cons a b xs ys head _ ih =>
    rcases List.mem_cons.mp listed with rfl | there
    · exact ⟨a, List.mem_cons_self, head⟩
    · obtain ⟨original, present, witness⟩ := ih there
      exact ⟨original, List.mem_cons_of_mem _ present, witness⟩

private theorem find {R : α → β → Prop} {xs : List α} {ys : List β}
    (paired : Aligned R xs ys) (first : α → Bool) (next : β → Bool)
    (same : ∀ {x y}, R x y → first x = next y) :
    Option.Rel R (xs.find? first) (ys.find? next) := by
  induction paired with
  | nil => exact .none
  | @cons x y xs ys head tail ih =>
    rw [List.find?_cons, List.find?_cons, same head]
    cases next y with
    | false => exact ih
    | true => exact .some head

end Aligned

theorem related_table {R : α → β → Prop} {charts : List (Profile e)}
    (first : Profile e → Option α) (next : Profile e → Option β)
    (same : ∀ chart ∈ charts, Option.Rel R (first chart) (next chart)) :
    Option.Rel (Aligned (fun left right => left.1 = right.1 ∧ R left.2 right.2))
      (charts.mapM fun chart => (first chart).map (fun value => (chart, value)))
      (charts.mapM fun chart => (next chart).map (fun value => (chart, value))) := by
  induction charts with
  | nil => exact .some .nil
  | cons chart charts ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact related_bind
      (related_map (same chart List.mem_cons_self) _ _ (fun proof => ⟨rfl, proof⟩)) _ _
      (fun head => related_bind (ih (fun c member => same c (List.mem_cons_of_mem _ member))) _ _
        (fun tail => .some (.cons head tail)))

abbrev CheckedTerm.Shape (first next : CheckedTerm family d) : Prop :=
  first.program.SemanticShape next.program

theorem CheckedTerm.Shape.member_eq {first next : CheckedTerm family d} (same : first.Shape next) :
    family.codes.denote first.code = family.codes.denote next.code := by
  have read := same.inferCode_eq
  rw [first.accepted, next.accepted, Option.map_some, Option.map_some] at read
  exact Option.some.inj read

private theorem certify_none (term : Term family d) (checked : term.inferCode = none) :
    certify term = none := by
  unfold certify
  split
  · rfl
  · rename_i code found
    rw [checked] at found
    contradiction

private theorem certify_some (term : Term family d) {code : family.Code d}
    (checked : term.inferCode = some code) :
    certify term = some ⟨term, code, checked⟩ := by
  unfold certify
  split
  · rename_i missing
    rw [checked] at missing
    contradiction
  · rename_i computed found
    have equal := Option.some.inj (found.symm.trans checked)
    subst computed
    rfl

theorem certify_related {first next : Term family d} (same : first.SemanticShape next) :
    Option.Rel CheckedTerm.Shape (certify first) (certify next) := by
  have interpreted := same.inferCode_eq
  cases firstCode : first.inferCode <;> cases nextCode : next.inferCode
  · rw [certify_none first firstCode, certify_none next nextCode]
    exact .none
  · simp [firstCode, nextCode] at interpreted
  · simp [firstCode, nextCode] at interpreted
  · rw [certify_some first firstCode, certify_some next nextCode]
    exact Option.Rel.some (r := CheckedTerm.Shape) same

abbrev PointRow.Shape (first next : PointRow family d) : Prop :=
  first.guard = next.guard ∧ first.result.Shape next.result

private theorem renamed_member_eq {first next : family.Code d} (same : family.codes.denote first = family.codes.denote next)
    (sub : CubeSub d e) :
    family.codes.denote (family.codes.rename first sub) =
      family.codes.denote (family.codes.rename next sub) := by
  rw [family.codes.rename_denote, family.codes.rename_denote, same]

private theorem codeSystem_valid_forward {base nextBase : family.context.Code d}
    {rows nextRows : List (PointRow family d)}
    (baseEq : family.context.denote base = family.context.denote nextBase)
    (related : Aligned PointRow.Shape rows nextRows) (valid : (codeSystem base rows).Valid) :
    (codeSystem nextBase nextRows).Valid := by
  constructor
  · intro branch listed e sub active
    obtain ⟨row, inRows, rfl⟩ := List.mem_map.mp listed
    obtain ⟨old, inOld, guard, values⟩ := related.fromRight inRows
    let original : Branch family d := ⟨old.guard, .given old.result.code⟩
    have oldListed : original ∈ (codeSystem base rows).branches :=
      List.mem_map.mpr ⟨old, inOld, rfl⟩
    have oldActive : (Extent.formula old.guard).holds sub := guard.symm ▸ active
    obtain ⟨code, checked, actual⟩ := valid.over original oldListed sub oldActive
    change some (family.codes.rename old.result.code sub) = some code at checked
    rw [← Option.some.inj checked] at actual
    refine ⟨family.codes.rename row.result.code sub, rfl, ?_⟩
    change family.type.family.projection.apply (family.codes.denote (family.codes.rename row.result.code sub)) =
      family.context.family.restrict (family.context.denote nextBase) sub
    rw [← renamed_member_eq values.member_eq sub, ← baseEq]
    exact actual
  · intro left leftIn right rightIn e sub first next
    obtain ⟨l, lIn, rfl⟩ := List.mem_map.mp leftIn
    obtain ⟨r, rIn, rfl⟩ := List.mem_map.mp rightIn
    obtain ⟨oldL, lListed, lGuard, lValue⟩ := related.fromRight lIn
    obtain ⟨oldR, rListed, rGuard, rValue⟩ := related.fromRight rIn
    let earlier : Branch family d := ⟨oldL.guard, .given oldL.result.code⟩
    let later : Branch family d := ⟨oldR.guard, .given oldR.result.code⟩
    have onEarlier : (Extent.formula oldL.guard).holds sub := lGuard.symm ▸ first
    have onLater : (Extent.formula oldR.guard).holds sub := rGuard.symm ▸ next
    obtain ⟨a, b, readA, readB, actual⟩ := valid.overlap earlier (List.mem_map.mpr ⟨oldL, lListed, rfl⟩)
      later (List.mem_map.mpr ⟨oldR, rListed, rfl⟩) sub onEarlier onLater
    change some (family.codes.rename oldL.result.code sub) = some a at readA
    change some (family.codes.rename oldR.result.code sub) = some b at readB
    rw [← Option.some.inj readA, ← Option.some.inj readB] at actual
    exact ⟨_, _, rfl, rfl, (renamed_member_eq lValue.member_eq sub).symm.trans
      (actual.trans (renamed_member_eq rValue.member_eq sub))⟩

private theorem align_symm {first next : List (PointRow family d)}
    (same : Aligned PointRow.Shape first next) : Aligned PointRow.Shape next first := by
  induction same with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons ⟨head.1.symm, .interpreted head.2.inferCode_eq.symm⟩ ih

theorem finish_related {base nextBase : family.context.Code d} {rows nextRows : List (PointRow family d)}
    (baseEq : family.context.denote base = family.context.denote nextBase)
    (paired : Aligned PointRow.Shape rows nextRows) :
    Option.Rel CheckedTerm.Shape (finishSystem base rows) (finishSystem nextBase nextRows) := by
  have tests : (codeSystem base rows).check = (codeSystem nextBase nextRows).check := by
    apply Bool.eq_iff_iff.mpr
    rw [System.check_iff, System.check_iff]
    exact ⟨codeSystem_valid_forward baseEq paired, codeSystem_valid_forward baseEq.symm (align_symm paired)⟩
  unfold finishSystem
  rw [tests]
  split
  · let test (row : PointRow family d) := (.face row.guard : GeneratedGuard d).check CubeSub.identity
    have selected := paired.find test test (fun related => congrArg
      (fun face => (.face face : GeneratedGuard d).check CubeSub.identity) related.1)
    exact related_map selected PointRow.result PointRow.result (fun related => related.2)
  · exact .none

private theorem sameCharts (guard : Dimension d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) :
    FaceCharts.canonical (guard.subst first) = FaceCharts.canonical (guard.subst next) :=
  (FaceCharts.canonical_eq_iff _ _).mpr (extent_formula_subst_equivalent guard same)

abbrev ChartShape (first next : Profile d × CheckedTerm family d) : Prop :=
  first.1 = next.1 ∧ first.2.Shape next.2

def lineOfChart (entry : Profile d × CheckedTerm family (d+1)) (tail : Rows family d) : Rows family d :=
  .cons (profileDimension entry.1) entry.2.program tail

theorem foldLines {first next : List (Profile d × CheckedTerm family (d+1))}
    (paired : Aligned (fun a b => a.1 = b.1 ∧ a.2.Shape b.2) first next)
    {before after : Rows family d} (tails : before.SemanticShape after) :
    (first.foldr lineOfChart before).SemanticShape (next.foldr lineOfChart after) := by
  induction paired with
  | nil => exact tails
  | cons head _ ih =>
    exact .cons (congrArg (fun c => Extent.formula (profileDimension c)) head.1) head.2 ih

def pointOfChart (entry : Profile d × CheckedTerm family d) : PointRow family d :=
  ⟨profileDimension entry.1, entry.2⟩

mutual

/-- Equivalent signed representatives produce simultaneously rejected
or semantically related checked programs. Generic acceptance plays no role. -/
theorem Expr.elaborate_equivalent : {family : Family} → {d e : Nat} → (expression : Expr family d) →
    {first next : CubeSub d e} → CubeEquivalent first next →
    Option.Rel CheckedTerm.Shape (expression.elaborate first) (expression.elaborate next)
  | _, _, _, .ordinary term, _, _, same =>
    certify_related (RecursiveMasks.lower_equivalent term same)
  | _, _, _, .unary rule child, _, _, same =>
    related_bind (child.elaborate_equivalent same) _ _ (fun equivalent => certify_related (.unary rule equivalent))
  | _, _, _, .binary rule left right, _, _, same =>
    related_bind (left.elaborate_equivalent same) _ _
      (fun first => related_bind (right.elaborate_equivalent same) _ _
        (fun next => certify_related (.binary rule first next)))
  | family, _, _, .compose base cap sides, first, next, same => by
    have baseEq : family.context.denote (family.context.rename base first.lift) =
        family.context.denote (family.context.rename base next.lift) := by
      rw [family.context.rename_denote, family.context.rename_denote]
      exact family.context.family.congruent _ same.lift
    exact related_bind (cap.elaborate_equivalent same) _ _
      (fun child => related_bind (sides.elaborate_equivalent same) _ _
        (fun walls => certify_related (.compose baseEq child walls)))
  | family, _, _, .system base branches, first, next, same => by
    have baseEq : family.context.denote (family.context.rename base first) =
        family.context.denote (family.context.rename base next) := by
      rw [family.context.rename_denote, family.context.rename_denote]
      exact family.context.family.congruent _ same
    exact related_bind (branches.elaborate_equivalent same) _ _ (fun rows => finish_related baseEq rows)

theorem Lines.elaborate_equivalent : {family : Family} → {d e : Nat} → (sides : Lines family d) →
    {first next : CubeSub d e} → CubeEquivalent first next →
    Option.Rel Rows.SemanticShape (sides.elaborate first) (sides.elaborate next)
  | _, _, _, .nil, _, _, _ => .some .nil
  | _, _, _, .cons guard child tail, first, next, same => by
    have chartEq := sameCharts guard same
    have heads :
        Option.Rel (Aligned (fun a b => a.1 = b.1 ∧ a.2.Shape b.2))
          ((FaceCharts.canonical (guard.subst first)).mapM (fun chart =>
            (child.elaborate (first.thenDo (GeneratedGuard.clampClause chart)).lift).map (fun result => (chart, result))))
          ((FaceCharts.canonical (guard.subst next)).mapM (fun chart =>
            (child.elaborate (next.thenDo (GeneratedGuard.clampClause chart)).lift).map (fun result => (chart, result)))) := by
      rw [← chartEq]
      exact related_table _ _ (fun chart _ =>
        child.elaborate_equivalent ((same.after (GeneratedGuard.clampClause chart)).lift))
    exact related_bind heads _ _ (fun head => related_bind (tail.elaborate_equivalent same) _ _
      (fun rest => .some (foldLines head rest)))

theorem Points.elaborate_equivalent : {family : Family} → {d e : Nat} → (points : Points family d) →
    {first next : CubeSub d e} → CubeEquivalent first next →
    Option.Rel (Aligned PointRow.Shape) (points.elaborate first) (points.elaborate next)
  | _, _, _, .nil, _, _, _ => .some .nil
  | _, _, _, .cons guard child tail, first, next, same => by
    have chartEq := sameCharts guard same
    have heads : Option.Rel (Aligned ChartShape)
        ((FaceCharts.canonical (guard.subst first)).mapM (fun chart =>
          (child.elaborate (first.thenDo (GeneratedGuard.clampClause chart))).map (fun result => (chart, result))))
        ((FaceCharts.canonical (guard.subst next)).mapM (fun chart =>
          (child.elaborate (next.thenDo (GeneratedGuard.clampClause chart))).map (fun result => (chart, result)))) := by
      rw [← chartEq]
      exact related_table _ _ (fun chart _ =>
        child.elaborate_equivalent (same.after (GeneratedGuard.clampClause chart)))
    exact related_bind heads _ _ (fun head => related_bind (tail.elaborate_equivalent same) _ _
      (fun rest => .some ((head.maps pointOfChart pointOfChart
        (fun related => ⟨congrArg profileDimension related.1, related.2⟩)).append rest)))

end

theorem option_rel_eq {first next : Option α} (same : Option.Rel Eq first next) : first = next := by
  cases same with
  | none => rfl
  | some equal => exact congrArg some equal

theorem Expr.inferAt_equivalent (expression : Expr family d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) :
    (expression.inferAt first).map family.codes.denote = (expression.inferAt next).map family.codes.denote := by
  unfold Expr.inferAt
  rw [Option.map_map, Option.map_map]
  apply option_rel_eq
  exact related_map (expression.elaborate_equivalent same)
    (fun found => family.codes.denote found.code) (fun found => family.codes.denote found.code)
    (fun related => related.member_eq)

private theorem option_rel_some {R : α → β → Prop} {a : α} {next : Option β}
    (related : Option.Rel R (some a) next) :
    ∃ b, next = some b ∧ R a b := by
  cases related with
  | some same => exact ⟨_, rfl, same⟩

theorem Expr.elaborate_equivalent_of_some (expression : Expr family d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) {accepted : CheckedTerm family e}
    (firstChecks : expression.elaborate first = some accepted) :
    ∃ checked, expression.elaborate next = some checked ∧ accepted.Shape checked := by
  have related := expression.elaborate_equivalent same
  rw [firstChecks] at related
  exact option_rel_some related

namespace ReindexExample

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat

private def inner : Expr numerals 1 := .system () (.cons .top (.ordinary (.given 7)) .nil)

private def source : Expr numerals 1 := .system () (.cons (.literal 0 false) inner .nil)

private def faceMap : CubeSub 1 0 := fun _ => .bottom
private def equivalentMap : CubeSub 1 0 := fun _ => .meet .bottom .top

#guard (source.inferAt CubeSub.identity).isNone
#guard source.inferAt faceMap == some 7
#guard source.inferAt equivalentMap == some 7

theorem independently_specialized :
    (source.inferAt faceMap).map numerals.codes.denote =
      (source.inferAt equivalentMap).map numerals.codes.denote :=
  source.inferAt_equivalent (fun _ _ => rfl)

end ReindexExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems
