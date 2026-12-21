import CubicalSpliceReduction

namespace NatCubical.SimpleFunctions

open BoundSides (Expr Typed replace)

private theorem outerIndex_before (m : Nat) (slot index : Fin (n+1))
    (other : index ≠ slot) (before : index.val < slot.val) :
    (spliceOuterIndex m slot index other).val = index.val := by
  simp [spliceOuterIndex, before]

private theorem outerIndex_after (m : Nat) (slot index : Fin (n+1))
    (other : index ≠ slot) (after : slot.val < index.val) :
    (spliceOuterIndex m slot index other).val = index.val + m - 1 := by
  have notBefore : ¬ index.val < slot.val := by omega
  simp [spliceOuterIndex, notBefore]

private theorem slot_order {slot index : Fin n} (other : index ≠ slot) :
    index.val < slot.val ∨ slot.val < index.val := by
  have different : index.val ≠ slot.val := fun same => other (Fin.ext same)
  omega

private theorem spliceIndex_covered (slot : Fin (n+1)) (m : Nat) (index : Fin (n+m)) :
    (∃ j : Fin m, index = spliceInnerIndex slot j) ∨
      ∃ (j : Fin (n+1)) (other : j ≠ slot), index = spliceOuterIndex m slot j other := by
  have bound := index.isLt
  have slotBound := slot.isLt
  by_cases before : index.val < slot.val
  · right
    let j : Fin (n+1) := ⟨index.val, by omega⟩
    have lt : j.val < slot.val := before
    have ne : j ≠ slot := fun same => (Nat.ne_of_lt lt) (congrArg Fin.val same)
    exact ⟨j, ne, Fin.ext (outerIndex_before m slot j ne lt).symm⟩
  · by_cases inside : index.val < slot.val + m
    · left
      let j : Fin m := ⟨index.val - slot.val, by omega⟩
      refine ⟨j, Fin.ext ?_⟩
      change index.val = slot.val + (index.val - slot.val)
      omega
    · right
      let j : Fin (n+1) := ⟨index.val - m + 1, by omega⟩
      have lt : slot.val < j.val := by
        change slot.val < index.val - m + 1
        omega
      have ne : j ≠ slot := fun same => (Nat.ne_of_gt lt) (congrArg Fin.val same)
      refine ⟨j, ne, Fin.ext ?_⟩
      rw [outerIndex_after m slot j ne lt]
      change index.val = index.val - m + 1 + m - 1
      omega

private theorem innerIndex_injective (slot : Fin (n+1)) {a b : Fin m}
    (same : spliceInnerIndex slot a = spliceInnerIndex slot b) : a = b := by
  apply Fin.ext
  have positions := congrArg Fin.val same
  change slot.val + a.val = slot.val + b.val at positions
  omega

private theorem outerIndex_ne_inner (slot i : Fin (n+1)) (other : i ≠ slot) (j : Fin m) :
    spliceOuterIndex m slot i other ≠ spliceInnerIndex slot j := by
  intro same
  have positions := congrArg Fin.val same
  change _ = slot.val + j.val at positions
  have bound := j.isLt
  rcases slot_order other with before | after
  · rw [outerIndex_before m slot i other before] at positions
    omega
  · rw [outerIndex_after m slot i other after] at positions
    omega

private theorem nested_deep_index (slot : Fin (n+1)) (middle : Fin (k+1)) (j : Fin m) :
    spliceInnerIndex (spliceInnerIndex (m := k+1) slot middle) j =
      Fin.cast (Nat.add_assoc n k m).symm
        (spliceInnerIndex slot (spliceInnerIndex middle j)) := by
  apply Fin.ext
  change slot.val + middle.val + j.val = slot.val + (middle.val + j.val)
  omega

private theorem nested_inner_sibling (slot : Fin (n+1)) (middle j : Fin (k+1))
    (other : j ≠ middle) :
    spliceOuterIndex m (spliceInnerIndex (m := k+1) slot middle) (spliceInnerIndex (m := k+1) slot j)
        (fun same => other (innerIndex_injective slot same)) =
      Fin.cast (Nat.add_assoc n k m).symm
        (spliceInnerIndex slot (spliceOuterIndex m middle j other)) := by
  let otherLeft : spliceInnerIndex (m := k+1) slot j ≠ spliceInnerIndex (m := k+1) slot middle :=
    fun same => other (innerIndex_injective slot same)
  apply Fin.ext
  change (spliceOuterIndex m (spliceInnerIndex (m := k+1) slot middle) (spliceInnerIndex (m := k+1) slot j) otherLeft).val =
    slot.val + (spliceOuterIndex m middle j other).val
  rcases slot_order other with before | after
  · have liftedBefore : (spliceInnerIndex (m := k+1) slot j).val < (spliceInnerIndex (m := k+1) slot middle).val := by
      change slot.val + j.val < slot.val + middle.val
      omega
    rw [outerIndex_before m _ _ otherLeft liftedBefore, outerIndex_before m _ _ other before]
    rfl
  · have liftedAfter : (spliceInnerIndex (m := k+1) slot middle).val < (spliceInnerIndex (m := k+1) slot j).val := by
      change slot.val + middle.val < slot.val + j.val
      omega
    rw [outerIndex_after m _ _ otherLeft liftedAfter, outerIndex_after m _ _ other after]
    change slot.val + j.val + m - 1 = slot.val + (j.val + m - 1)
    omega

private theorem nested_outer_sibling (slot i : Fin (n+1)) (other : i ≠ slot)
    (middle : Fin (k+1)) :
    spliceOuterIndex m (spliceInnerIndex (m := k+1) slot middle) (spliceOuterIndex (k+1) slot i other)
        (outerIndex_ne_inner slot i other middle) =
      Fin.cast (Nat.add_assoc n k m).symm (spliceOuterIndex (k+m) slot i other) := by
  apply Fin.ext
  let prior := spliceOuterIndex (k+1) slot i other
  let nested := spliceInnerIndex (m := k+1) slot middle
  let otherLeft : prior ≠ nested := outerIndex_ne_inner slot i other middle
  change (spliceOuterIndex m nested prior otherLeft).val = (spliceOuterIndex (k+m) slot i other).val
  rcases slot_order other with before | after
  · have liftedBefore : prior.val < nested.val := by
      change (spliceOuterIndex (k+1) slot i other).val < slot.val + middle.val
      rw [outerIndex_before _ _ _ other before]
      omega
    rw [outerIndex_before m _ _ otherLeft liftedBefore, outerIndex_before _ _ _ other before]
    exact (outerIndex_before _ _ _ other before).symm
  · have liftedAfter : nested.val < prior.val := by
      change slot.val + middle.val < (spliceOuterIndex (k+1) slot i other).val
      rw [outerIndex_after _ _ _ other after]
      have bound := middle.isLt
      omega
    rw [outerIndex_after m _ _ otherLeft liftedAfter, outerIndex_after _ _ _ other after]
    rw [outerIndex_after (k+m) slot i other after]
    omega

private theorem cast_back (h : a = b) (i : Fin a) :
    Fin.cast h.symm (Fin.cast h i) = i := Fin.ext rfl

private theorem nested_args {α : Type u} (outer : Fin (n+1) → α) (slot : Fin (n+1))
    (inner : Fin (k+1) → α) (middle : Fin (k+1)) (deep : Fin m → α) :
    spliceArgs (n := n+k) (spliceArgs (n := n) (m := k+1) outer slot inner) (spliceInnerIndex (m := k+1) slot middle) deep =
      fun i => spliceArgs outer slot (spliceArgs inner middle deep) (Fin.cast (Nat.add_assoc n k m) i) := by
  let nested := spliceInnerIndex (m := k+1) slot middle
  funext i
  rcases spliceIndex_covered nested m i with ⟨j, rfl⟩ | ⟨prior, other, rfl⟩
  · rw [spliceArgs_inner]
    change deep j = spliceArgs outer slot (spliceArgs inner middle deep)
      (Fin.cast (Nat.add_assoc n k m) (spliceInnerIndex (spliceInnerIndex (m := k+1) slot middle) j))
    rw [nested_deep_index, cast_back, spliceArgs_inner, spliceArgs_inner]
  · rw [spliceArgs_outer]
    rcases spliceIndex_covered slot (k+1) prior with ⟨j, rfl⟩ | ⟨j, notSlot, rfl⟩
    · rw [spliceArgs_inner]
      have notMiddle : j ≠ middle := fun same => other (congrArg (spliceInnerIndex slot) same)
      change inner j = spliceArgs outer slot (spliceArgs inner middle deep)
        (Fin.cast (Nat.add_assoc n k m) (spliceOuterIndex m (spliceInnerIndex (m := k+1) slot middle)
          (spliceInnerIndex (m := k+1) slot j) other))
      rw [nested_inner_sibling slot middle j notMiddle, cast_back, spliceArgs_inner, spliceArgs_outer]
    · rw [spliceArgs_outer]
      change outer j = spliceArgs outer slot (spliceArgs inner middle deep)
        (Fin.cast (Nat.add_assoc n k m) (spliceOuterIndex m (spliceInnerIndex (m := k+1) slot middle)
          (spliceOuterIndex (k+1) slot j notSlot) other))
      rw [nested_outer_sibling slot j notSlot middle, cast_back, spliceArgs_outer]

private theorem nested_code (outer : Expr (n+1) d) (slot : Fin (n+1))
    (inner : Expr (k+1) d) (middle : Fin (k+1)) (deep : Expr m d) :
    replace (spliceEnvironment (n := n+k) (spliceInnerIndex (m := k+1) slot middle) deep)
        (replace (spliceEnvironment (n := n) (m := k+1) slot inner) outer) =
      replace (fun i => .var (Fin.cast (Nat.add_assoc n k m).symm i))
        (replace (spliceEnvironment slot (replace (spliceEnvironment middle deep) inner)) outer) := by
  let nested := spliceInnerIndex (m := k+1) slot middle
  let rename : Fin (n+(k+m)) → Expr (n+k+m) d := fun i => .var (Fin.cast (Nat.add_assoc n k m).symm i)
  let rightInner := replace (spliceEnvironment middle deep) inner
  change replace (spliceEnvironment (n := n+k) nested deep) (replace (spliceEnvironment (n := n) (m := k+1) slot inner) outer) =
    replace rename (replace (spliceEnvironment slot rightInner) outer)
  rw [BoundSides.replace_compose, BoundSides.replace_compose]
  apply congrArg (fun env => replace env outer)
  funext i
  by_cases selected : i = slot
  · subst i
    rw [spliceEnvironment_here, spliceEnvironment_here, BoundSides.replace_compose, BoundSides.replace_compose]
    change replace (fun j => spliceEnvironment nested deep (spliceInnerIndex (m := k+1) slot j)) inner =
      replace (fun j => rename (spliceInnerIndex slot j)) rightInner
    unfold rightInner
    rw [BoundSides.replace_compose]
    apply congrArg (fun env => replace env inner)
    funext j
    by_cases selectedInner : j = middle
    · subst j
      change spliceEnvironment nested deep nested = _
      rw [spliceEnvironment_here, spliceEnvironment_here, BoundSides.replace_compose]
      apply congrArg (fun env => replace env deep)
      funext l
      change Expr.var (spliceInnerIndex (spliceInnerIndex (m := k+1) slot middle) l) =
        Expr.var (Fin.cast (Nat.add_assoc n k m).symm (spliceInnerIndex slot (spliceInnerIndex middle l)))
      rw [nested_deep_index]
    · have sibling : spliceInnerIndex (m := k+1) slot j ≠ nested :=
        fun same => selectedInner (innerIndex_injective slot same)
      rw [spliceEnvironment_other _ _ _ sibling, spliceEnvironment_other _ _ _ selectedInner]
      change Expr.var (spliceOuterIndex m (spliceInnerIndex (m := k+1) slot middle)
        (spliceInnerIndex (m := k+1) slot j) sibling) =
        Expr.var (Fin.cast (Nat.add_assoc n k m).symm
          (spliceInnerIndex slot (spliceOuterIndex m middle j selectedInner)))
      rw [nested_inner_sibling slot middle j selectedInner]
  · rw [spliceEnvironment_other _ _ _ selected, spliceEnvironment_other _ _ _ selected]
    have sibling : spliceOuterIndex (k+1) slot i selected ≠ nested :=
      outerIndex_ne_inner slot i selected middle
    change spliceEnvironment nested deep (spliceOuterIndex (k+1) slot i selected) =
      rename (spliceOuterIndex (k+m) slot i selected)
    rw [spliceEnvironment_other _ _ _ sibling]
    change Expr.var (spliceOuterIndex m (spliceInnerIndex (m := k+1) slot middle)
      (spliceOuterIndex (k+1) slot i selected) sibling) =
        Expr.var (Fin.cast (Nat.add_assoc n k m).symm (spliceOuterIndex (k+m) slot i selected))
    rw [nested_outer_sibling slot i selected middle]

private theorem native_eq {code code' : Expr n d} (typed : Typed code) (typed' : Typed code')
    {args args' : Fin n → Term Γ d .nat} (sameCode : code = code') (sameArgs : args = args') :
    Term.natOp code typed args = Term.natOp code' typed' args' := by
  cases sameCode
  cases sameArgs
  rfl

private theorem native_recast (size : a = b) (code : Expr a d) (typed : Typed code)
    (args : Fin a → Term Γ d .nat) :
    Term.natOp (replace (fun i => .var (Fin.cast size i)) code)
      (typed.replaceTerms _ (fun i => .var (Fin.cast size i)))
      (fun i => args (Fin.cast size.symm i)) = Term.natOp code typed args := by
  cases size
  exact native_eq _ _ (BoundSides.replace_identity code) rfl

private theorem spliceArgs_update_selected (outer : Fin (n+1) → Term Γ d .nat)
    (slot : Fin (n+1)) (updated : Term Γ d .nat) (inner : Fin m → Term Γ d .nat) :
    spliceArgs (updateNatArg outer slot updated) slot inner = spliceArgs outer slot inner := by
  funext i
  rcases spliceIndex_covered slot m i with ⟨j, rfl⟩ | ⟨j, other, rfl⟩
  · rw [spliceArgs_inner, spliceArgs_inner]
  · rw [spliceArgs_outer, spliceArgs_outer]
    simp [updateNatArg, other]

/-- Splicing a selected child and splicing inside that child form a
    local diamond. The two successive substitutions produce the same
    native code and argument family, including their slot order. -/
theorem splice_splice_nested (outerCode : Expr (n+1) d) (outerTyped : Typed outerCode)
    (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (innerCode : Expr (k+1) d) (innerTyped : Typed innerCode)
    (inner : Fin (k+1) → Term Γ d .nat) (middle : Fin (k+1))
    (deepCode : Expr m d) (deepTyped : Typed deepCode) (deep : Fin m → Term Γ d .nat)
    (chosenInner : inner middle = .natOp deepCode deepTyped deep) :
    ∃ join : Term Γ d .nat,
      SpliceStep (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner) join ∧
      SpliceStep (Term.natOp outerCode outerTyped (updateNatArg outer slot
        (spliceNative innerCode innerTyped inner middle deepCode deepTyped deep))) join := by
  let nested := spliceInnerIndex (m := k+1) slot middle
  let outerFirst := replace (spliceEnvironment (m := k+1) slot innerCode) outerCode
  let outerFirstTyped : Typed outerFirst :=
    outerTyped.replaceTerms _ (spliceEnvironment_typed slot innerTyped)
  let leftArgs := spliceArgs (m := k+1) outer slot inner
  let innerFirst := replace (spliceEnvironment middle deepCode) innerCode
  let innerFirstTyped : Typed innerFirst :=
    innerTyped.replaceTerms _ (spliceEnvironment_typed middle deepTyped)
  let rightInner := spliceArgs inner middle deep
  let updated := updateNatArg outer slot (spliceNative innerCode innerTyped inner middle deepCode deepTyped deep)
  let leftJoin := spliceNative (n := n+k) outerFirst outerFirstTyped leftArgs nested deepCode deepTyped deep
  let rightJoin := spliceNative outerCode outerTyped updated slot innerFirst innerFirstTyped rightInner
  have same : leftJoin = rightJoin := by
    let size : n+(k+m) = n+k+m := (Nat.add_assoc n k m).symm
    let rightCode := replace (spliceEnvironment slot innerFirst) outerCode
    let rightTyped : Typed rightCode := outerTyped.replaceTerms _ (spliceEnvironment_typed slot innerFirstTyped)
    let rightArgs := spliceArgs updated slot rightInner
    change leftJoin = Term.natOp rightCode rightTyped rightArgs
    rw [← native_recast size rightCode rightTyped rightArgs]
    unfold leftJoin spliceNative
    apply native_eq
    · exact nested_code outerCode slot innerCode middle deepCode
    · unfold rightArgs
      rw [spliceArgs_update_selected]
      exact nested_args outer slot inner middle deep
  refine ⟨leftJoin, ?_, ?_⟩
  · change SpliceStep (Term.natOp outerFirst outerFirstTyped leftArgs) leftJoin
    exact .splice outerFirst outerFirstTyped leftArgs nested deepCode deepTyped deep
      ((spliceArgs_inner outer slot inner middle).trans chosenInner)
  · rw [same]
    change SpliceStep (Term.natOp outerCode outerTyped updated) rightJoin
    apply SpliceStep.splice
    simp [updated, updateNatArg, spliceNative, innerFirst, rightInner]

private theorem outerIndex_injective (m : Nat) (slot i j : Fin (n+1))
    (iOther : i ≠ slot) (jOther : j ≠ slot)
    (same : spliceOuterIndex m slot i iOther = spliceOuterIndex m slot j jOther) : i = j := by
  simpa only [spliceArgs_outer, id] using congrArg (spliceArgs id slot (fun _ : Fin m => slot)) same

-- Each residual root has the form `((n+1)+m)`; this recast displays its
-- successor form so that the second root splice can be applied.
private def survivingSlot (m : Nat) (slot i : Fin (n+2)) (other : i ≠ slot) : Fin (n+m+1) :=
  Fin.cast (Nat.succ_add n m) (spliceOuterIndex m slot i other)

private theorem surviving_before (m : Nat) (slot i : Fin (n+2)) (other : i ≠ slot)
    (before : i.val < slot.val) : (survivingSlot m slot i other).val = i.val :=
  outerIndex_before m slot i other before

private theorem surviving_after (m : Nat) (slot i : Fin (n+2)) (other : i ≠ slot)
    (after : slot.val < i.val) : (survivingSlot m slot i other).val = i.val + m - 1 :=
  outerIndex_after m slot i other after

private theorem surviving_ne (m : Nat) (slot i j : Fin (n+2)) (iOther : i ≠ slot)
    (jOther : j ≠ slot) (different : i ≠ j) :
    survivingSlot m slot i iOther ≠ survivingSlot m slot j jOther := by
  intro same
  apply different
  apply outerIndex_injective m slot i j iOther jOther
  have positions := congrArg Fin.val same
  exact Fin.ext positions

private def insertedSlot (slot : Fin (n+2)) (i : Fin m) : Fin (n+m+1) :=
  Fin.cast (Nat.succ_add n m) (spliceInnerIndex slot i)

private theorem inserted_ne_surviving (slot j : Fin (n+2)) (other : j ≠ slot) (i : Fin m) :
    insertedSlot slot i ≠ survivingSlot m slot j other := by
  intro same
  apply outerIndex_ne_inner slot j other i
  have positions := congrArg Fin.val same.symm
  exact Fin.ext positions

private theorem two_root_size (n m k : Nat) : n+k+m = n+m+k := by omega

private theorem left_block_index (first later : Fin (n+2)) (ordered : first.val < later.val)
    (lr : first ≠ later) (rl : later ≠ first) (i : Fin m) :
    spliceOuterIndex k (survivingSlot m first later rl) (insertedSlot first i)
        (inserted_ne_surviving first later rl i) =
      Fin.cast (two_root_size n m k) (spliceInnerIndex (survivingSlot k later first lr) i) := by
  have limit := i.isLt
  have before : (insertedSlot first i).val < (survivingSlot m first later rl).val := by
    rw [surviving_after m first later rl ordered]
    change first.val + i.val < later.val + m - 1
    omega
  apply Fin.ext
  rw [outerIndex_before _ _ _ _ before]
  change first.val + i.val = (survivingSlot k later first lr).val + i.val
  rw [surviving_before k later first lr ordered]

private theorem right_block_index (first later : Fin (n+2)) (ordered : first.val < later.val)
    (lr : first ≠ later) (rl : later ≠ first) (i : Fin k) :
    spliceInnerIndex (survivingSlot m first later rl) i =
      Fin.cast (two_root_size n m k)
        (spliceOuterIndex m (survivingSlot k later first lr) (insertedSlot later i)
          (inserted_ne_surviving later first lr i)) := by
  have after : (survivingSlot k later first lr).val < (insertedSlot later i).val := by
    rw [surviving_before k later first lr ordered]
    change first.val < later.val + i.val
    omega
  apply Fin.ext
  change (survivingSlot m first later rl).val + i.val =
    (spliceOuterIndex m (survivingSlot k later first lr) (insertedSlot later i) _).val
  rw [outerIndex_after m _ _ _ after, surviving_after m first later rl ordered]
  change later.val + m - 1 + i.val = later.val + i.val + m - 1
  omega

private theorem other_root_index (first later i : Fin (n+2)) (ordered : first.val < later.val)
    (lr : first ≠ later) (rl : later ≠ first) (notFirst : i ≠ first) (notLater : i ≠ later) :
    spliceOuterIndex k (survivingSlot m first later rl) (survivingSlot m first i notFirst)
        (surviving_ne m first i later notFirst rl notLater) =
      Fin.cast (two_root_size n m k)
        (spliceOuterIndex m (survivingSlot k later first lr) (survivingSlot k later i notLater)
          (surviving_ne k later i first notLater lr notFirst)) := by
  apply Fin.ext
  change (spliceOuterIndex k (survivingSlot m first later rl) (survivingSlot m first i notFirst) _).val =
    (spliceOuterIndex m (survivingSlot k later first lr) (survivingSlot k later i notLater) _).val
  rcases slot_order notFirst with early | laterFirst
  · have earlyLater : i.val < later.val := by omega
    have leftBefore : (survivingSlot m first i notFirst).val < (survivingSlot m first later rl).val := by
      rw [surviving_before m first i notFirst early, surviving_after m first later rl ordered]
      omega
    have rightBefore : (survivingSlot k later i notLater).val < (survivingSlot k later first lr).val := by
      rw [surviving_before k later i notLater earlyLater, surviving_before k later first lr ordered]
      exact early
    rw [outerIndex_before k _ _ _ leftBefore, outerIndex_before m _ _ _ rightBefore,
      surviving_before m first i notFirst early, surviving_before k later i notLater earlyLater]
  · rcases slot_order notLater with between | late
    · have leftBefore : (survivingSlot m first i notFirst).val < (survivingSlot m first later rl).val := by
        rw [surviving_after m first i notFirst laterFirst, surviving_after m first later rl ordered]
        omega
      have rightAfter : (survivingSlot k later first lr).val < (survivingSlot k later i notLater).val := by
        rw [surviving_before k later i notLater between, surviving_before k later first lr ordered]
        exact laterFirst
      rw [outerIndex_before k _ _ _ leftBefore, outerIndex_after m _ _ _ rightAfter,
        surviving_after m first i notFirst laterFirst, surviving_before k later i notLater between]
    · have leftAfter : (survivingSlot m first later rl).val < (survivingSlot m first i notFirst).val := by
        rw [surviving_after m first i notFirst laterFirst, surviving_after m first later rl ordered]
        omega
      have rightAfter : (survivingSlot k later first lr).val < (survivingSlot k later i notLater).val := by
        rw [surviving_after k later i notLater late, surviving_before k later first lr ordered]
        omega
      rw [outerIndex_after k _ _ _ leftAfter, outerIndex_after m _ _ _ rightAfter,
        surviving_after m first i notFirst laterFirst, surviving_after k later i notLater late]
      omega

private def rootArgs {α : Type u} (outer : Fin (n+2) → α) (slot : Fin (n+2)) (inner : Fin m → α) :
    Fin (n+m+1) → α := fun i => spliceArgs outer slot inner (Fin.cast (Nat.succ_add n m).symm i)

private theorem rootArgs_inserted {α : Type u} (outer : Fin (n+2) → α) (slot : Fin (n+2))
    (inner : Fin m → α) (i : Fin m) : rootArgs outer slot inner (insertedSlot slot i) = inner i := by
  unfold rootArgs insertedSlot
  rw [cast_back, spliceArgs_inner]

private theorem rootArgs_surviving {α : Type u} (outer : Fin (n+2) → α) (slot : Fin (n+2))
    (inner : Fin m → α) (i : Fin (n+2)) (other : i ≠ slot) :
    rootArgs outer slot inner (survivingSlot m slot i other) = outer i := by
  unfold rootArgs survivingSlot
  rw [cast_back, spliceArgs_outer]

private theorem rootIndex_covered (slot : Fin (n+2)) (m : Nat) (i : Fin (n+m+1)) :
    (∃ j : Fin m, i = insertedSlot slot j) ∨
      ∃ (j : Fin (n+2)) (other : j ≠ slot), i = survivingSlot m slot j other := by
  rcases spliceIndex_covered slot m (Fin.cast (Nat.succ_add n m).symm i) with ⟨j, same⟩ | ⟨j, other, same⟩
  · have positions := congrArg Fin.val same
    exact Or.inl ⟨j, Fin.ext positions⟩
  · have positions := congrArg Fin.val same
    exact Or.inr ⟨j, other, Fin.ext positions⟩

private theorem distinct_args {α : Type u} (outer : Fin (n+2) → α) (first later : Fin (n+2))
    (ordered : first.val < later.val) (lr : first ≠ later) (rl : later ≠ first)
    (left : Fin m → α) (right : Fin k → α) :
    spliceArgs (rootArgs outer first left) (survivingSlot m first later rl) right =
      fun i => spliceArgs (rootArgs outer later right) (survivingSlot k later first lr) left
        (Fin.cast (two_root_size n m k).symm i) := by
  funext i
  rcases spliceIndex_covered (survivingSlot m first later rl) k i with ⟨j, rfl⟩ | ⟨prior, other, rfl⟩
  · rw [spliceArgs_inner]
    change right j = spliceArgs (rootArgs outer later right) (survivingSlot k later first lr) left
      (Fin.cast (two_root_size n m k).symm (spliceInnerIndex (survivingSlot m first later rl) j))
    rw [right_block_index first later ordered lr rl, cast_back, spliceArgs_outer, rootArgs_inserted]
  · rw [spliceArgs_outer]
    rcases rootIndex_covered first m prior with ⟨j, rfl⟩ | ⟨j, notFirst, rfl⟩
    · rw [rootArgs_inserted]
      change left j = spliceArgs (rootArgs outer later right) (survivingSlot k later first lr) left
        (Fin.cast (two_root_size n m k).symm
          (spliceOuterIndex k (survivingSlot m first later rl) (insertedSlot first j) other))
      rw [left_block_index first later ordered lr rl, cast_back, spliceArgs_inner]
    · rw [rootArgs_surviving]
      have notLater : j ≠ later := fun same => other (by cases same; rfl)
      change outer j = spliceArgs (rootArgs outer later right) (survivingSlot k later first lr) left
        (Fin.cast (two_root_size n m k).symm
          (spliceOuterIndex k (survivingSlot m first later rl) (survivingSlot m first j notFirst) other))
      rw [other_root_index first later j ordered lr rl notFirst notLater, cast_back,
        spliceArgs_outer, rootArgs_surviving]

private def rootEnvironment (slot : Fin (n+2)) (inner : Expr m d) : Fin (n+2) → Expr (n+m+1) d :=
  fun i => replace (fun j => .var (Fin.cast (Nat.succ_add n m) j)) (spliceEnvironment slot inner i)

private theorem rootEnvironment_here (slot : Fin (n+2)) (inner : Expr m d) :
    rootEnvironment slot inner slot = replace (fun i => .var (insertedSlot slot i)) inner := by
  unfold rootEnvironment
  rw [spliceEnvironment_here, BoundSides.replace_compose]
  rfl

private theorem rootEnvironment_other (slot i : Fin (n+2)) (inner : Expr m d) (other : i ≠ slot) :
    rootEnvironment slot inner i = .var (survivingSlot m slot i other) := by
  unfold rootEnvironment
  rw [spliceEnvironment_other _ _ _ other]
  rfl

private theorem distinct_code (outer : Expr (n+2) d) (first later : Fin (n+2))
    (ordered : first.val < later.val) (lr : first ≠ later) (rl : later ≠ first)
    (left : Expr m d) (right : Expr k d) :
    replace (spliceEnvironment (survivingSlot m first later rl) right)
        (replace (rootEnvironment first left) outer) =
      replace (fun i => .var (Fin.cast (two_root_size n m k) i))
        (replace (spliceEnvironment (survivingSlot k later first lr) left)
          (replace (rootEnvironment later right) outer)) := by
  let leftSlot := survivingSlot k later first lr
  let rightSlot := survivingSlot m first later rl
  let rename : Fin (n+k+m) → Expr (n+m+k) d := fun i => .var (Fin.cast (two_root_size n m k) i)
  change replace (spliceEnvironment rightSlot right) (replace (rootEnvironment first left) outer) =
    replace rename (replace (spliceEnvironment leftSlot left) (replace (rootEnvironment later right) outer))
  simp only [BoundSides.replace_compose]
  apply congrArg (fun env => replace env outer)
  funext i
  by_cases atFirst : i = first
  · subst i
    rw [rootEnvironment_here, rootEnvironment_other _ _ _ lr, BoundSides.replace_compose]
    change replace (fun j => spliceEnvironment rightSlot right (insertedSlot first j)) left =
      replace rename (spliceEnvironment leftSlot left leftSlot)
    rw [spliceEnvironment_here, BoundSides.replace_compose]
    apply congrArg (fun env => replace env left)
    funext j
    rw [spliceEnvironment_other _ _ _ (inserted_ne_surviving first later rl j)]
    change Expr.var (spliceOuterIndex k (survivingSlot m first later rl) (insertedSlot first j)
      (inserted_ne_surviving first later rl j)) =
      Expr.var (Fin.cast (two_root_size n m k) (spliceInnerIndex (survivingSlot k later first lr) j))
    rw [left_block_index first later ordered lr rl]
  · by_cases atLater : i = later
    · subst i
      rw [rootEnvironment_other _ _ _ rl, rootEnvironment_here]
      change spliceEnvironment rightSlot right rightSlot =
        replace (fun i => replace rename (spliceEnvironment leftSlot left i))
          (replace (fun j => .var (insertedSlot later j)) right)
      rw [spliceEnvironment_here, BoundSides.replace_compose]
      apply congrArg (fun env => replace env right)
      funext j
      change Expr.var (spliceInnerIndex rightSlot j) =
        replace rename (spliceEnvironment leftSlot left (insertedSlot later j))
      rw [spliceEnvironment_other _ _ _ (inserted_ne_surviving later first lr j)]
      change Expr.var (spliceInnerIndex (survivingSlot m first later rl) j) =
        Expr.var (Fin.cast (two_root_size n m k)
          (spliceOuterIndex m (survivingSlot k later first lr) (insertedSlot later j)
            (inserted_ne_surviving later first lr j)))
      rw [right_block_index first later ordered lr rl]
    · rw [rootEnvironment_other _ _ _ atFirst, rootEnvironment_other _ _ _ atLater]
      change spliceEnvironment rightSlot right (survivingSlot m first i atFirst) =
        replace rename (spliceEnvironment leftSlot left (survivingSlot k later i atLater))
      rw [spliceEnvironment_other _ _ _ (surviving_ne m first i later atFirst rl atLater),
        spliceEnvironment_other _ _ _ (surviving_ne k later i first atLater lr atFirst)]
      change Expr.var (spliceOuterIndex k (survivingSlot m first later rl) (survivingSlot m first i atFirst)
        (surviving_ne m first i later atFirst rl atLater)) =
        Expr.var (Fin.cast (two_root_size n m k)
          (spliceOuterIndex m (survivingSlot k later first lr) (survivingSlot k later i atLater)
            (surviving_ne k later i first atLater lr atFirst)))
      rw [other_root_index first later i ordered lr rl atFirst atLater]

private theorem rootEnvironment_typed (slot : Fin (n+2)) {inner : Expr m d}
    (typed : Typed inner) (i : Fin (n+2)) : Typed (rootEnvironment slot inner i) :=
  (spliceEnvironment_typed slot typed i).replaceTerms _ (fun j => .var (Fin.cast (Nat.succ_add n m) j))

private theorem root_recast (code : Expr (n+2) d) (typed : Typed code)
    (outer : Fin (n+2) → Term Γ d .nat) (slot : Fin (n+2))
    (innerCode : Expr m d) (innerTyped : Typed innerCode) (inner : Fin m → Term Γ d .nat) :
    Term.natOp (replace (rootEnvironment slot innerCode) code)
      (typed.replaceTerms _ (rootEnvironment_typed slot innerTyped)) (rootArgs outer slot inner) =
      spliceNative code typed outer slot innerCode innerTyped inner := by
  let splicedCode := replace (spliceEnvironment slot innerCode) code
  let splicedTyped : Typed splicedCode := typed.replaceTerms _ (spliceEnvironment_typed slot innerTyped)
  let splicedArgs := spliceArgs outer slot inner
  change _ = Term.natOp splicedCode splicedTyped splicedArgs
  rw [← native_recast (Nat.succ_add n m) splicedCode splicedTyped splicedArgs]
  apply native_eq
  · exact (BoundSides.replace_compose code (spliceEnvironment slot innerCode)
      (fun i => .var (Fin.cast (Nat.succ_add n m) i))).symm
  · rfl

private theorem splice_splice_ordered (code : Expr (n+2) d) (typed : Typed code)
    (outer : Fin (n+2) → Term Γ d .nat) (first later : Fin (n+2)) (ordered : first.val < later.val)
    (leftCode : Expr m d) (leftTyped : Typed leftCode) (left : Fin m → Term Γ d .nat)
    (rightCode : Expr k d) (rightTyped : Typed rightCode) (right : Fin k → Term Γ d .nat)
    (chosenFirst : outer first = .natOp leftCode leftTyped left)
    (chosenLater : outer later = .natOp rightCode rightTyped right) :
    ∃ join : Term Γ d .nat,
      SpliceStep (spliceNative code typed outer first leftCode leftTyped left) join ∧
      SpliceStep (spliceNative code typed outer later rightCode rightTyped right) join := by
  have lr : first ≠ later := fun same => (Nat.ne_of_lt ordered) (congrArg Fin.val same)
  have rl : later ≠ first := fun same => lr same.symm
  let leftSlot := survivingSlot k later first lr
  let rightSlot := survivingSlot m first later rl
  let firstCode := replace (rootEnvironment first leftCode) code
  let firstTyped : Typed firstCode := typed.replaceTerms _ (rootEnvironment_typed first leftTyped)
  let firstArgs := rootArgs outer first left
  let laterCode := replace (rootEnvironment later rightCode) code
  let laterTyped : Typed laterCode := typed.replaceTerms _ (rootEnvironment_typed later rightTyped)
  let laterArgs := rootArgs outer later right
  let leftJoin := spliceNative (n := n+m) firstCode firstTyped firstArgs rightSlot rightCode rightTyped right
  let rightJoin := spliceNative (n := n+k) laterCode laterTyped laterArgs leftSlot leftCode leftTyped left
  have same : leftJoin = rightJoin := by
    let rightJoinCode := replace (spliceEnvironment leftSlot leftCode) laterCode
    let rightJoinTyped : Typed rightJoinCode :=
      laterTyped.replaceTerms _ (spliceEnvironment_typed leftSlot leftTyped)
    let rightJoinArgs := spliceArgs laterArgs leftSlot left
    change leftJoin = Term.natOp rightJoinCode rightJoinTyped rightJoinArgs
    rw [← native_recast (two_root_size n m k) rightJoinCode rightJoinTyped rightJoinArgs]
    unfold leftJoin spliceNative
    apply native_eq
    · exact distinct_code code first later ordered lr rl leftCode rightCode
    · exact distinct_args outer first later ordered lr rl left right
  refine ⟨leftJoin, ?_, ?_⟩
  · rw [← root_recast code typed outer first leftCode leftTyped left]
    exact .splice firstCode firstTyped firstArgs rightSlot rightCode rightTyped right
      ((rootArgs_surviving outer first left later rl).trans chosenLater)
  · rw [same, ← root_recast code typed outer later rightCode rightTyped right]
    exact .splice laterCode laterTyped laterArgs leftSlot leftCode leftTyped left
      ((rootArgs_surviving outer later right first lr).trans chosenFirst)

/-- Splices at distinct root slots form a local diamond, also when one
    of the inserted native operations has no arguments. -/
theorem splice_splice_distinct (code : Expr (n+2) d) (typed : Typed code)
    (outer : Fin (n+2) → Term Γ d .nat) (first later : Fin (n+2)) (different : first ≠ later)
    (leftCode : Expr m d) (leftTyped : Typed leftCode) (left : Fin m → Term Γ d .nat)
    (rightCode : Expr k d) (rightTyped : Typed rightCode) (right : Fin k → Term Γ d .nat)
    (chosenFirst : outer first = .natOp leftCode leftTyped left)
    (chosenLater : outer later = .natOp rightCode rightTyped right) :
    ∃ join : Term Γ d .nat,
      SpliceStep (spliceNative code typed outer first leftCode leftTyped left) join ∧
      SpliceStep (spliceNative code typed outer later rightCode rightTyped right) join := by
  rcases slot_order different with firstBefore | laterBefore
  · exact splice_splice_ordered code typed outer first later firstBefore
      leftCode leftTyped left rightCode rightTyped right chosenFirst chosenLater
  · obtain ⟨join, rightStep, leftStep⟩ := splice_splice_ordered code typed outer later first laterBefore
      rightCode rightTyped right leftCode leftTyped left chosenLater chosenFirst
    exact ⟨join, leftStep, rightStep⟩

end NatCubical.SimpleFunctions
