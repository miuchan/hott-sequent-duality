import CubicalSignatureAdaptiveRoofNerves

namespace NatCubical.Glue.Sections.SignatureSimplicialOrdinals

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve

theorem ext {m n : Nat} {f g : OrdinalMap m n} (same : ∀ i, f.value i = g.value i) : f = g := by
  cases f
  cases g
  cases funext same
  rfl

theorem strict_of_injective {m n : Nat} (f : OrdinalMap m n) (injective : Function.Injective f.value)
    {i j : Fin (m+1)} (lt : i < j) : f.value i < f.value j := by
  have le := f.mono (Fin.le_of_lt lt)
  have ne : (f.value i).val ≠ (f.value j).val := fun same => Fin.ne_of_lt lt (injective (Fin.ext same))
  exact Nat.lt_of_le_of_ne le ne

/-- An injective ordinal map cannot move a vertex below its original
    position. In particular its source cannot be longer than its target. -/
theorem index_le {m n : Nat} (f : OrdinalMap m n) (injective : Function.Injective f.value)
    (i : Fin (m+1)) : i.val ≤ (f.value i).val := by
  generalize hi : i.val = k
  induction k generalizing i with
  | zero => omega
  | succ k previous =>
    let j : Fin (m+1) := ⟨k, by omega⟩
    have step := strict_of_injective f injective (i := j) (j := i) (by change k < i.val; omega)
    have smaller := previous j rfl
    change (f.value j).val < (f.value i).val at step
    omega

theorem length_le {m n : Nat} (f : OrdinalMap m n) (injective : Function.Injective f.value) : m ≤ n := by
  have comparison := index_le f injective (Fin.last m)
  have upper := (f.value (Fin.last m)).isLt
  change m ≤ (f.value (Fin.last m)).val at comparison
  omega

/-- A surjective monotone map admits a section containing any prescribed
    choices of preimages at different target vertices. -/
def sectionOf {m n : Nat} (f : OrdinalMap m n) (pick : ∀ j, {i // f.value i = j}) : OrdinalMap n m where
  value j := (pick j).val
  mono {a b} ab := by
    by_cases same : a = b
    · subst b
      exact Fin.le_refl _
    · have lt : a < b := Nat.lt_of_le_of_ne ab (fun equal => same (Fin.ext equal))
      by_cases reverse : (pick b).val < (pick a).val
      · have backward := f.mono (Fin.le_of_lt reverse)
        rw [(pick b).property, (pick a).property] at backward
        exact False.elim ((Nat.not_le_of_gt lt) backward)
      · exact Nat.le_of_not_gt reverse

theorem sectionOf_comp {m n : Nat} (f : OrdinalMap m n) (pick : ∀ j, {i // f.value i = j}) :
    (sectionOf f pick).comp f = OrdinalMap.identity n :=
  ext fun j => (pick j).property

noncomputable def chooseSection {m n : Nat} (f : OrdinalMap m n) (onto : Function.Surjective f.value) : OrdinalMap n m :=
  sectionOf f (fun j => ⟨Classical.choose (onto j), Classical.choose_spec (onto j)⟩)

theorem chooseSection_comp {m n : Nat} (f : OrdinalMap m n) (onto : Function.Surjective f.value) :
    (chooseSection f onto).comp f = OrdinalMap.identity n :=
  sectionOf_comp f _

theorem chooseSection_read {m n : Nat} (f : OrdinalMap m n) (onto : Function.Surjective f.value) (j : Fin (n+1)) :
    f.value ((chooseSection f onto).value j) = j :=
  congrArg (fun g : OrdinalMap n n => g.value j) (chooseSection_comp f onto)

theorem length_le_of_surjective {m n : Nat} (f : OrdinalMap m n) (onto : Function.Surjective f.value) : n ≤ m :=
  length_le (chooseSection f onto) (fun {_ _} same =>
    (chooseSection_read f onto _).symm.trans ((congrArg f.value same).trans (chooseSection_read f onto _)))

private noncomputable def chooseTwo {m n : Nat} (f : OrdinalMap m n) (onto : Function.Surjective f.value)
    (i j : Fin (m+1)) (k : Fin (n+1)) : {x // f.value x = k} :=
  if hi : f.value i = k then ⟨i, hi⟩
  else if hj : f.value j = k then ⟨j, hj⟩
  else ⟨Classical.choose (onto k), Classical.choose_spec (onto k)⟩

noncomputable def chooseSectionAt {m n : Nat} (f : OrdinalMap m n) (onto : Function.Surjective f.value)
    (i j : Fin (m+1)) : OrdinalMap n m := sectionOf f (chooseTwo f onto i j)

theorem chooseSectionAt_comp {m n : Nat} (f : OrdinalMap m n) (onto : Function.Surjective f.value)
    (i j : Fin (m+1)) : (chooseSectionAt f onto i j).comp f = OrdinalMap.identity n := sectionOf_comp f _

theorem chooseSectionAt_first {m n : Nat} (f : OrdinalMap m n) (onto : Function.Surjective f.value)
    (i j : Fin (m+1)) : (chooseSectionAt f onto i j).value (f.value i) = i := by
  simp [chooseSectionAt, sectionOf, chooseTwo]

theorem chooseSectionAt_second {m n : Nat} (f : OrdinalMap m n) (onto : Function.Surjective f.value)
    {i j : Fin (m+1)} (different : f.value i ≠ f.value j) :
    (chooseSectionAt f onto i j).value (f.value j) = j := by
  simp [chooseSectionAt, sectionOf, chooseTwo, different]

/-- Two surjective monotone maps with the same equivalence classes
    have the same finite ordinal as codomain and name the same map. -/
theorem sameFibres {m p q : Nat} (f : OrdinalMap m p) (g : OrdinalMap m q)
    (ontoF : Function.Surjective f.value) (ontoG : Function.Surjective g.value)
    (same : ∀ i j, f.value i = f.value j ↔ g.value i = g.value j) : p = q ∧ HEq f g := by
  let forward := (chooseSection f ontoF).comp g
  let backward := (chooseSection g ontoG).comp f
  have readsForward (i : Fin (m+1)) : forward.value (f.value i) = g.value i :=
    (same _ _).mp (chooseSection_read f ontoF (f.value i))
  have readsBackward (i : Fin (m+1)) : backward.value (g.value i) = f.value i :=
    (same _ _).mpr (chooseSection_read g ontoG (g.value i))
  have splitForward (i : Fin (p+1)) : backward.value (forward.value i) = i :=
    (readsBackward ((chooseSection f ontoF).value i)).trans (chooseSection_read f ontoF i)
  have splitBackward (i : Fin (q+1)) : forward.value (backward.value i) = i :=
    (readsForward ((chooseSection g ontoG).value i)).trans (chooseSection_read g ontoG i)
  have inclForward : Function.Injective forward.value := fun a b same =>
    (splitForward a).symm.trans ((congrArg backward.value same).trans (splitForward b))
  have inclBackward : Function.Injective backward.value := fun a b same =>
    (splitBackward a).symm.trans ((congrArg forward.value same).trans (splitBackward b))
  have len := Nat.le_antisymm (length_le forward inclForward) (length_le backward inclBackward)
  refine ⟨len, ?_⟩
  cases len
  apply heq_of_eq
  apply ext
  intro i
  have upper := index_le forward inclForward (f.value i)
  have lower := index_le backward inclBackward (g.value i)
  rw [readsForward] at upper
  rw [readsBackward] at lower
  exact Fin.ext (Nat.le_antisymm upper lower)

/-- The degeneracy that identifies a vertex with its successor. -/
def collapse {n : Nat} (atVertex : Fin (n+1)) : OrdinalMap (n+1) n where
  value i := ⟨if i.val ≤ atVertex.val then i.val else i.val - 1, by
    split <;> omega⟩
  mono {a b} le := by
    change a.val ≤ b.val at le
    change (if a.val ≤ atVertex.val then a.val else a.val - 1) ≤
      (if b.val ≤ atVertex.val then b.val else b.val - 1)
    split <;> split <;> omega

/-- The section of `collapse` that omits the second of the two vertices. -/
def skip {n : Nat} (atVertex : Fin (n+1)) : OrdinalMap n (n+1) where
  value i := ⟨if i.val ≤ atVertex.val then i.val else i.val + 1, by
    split <;> omega⟩
  mono {a b} le := by
    change a.val ≤ b.val at le
    change (if a.val ≤ atVertex.val then a.val else a.val + 1) ≤
      (if b.val ≤ atVertex.val then b.val else b.val + 1)
    split <;> split <;> omega

theorem skip_collapse {n : Nat} (atVertex : Fin (n+1)) : (skip atVertex).comp (collapse atVertex) = OrdinalMap.identity n := by
  apply ext
  intro i
  apply Fin.ext
  change (if (if i.val ≤ atVertex.val then i.val else i.val + 1) ≤ atVertex.val then
    (if i.val ≤ atVertex.val then i.val else i.val + 1) else
    (if i.val ≤ atVertex.val then i.val else i.val + 1) - 1) = i.val
  split <;> (try split) <;> omega

theorem collapse_onto {n : Nat} (atVertex : Fin (n+1)) : Function.Surjective (collapse atVertex).value :=
  fun i => ⟨(skip atVertex).value i, congrArg (fun f : OrdinalMap n n => f.value i) (skip_collapse atVertex)⟩

theorem collapse_factor {m n : Nat} (f : OrdinalMap (m+1) n) (atVertex : Fin (m+1))
    (same : f.value atVertex.castSucc = f.value atVertex.succ) :
    (collapse atVertex).comp ((skip atVertex).comp f) = f := by
  apply ext
  intro i
  change f.value ((skip atVertex).value ((collapse atVertex).value i)) = f.value i
  have pos : ((skip atVertex).value ((collapse atVertex).value i)).val =
      if i.val = atVertex.val + 1 then atVertex.val else i.val := by
    change (if (if i.val ≤ atVertex.val then i.val else i.val - 1) ≤ atVertex.val then
      (if i.val ≤ atVertex.val then i.val else i.val - 1) else
      (if i.val ≤ atVertex.val then i.val else i.val - 1) + 1) = _
    split <;> (try split) <;> (try split) <;> omega
  by_cases onCollapsed : i.val = atVertex.val + 1
  · have left : (skip atVertex).value ((collapse atVertex).value i) = atVertex.castSucc := Fin.ext (by simpa [onCollapsed] using pos)
    have right : i = atVertex.succ := Fin.ext onCollapsed
    exact (congrArg f.value left).trans (same.trans (congrArg f.value right).symm)
  · exact congrArg f.value (Fin.ext (by simpa [onCollapsed] using pos))

theorem repeated_adjacent {m n : Nat} (f : OrdinalMap (m+1) n) (fails : ¬ Function.Injective f.value) :
    ∃ k : Fin (m+1), f.value k.castSucc = f.value k.succ := by
  by_cases found : ∃ k : Fin (m+1), f.value k.castSucc = f.value k.succ
  · exact found
  · apply False.elim
    apply fails
    intro a b same
    by_cases equal : a = b
    · exact equal
    · have separated : ∀ {i j : Fin (m+2)}, i < j → f.value i ≠ f.value j := by
        intro i j lt echo
        have order : i.val < j.val := lt
        let k : Fin (m+1) := ⟨i.val, by have := j.isLt; omega⟩
        have left : k.castSucc = i := rfl
        have middle : i ≤ k.succ := by change i.val ≤ i.val + 1; omega
        have right : k.succ ≤ j := by change i.val + 1 ≤ j.val; omega
        apply found
        refine ⟨k, ?_⟩
        rw [left]
        exact Fin.le_antisymm (f.mono middle) (Nat.le_trans (f.mono right) (Fin.le_of_eq echo.symm))
      have positions : a.val ≠ b.val := fun same => equal (Fin.ext same)
      by_cases less : a.val < b.val
      · exact False.elim (separated less same)
      · have greater : b.val < a.val := by omega
        exact False.elim (separated greater same.symm)

structure Factorization {m n : Nat} (f : OrdinalMap m n) where
  length : Nat
  image : OrdinalMap m length
  inclusion : OrdinalMap length n
  image_onto : Function.Surjective image.value
  inclusion_injective : Function.Injective inclusion.value
  factors : image.comp inclusion = f

/-- The actual finite ordinal map factors as a surjection followed by
    an order embedding. Each recursion removes one repeated vertex. -/
noncomputable def factor {m n : Nat} (f : OrdinalMap m n) : Factorization f := by
  classical
  induction m with
  | zero =>
    refine ⟨0, OrdinalMap.identity 0, f, fun x => ⟨x, rfl⟩, ?_, rfl⟩
    intro a b _
    exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  | succ m recurse =>
    by_cases injective : Function.Injective f.value
    · exact ⟨m+1, OrdinalMap.identity _, f, fun x => ⟨x, rfl⟩, injective, rfl⟩
    · let repeated := repeated_adjacent f injective
      let atVertex := Classical.choose repeated
      let previous := recurse ((skip atVertex).comp f)
      exact ⟨previous.length, (collapse atVertex).comp previous.image, previous.inclusion,
        previous.image_onto.comp (collapse_onto atVertex), previous.inclusion_injective,
        (congrArg (OrdinalMap.comp (collapse atVertex)) previous.factors).trans
          (collapse_factor f atVertex (Classical.choose_spec repeated))⟩

end NatCubical.Glue.Sections.SignatureSimplicialOrdinals
