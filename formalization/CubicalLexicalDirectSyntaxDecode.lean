import CubicalLexicalDirectFormationRank
import Init.Data.Nat.Sqrt.Lemmas

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.SyntaxKey

open BoundSides (Dimension)

private def splitPair (value : Nat) : Option (Nat × Nat) :=
  let total := value.sqrt
  let left := value - total * total
  if left ≤ total then some (left, total - left) else none

private theorem sqrt_at_offset (total offset : Nat) (bound : offset ≤ total) :
    (total * total + offset).sqrt = total := by
  let value := total * total + offset
  let guess := value.sqrt
  have lower : guess * guess ≤ value := Nat.sqrt_le value
  have upper : value < (guess + 1) * (guess + 1) := Nat.lt_succ_sqrt value
  have shell : value < (total + 1) * (total + 1) := by
    dsimp [value]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  change guess = total
  apply Nat.le_antisymm
  · refine Nat.le_of_not_gt fun tooLarge => ?_
    have squares := Nat.mul_le_mul tooLarge tooLarge
    exact Nat.not_lt_of_ge (Nat.le_trans squares lower) shell
  · refine Nat.le_of_not_gt fun tooSmall => ?_
    have squares := Nat.mul_le_mul tooSmall tooSmall
    have before : total * total ≤ value := Nat.le_add_right _ _
    exact Nat.not_lt_of_ge (Nat.le_trans squares before) upper

private theorem splitPair_encode (left right : Nat) :
    splitPair ((left + right) * (left + right) + left) = some (left, right) := by
  unfold splitPair
  rw [sqrt_at_offset (left + right) left (by omega)]
  dsimp only
  have offset : (left + right) * (left + right) + left - (left + right) * (left + right) = left := by omega
  rw [offset, ite_eq_left (Nat.le_add_right _ _)]
  congr 2
  omega

private theorem child_number_lt (left right : Tree) :
    left.number < (Tree.fork left right).number ∧ right.number < (Tree.fork left right).number := by
  let total := left.number + right.number
  have bound : total ≤ total * total := by
    by_cases zero : total = 0
    · simp [zero]
    · have positive : 1 ≤ total := by omega
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left total positive
  change left.number < 2 * (total * total + left.number) + 1 ∧
    right.number < 2 * (total * total + left.number) + 1
  dsimp [total] at bound ⊢
  omega

private def readTree : Nat → Nat → Option Tree
  | 0, _ => none
  | fuel + 1, key =>
    if key % 2 = 0 then some (.atom (key / 2)) else do
      let (left, right) ← splitPair (key / 2)
      return .fork (← readTree fuel left) (← readTree fuel right)

private theorem readTree_number (tree : Tree) {fuel : Nat} (enough : tree.number < fuel) :
    readTree fuel tree.number = some tree := by
  induction tree generalizing fuel with
  | atom value =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp [readTree, Tree.number]
  | fork left right readLeft readRight =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have bounds := child_number_lt left right
      let pairCode := (left.number + right.number) * (left.number + right.number) + left.number
      have parity : (2 * pairCode + 1) % 2 ≠ 0 := by omega
      have quotient : (2 * pairCode + 1) / 2 = pairCode := by omega
      have split : splitPair pairCode = some (left.number, right.number) := splitPair_encode _ _
      change (if (2 * pairCode + 1) % 2 = 0 then _ else
        do
          let (before, after) ← splitPair ((2 * pairCode + 1) / 2)
          return Tree.fork (← readTree fuel before) (← readTree fuel after)) = _
      rw [ite_eq_right parity, quotient, split]
      simp [readLeft (by omega : left.number < fuel), readRight (by omega : right.number < fuel)]

/-- Read a numeric key and reject every value outside the range of the tree encoding. -/
def Tree.decode (key : Nat) : Option Tree := do
  let tree ← readTree (key + 1) key
  if tree.number = key then some tree else none

theorem Tree.decode_number (tree : Tree) : decode tree.number = some tree := by
  simp [decode, readTree_number tree (Nat.lt_succ_self _)]

theorem Tree.decode_exact {key : Nat} {tree : Tree} :
    decode key = some tree ↔ key = tree.number := by
  constructor
  · unfold decode
    cases readTree (key + 1) key with
    | none => simp
    | some candidate =>
      change (if candidate.number = key then some candidate else none) = some tree → _
      split
      · intro same
        exact (Option.some.inj same ▸ ‹candidate.number = key›).symm
      · simp
  · rintro rfl
    exact decode_number tree

@[match_pattern] private def key0 (tag : Nat) : Tree :=
  .fork (.atom tag) (.atom 0)

@[match_pattern] private def key1 (tag : Nat) (first : Tree) : Tree :=
  .fork (.atom tag) (.fork first (.atom 0))

@[match_pattern] private def key2 (tag : Nat) (first second : Tree) : Tree :=
  .fork (.atom tag) (.fork first (.fork second (.atom 0)))

@[match_pattern] private def key3 (tag : Nat) (first second third : Tree) : Tree :=
  .fork (.atom tag) (.fork first (.fork second (.fork third (.atom 0))))

@[match_pattern] private def key5 (tag : Nat) (first second third fourth fifth : Tree) : Tree :=
  .fork (.atom tag) (.fork first (.fork second (.fork third (.fork fourth (.fork fifth (.atom 0))))))

@[local simp] private theorem node0 (tag : Nat) : node tag [] = key0 tag := rfl
@[local simp] private theorem node1 (tag : Nat) (first : Tree) : node tag [first] = key1 tag first := rfl
@[local simp] private theorem node2 (tag : Nat) (first second : Tree) : node tag [first, second] = key2 tag first second := rfl
@[local simp] private theorem node3 (tag : Nat) (first second third : Tree) :
    node tag [first, second, third] = key3 tag first second third := rfl
@[local simp] private theorem node5 (tag : Nat) (first second third fourth fifth : Tree) :
    node tag [first, second, third, fourth, fifth] = key5 tag first second third fourth fifth := rfl

private def dimensionOfTree (d : Nat) : Tree → Option (Dimension d)
  | key0 0 => some .bottom
  | key0 1 => some .top
  | key2 2 (.atom index) (.atom 0) => if within : index < d then some (.literal ⟨index, within⟩ false) else none
  | key2 2 (.atom index) (.atom 1) => if within : index < d then some (.literal ⟨index, within⟩ true) else none
  | key2 3 left right => return .meet (← dimensionOfTree d left) (← dimensionOfTree d right)
  | key2 4 left right => return .join (← dimensionOfTree d left) (← dimensionOfTree d right)
  | _ => none

private theorem dimensionOfTree_roundTrip (term : Dimension d) :
    dimensionOfTree d (dimensionTree term) = some term := by
  induction term with
  | literal index sign =>
    cases sign
    · change dimensionOfTree d (key2 2 (.atom index.val) (.atom 0)) = _
      simp [key2, dimensionOfTree, index.isLt]
    · change dimensionOfTree d (key2 2 (.atom index.val) (.atom 1)) = _
      simp [key2, dimensionOfTree, index.isLt]
  | _ => simp_all [dimensionTree, key0, key2, dimensionOfTree]

mutual
  private def typeOfTree : (n d : Nat) → Tree → Option (LexicalType n d)
    | _, _, key1 0 (.atom label) => some (.name label)
    | n, d, key2 1 domain codomain => return .pi (← typeOfTree n d domain) (← typeOfTree (n + 1) d codomain)
    | n, d, key2 2 domain codomain => return .sigma (← typeOfTree n d domain) (← typeOfTree (n + 1) d codomain)
    | n, d, key3 3 family lower upper =>
      return .path (← typeOfTree n (d + 1) family) (← termOfTree n d lower) (← termOfTree n d upper)
    | _, _, _ => none
  termination_by structural _ _ tree => tree

  private def termOfTree : (n d : Nat) → Tree → Option (LexicalTerm n d)
    | _, _, key1 0 (.atom label) => some (.name label)
    | n, _, key1 1 (.atom index) => if within : index < n then some (.variable ⟨index, within⟩) else none
    | n, d, key1 2 body => return .lambda (← termOfTree (n + 1) d body)
    | n, d, key2 3 fn arg => return .apply (← termOfTree n d fn) (← termOfTree n d arg)
    | n, d, key2 4 left right => return .pair (← termOfTree n d left) (← termOfTree n d right)
    | n, d, key1 5 body => return .first (← termOfTree n d body)
    | n, d, key1 6 body => return .second (← termOfTree n d body)
    | n, d, key1 7 body => return .pathAbstract (← termOfTree n (d + 1) body)
    | n, d, key2 8 path position => return .pathApply (← termOfTree n d path) (← dimensionOfTree d position)
    | n, d, key2 9 base part => return .glue (← termOfTree n d base) (← termOfTree n d part)
    | n, d, key1 10 body => return .unglue (← termOfTree n d body)
    | n, d, key2 11 type body => return .annotate (← typeOfTree n d type) (← termOfTree n d body)
    | n, d, key3 12 family cap walls =>
      return .compose (← typeOfTree n (d + 1) family) (← termOfTree n d cap) (← wallsOfTree n d walls)
    | _, _, _ => none
  termination_by structural _ _ tree => tree

  private def wallsOfTree : (n d : Nat) → Tree → Option (LexicalWalls n d)
    | _, _, key0 0 => some .empty
    | n, d, key3 1 guard line rest =>
      return .extend (← dimensionOfTree d guard) (← termOfTree n (d + 1) line) (← wallsOfTree n d rest)
    | _, _, _ => none
  termination_by structural _ _ tree => tree
end

private theorem lexical_roundTrip :
    (∀ {n d} (term : LexicalType n d), typeOfTree n d (typeTree term) = some term) ∧
    (∀ {n d} (term : LexicalTerm n d), termOfTree n d (termTree term) = some term) ∧
    (∀ {n d} (term : LexicalWalls n d), wallsOfTree n d (wallsTree term) = some term) := by
  let types := fun n d (term : LexicalType n d) => typeOfTree n d (typeTree term) = some term
  let terms := fun n d (term : LexicalTerm n d) => termOfTree n d (termTree term) = some term
  let walls := fun n d (term : LexicalWalls n d) => wallsOfTree n d (wallsTree term) = some term
  refine ⟨?_, ?_, ?_⟩
  all_goals
    first
    | apply LexicalType.rec (motive_1 := types) (motive_2 := terms) (motive_3 := walls)
    | apply LexicalTerm.rec (motive_1 := types) (motive_2 := terms) (motive_3 := walls)
    | apply LexicalWalls.rec (motive_1 := types) (motive_2 := terms) (motive_3 := walls)
  all_goals
    intros
    dsimp only [types, terms, walls] at *
    simp_all [typeTree, termTree, wallsTree, key0, key1, key2, key3, typeOfTree, termOfTree, wallsOfTree,
      dimensionOfTree_roundTrip]

private def exprOfTree : (kind : Kind) → (n d : Nat) → Tree → Option (Expr kind n d)
  | _, _, _, key1 0 (.atom label) => some (.name label)
  | kind, n, d, key2 1 domain codomain => return .pi (← exprOfTree kind n d domain) (← exprOfTree kind (n + 1) d codomain)
  | kind, n, d, key2 2 domain codomain => return .sigma (← exprOfTree kind n d domain) (← exprOfTree kind (n + 1) d codomain)
  | kind, n, d, key3 3 family lower upper =>
    return .path (← exprOfTree kind n (d + 1) family) (← termOfTree n d lower) (← termOfTree n d upper)
  | .code, n, d, key2 4 term (.atom meaning) => return .observe (← termOfTree n d term) meaning
  | .code, n, d, key1 5 term => return .quote (← exprOfTree .formation n d term)
  | .formation, n, d, key1 6 term => return .decode (← exprOfTree .code n d term)
  | .formation, n, d, key5 7 guard base part forward (.atom extension) =>
    return .glue (← dimensionOfTree d guard) (← exprOfTree .formation n d base)
      (← exprOfTree .formation n d part) (← termOfTree n d forward) extension
  | _, _, _, _ => none
termination_by structural _ _ _ tree => tree

private theorem exprOfTree_roundTrip (term : Expr kind n d) :
    exprOfTree kind n d (exprTree term) = some term := by
  induction term <;> simp_all [exprTree, key1, key2, key3, key5, exprOfTree, lexical_roundTrip.2.1, dimensionOfTree_roundTrip]

/-- Decode the actual formation rank at a specified scope and sort. -/
def decodeExprNumber (kind : Kind) (n d key : Nat) : Option (Expr kind n d) := do
  let keyTree ← Tree.decode key
  let key3 _ _ _ body := keyTree | none
  let expr ← exprOfTree kind n d body
  if exprNumber expr = key then some expr else none

theorem decodeExprNumber_encode (term : Expr kind n d) :
    decodeExprNumber kind n d (exprNumber term) = some term := by
  unfold decodeExprNumber
  rw [show Tree.decode (exprNumber term) = some (node _ [.atom n, .atom d, exprTree term]) from
    Tree.decode_number _]
  simp [key3, exprOfTree_roundTrip]

theorem decodeExprNumber_exact {term : Expr kind n d} :
    decodeExprNumber kind n d key = some term ↔ key = exprNumber term := by
  constructor
  · unfold decodeExprNumber
    cases Tree.decode key with
    | none => simp
    | some tree =>
      simp only [Bind.bind, Option.bind]
      split
      · rename_i tag _ _ body
        cases exprOfTree kind n d body with
        | none => simp
        | some candidate =>
          change (if exprNumber candidate = key then some candidate else none) = some term → _
          split
          · intro same
            exact (Option.some.inj same ▸ ‹exprNumber candidate = key›).symm
          · simp
      · simp
  · rintro rfl
    exact decodeExprNumber_encode term

/-- The outer key stores the scope and sort. With these fixed, a bounded
search may use the smaller body keys without changing the order. -/
def decodeExprBodyNumber (kind : Kind) (n d key : Nat) : Option (Expr kind n d) := do
  let tree ← Tree.decode key
  let expr ← exprOfTree kind n d tree
  if (exprTree expr).number = key then some expr else none

theorem decodeExprBodyNumber_encode (term : Expr kind n d) :
    decodeExprBodyNumber kind n d (exprTree term).number = some term := by
  simp [decodeExprBodyNumber, Tree.decode_number, exprOfTree_roundTrip]

theorem decodeExprBodyNumber_exact {term : Expr kind n d} :
    decodeExprBodyNumber kind n d key = some term ↔ key = (exprTree term).number := by
  constructor
  · intro chosen
    obtain ⟨_, _, reading⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨candidate, _, checked⟩ := Option.bind_eq_some_iff.mp reading
    split at checked
    · exact (Option.some.inj checked ▸ ‹(exprTree candidate).number = key›).symm
    · contradiction
  · rintro rfl
    exact decodeExprBodyNumber_encode term

private theorem square_lt {lower higher : Nat} (strict : lower < higher) :
    lower * lower < higher * higher :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left lower (Nat.le_of_lt strict))
    (Nat.mul_lt_mul_of_pos_right strict (Nat.zero_lt_of_lt strict))

private theorem fork_left_lt {before after : Tree} (fixed : Tree) (strict : before.number < after.number) :
    (before.fork fixed).number < (after.fork fixed).number := by
  have squares := square_lt (Nat.add_lt_add_right strict fixed.number)
  change 2 * ((before.number + fixed.number) * (before.number + fixed.number) + before.number) + 1 <
    2 * ((after.number + fixed.number) * (after.number + fixed.number) + after.number) + 1
  omega

private theorem fork_right_lt {before after : Tree} (fixed : Tree) (strict : before.number < after.number) :
    (fixed.fork before).number < (fixed.fork after).number := by
  have squares := square_lt (Nat.add_lt_add_left strict fixed.number)
  change 2 * ((fixed.number + before.number) * (fixed.number + before.number) + fixed.number) + 1 <
    2 * ((fixed.number + after.number) * (fixed.number + after.number) + fixed.number) + 1
  omega

private theorem exprNumber_lt_of_body_lt {before after : Expr kind n d}
    (strict : (exprTree before).number < (exprTree after).number) :
    exprNumber before < exprNumber after := by
  simp only [exprNumber, node3, key3]
  exact fork_right_lt _ (fork_right_lt _ (fork_right_lt _ (fork_left_lt _ strict)))

theorem exprNumber_lt_iff_body_lt (before after : Expr kind n d) :
    exprNumber before < exprNumber after ↔ (exprTree before).number < (exprTree after).number := by
  refine ⟨fun strict => ?_, exprNumber_lt_of_body_lt⟩
  rcases Nat.lt_trichotomy (exprTree before).number (exprTree after).number with lower | same | higher
  · exact lower
  · have keys : exprNumber before = exprNumber after := by
      simp only [exprNumber, node3, key3, Tree.number, same]
    exact (Nat.ne_of_lt strict keys).elim
  · exact (Nat.not_lt_of_ge (Nat.le_of_lt (exprNumber_lt_of_body_lt higher)) strict).elim

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.SyntaxKey
