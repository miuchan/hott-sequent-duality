import CubicalLexicalDirectAscriptionAliases

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open BoundSides (Dimension)

namespace SyntaxKey

private def pair (a b : Nat) : Nat :=
  let sum := a + b
  sum * sum + a

private theorem below_next_square (sum a : Nat) (within : a ≤ sum) :
    sum * sum + a < (sum + 1) * (sum + 1) := by
  rw [Nat.add_mul, Nat.mul_add]
  simp only [Nat.one_mul, Nat.mul_one]
  omega

/-- The sum determines the square shell. Within one shell the first
coordinate is the offset, and the sum then gives the second. -/
private theorem pair_inj {a b c d : Nat} (equal : pair a b = pair c d) : a = c ∧ b = d := by
  let s := a + b
  let t := c + d
  change s * s + a = t * t + c at equal
  have sums : s = t := by
    rcases Nat.lt_trichotomy s t with smaller | same | larger
    · have atNext : s + 1 ≤ t := smaller
      have bound := below_next_square s a (Nat.le_add_right a b)
      exact ((Nat.ne_of_lt (Nat.lt_of_lt_of_le bound
        (Nat.le_trans (Nat.mul_le_mul atNext atNext) (Nat.le_add_right _ c)))) equal).elim
    · exact same
    · have atNext : t + 1 ≤ s := larger
      have bound := below_next_square t c (Nat.le_add_right c d)
      exact ((Nat.ne_of_lt (Nat.lt_of_lt_of_le bound
        (Nat.le_trans (Nat.mul_le_mul atNext atNext) (Nat.le_add_right _ a)))) equal.symm).elim
  rw [sums] at equal
  have first := Nat.add_left_cancel equal
  change a + b = c + d at sums
  exact ⟨first, by omega⟩

/-- An unindexed tree records just written syntax, with no semantic
payload or proof certificate. -/
inductive Tree where
  | atom (value : Nat)
  | fork (left right : Tree)

def Tree.number : Tree → Nat
  | .atom value => 2 * value
  | .fork left right => 2 * pair left.number right.number + 1

theorem Tree.number_inj {first next : Tree} (equal : first.number = next.number) : first = next := by
  induction first generalizing next with
  | atom a =>
    cases next with
    | atom b =>
      simp only [number] at equal
      have same : a = b := by omega
      rw [same]
    | fork _ _ => simp only [number] at equal; omega
  | fork left right leftIH rightIH =>
    cases next with
    | atom _ => simp only [number] at equal; omega
    | fork nextLeft nextRight =>
      simp only [number] at equal
      have keys : pair left.number right.number = pair nextLeft.number nextRight.number := by omega
      obtain ⟨first, next⟩ := pair_inj keys
      rw [leftIH first, rightIH next]

private def children : List Tree → Tree
  | [] => .atom 0
  | item :: rest => .fork item (children rest)

private theorem children_inj {first next : List Tree} (same : children first = children next) : first = next := by
  induction first generalizing next with
  | nil => cases next <;> cases same <;> rfl
  | cons first rest ih =>
    cases next with
    | nil => cases same
    | cons next nextRest =>
      have parts := Tree.fork.inj same
      rw [parts.1, ih parts.2]

def node (tag : Nat) (nodes : List Tree) : Tree := .fork (.atom tag) (children nodes)

@[simp] theorem node_eq {firstTag nextTag : Nat} {first next : List Tree} :
    node firstTag first = node nextTag next ↔ firstTag = nextTag ∧ first = next := by
  constructor
  · intro same
    have parts := Tree.fork.inj same
    exact ⟨Tree.atom.inj parts.1, children_inj parts.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private def signValue (sign : Bool) : Nat := if sign then 1 else 0

@[simp] private theorem signValue_eq {left right : Bool} : signValue left = signValue right ↔ left = right := by
  cases left <;> cases right <;> decide

def dimensionTree : Dimension d → Tree
  | .bottom => node 0 []
  | .top => node 1 []
  | .literal index sign => node 2 [.atom index.val, .atom (signValue sign)]
  | .meet left right => node 3 [dimensionTree left, dimensionTree right]
  | .join left right => node 4 [dimensionTree left, dimensionTree right]

@[simp] theorem dimensionTree_eq (first next : Dimension d) : dimensionTree first = dimensionTree next ↔ first = next := by
  induction first generalizing next <;> cases next <;> simp_all [dimensionTree, Fin.val_inj]

mutual
  def typeTree : LexicalType n d → Tree
    | .name label => node 0 [.atom label]
    | .pi head tail => node 1 [typeTree head, typeTree tail]
    | .sigma head tail => node 2 [typeTree head, typeTree tail]
    | .path family lower upper => node 3 [typeTree family, termTree lower, termTree upper]

  def termTree : LexicalTerm n d → Tree
    | .name label => node 0 [.atom label]
    | .variable index => node 1 [.atom index.val]
    | .lambda body => node 2 [termTree body]
    | .apply fn arg => node 3 [termTree fn, termTree arg]
    | .pair first next => node 4 [termTree first, termTree next]
    | .first term => node 5 [termTree term]
    | .second term => node 6 [termTree term]
    | .pathAbstract body => node 7 [termTree body]
    | .pathApply term position => node 8 [termTree term, dimensionTree position]
    | .glue base part => node 9 [termTree base, termTree part]
    | .unglue term => node 10 [termTree term]
    | .annotate type term => node 11 [typeTree type, termTree term]
    | .compose family cap walls => node 12 [typeTree family, termTree cap, wallsTree walls]

  def wallsTree : LexicalWalls n d → Tree
    | .empty => node 0 []
    | .extend guard line rest => node 1 [dimensionTree guard, termTree line, wallsTree rest]
end

private theorem lexicalTrees_inj :
    (∀ {n d} (first next : LexicalType n d), typeTree first = typeTree next ↔ first = next) ∧
    (∀ {n d} (first next : LexicalTerm n d), termTree first = termTree next ↔ first = next) ∧
    (∀ {n d} (first next : LexicalWalls n d), wallsTree first = wallsTree next ↔ first = next) := by
  let types := fun (n d : Nat) (first : LexicalType n d) => ∀ second : LexicalType n d, typeTree first = typeTree second ↔ first = second
  let terms := fun (n d : Nat) (first : LexicalTerm n d) => ∀ second : LexicalTerm n d, termTree first = termTree second ↔ first = second
  let walls := fun (n d : Nat) (first : LexicalWalls n d) => ∀ second : LexicalWalls n d, wallsTree first = wallsTree second ↔ first = second
  refine ⟨?_, ?_, ?_⟩
  all_goals
    first
    | apply LexicalType.rec (motive_1 := types) (motive_2 := terms) (motive_3 := walls)
    | apply LexicalTerm.rec (motive_1 := types) (motive_2 := terms) (motive_3 := walls)
    | apply LexicalWalls.rec (motive_1 := types) (motive_2 := terms) (motive_3 := walls)
  all_goals
    intros
    dsimp only [types, terms, walls] at *
    intro second
    cases second <;> simp_all [typeTree, termTree, wallsTree, Fin.val_inj]

@[simp] theorem typeTree_eq (first next : LexicalType n d) : typeTree first = typeTree next ↔ first = next :=
  lexicalTrees_inj.1 first next

@[simp] theorem termTree_eq (first next : LexicalTerm n d) : termTree first = termTree next ↔ first = next :=
  lexicalTrees_inj.2.1 first next

@[simp] theorem wallsTree_eq (first next : LexicalWalls n d) : wallsTree first = wallsTree next ↔ first = next :=
  lexicalTrees_inj.2.2 first next

def exprTree : Expr kind n d → Tree
  | .name label => node 0 [.atom label]
  | .pi head tail => node 1 [exprTree head, exprTree tail]
  | .sigma head tail => node 2 [exprTree head, exprTree tail]
  | .path family lower upper => node 3 [exprTree family, termTree lower, termTree upper]
  | .observe term meaning => node 4 [termTree term, .atom meaning]
  | .quote type => node 5 [exprTree type]
  | .decode code => node 6 [exprTree code]
  | .glue guard base part forward extension => node 7 [dimensionTree guard, exprTree base, exprTree part, termTree forward, .atom extension]

@[simp] theorem exprTree_eq (first next : Expr kind n d) : exprTree first = exprTree next ↔ first = next := by
  induction first <;> cases next <;> simp_all [exprTree]

private def kindTag : Kind → Nat
  | .formation => 0
  | .code => 1

@[simp] private theorem kindTag_eq (first next : Kind) : kindTag first = kindTag next ↔ first = next := by
  cases first <;> cases next <;> simp [kindTag]

/-- Include the two scope sizes and the sort in the numeric key.
The computation is transparent on every constructor and payload. -/
def exprNumber {kind : Kind} {n d : Nat} (written : Expr kind n d) : Nat :=
  (node (kindTag kind) [.atom n, .atom d, exprTree written]).number

private theorem pair_lt_left {first next : Nat} (fixed : Nat) (less : next < first) :
    pair next fixed < pair first fixed := by
  have afterShell : (next + fixed + 1) * (next + fixed + 1) ≤ (first + fixed) * (first + fixed) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact Nat.lt_of_lt_of_le (below_next_square (next + fixed) next (Nat.le_add_right _ _))
    (Nat.le_trans afterShell (Nat.le_add_right _ _))

private theorem pair_lt_right {first next : Nat} (fixed : Nat) (less : next < first) :
    pair fixed next < pair fixed first := by
  have afterShell : (fixed + next + 1) * (fixed + next + 1) ≤ (fixed + first) * (fixed + first) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact Nat.lt_of_lt_of_le (below_next_square (fixed + next) fixed (Nat.le_add_right _ _))
    (Nat.le_trans afterShell (Nat.le_add_right _ _))

private theorem fork_number_lt_left {first next : Tree} (fixed : Tree) (less : next.number < first.number) :
    (Tree.fork next fixed).number < (Tree.fork first fixed).number := by
  have smaller := pair_lt_left fixed.number less
  simp only [Tree.number]
  omega

private theorem fork_number_lt_right {first next : Tree} (fixed : Tree) (less : next.number < first.number) :
    (Tree.fork fixed next).number < (Tree.fork fixed first).number := by
  have smaller := pair_lt_right fixed.number less
  simp only [Tree.number]
  omega

private theorem fork_number_child_left (left right : Tree) : left.number < (Tree.fork left right).number := by
  simp only [Tree.number, pair]
  omega

private theorem fork_number_child_right (left right : Tree) : right.number < (Tree.fork left right).number := by
  let sum := left.number + right.number
  have square : right.number ≤ sum * sum := by
    by_cases empty : sum = 0
    · have rightZero : right.number = 0 := by dsimp [sum] at empty; omega
      rw [rightZero]
      exact Nat.zero_le _
    · have pos : 1 ≤ sum := by omega
      have squared : sum ≤ sum * sum := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left sum pos
      exact Nat.le_trans (Nat.le_add_left _ _) squared
  change right.number < 2 * (sum * sum + left.number) + 1
  omega

private theorem children_replacement_lt (earlier later : List Tree) {first next : Tree}
    (less : next.number < first.number) :
    (children (earlier ++ next :: later)).number < (children (earlier ++ first :: later)).number := by
  induction earlier with
  | nil => exact fork_number_lt_left (children later) less
  | cons head _ ih => exact fork_number_lt_right head ih

private theorem node_replacement_lt (tag : Nat) (earlier later : List Tree) {first next : Tree}
    (less : next.number < first.number) :
    (node tag (earlier ++ next :: later)).number < (node tag (earlier ++ first :: later)).number :=
  fork_number_lt_right (.atom tag) (children_replacement_lt earlier later less)

private theorem node_one_child_lt (tag : Nat) (child : Tree) : child.number < (node tag [child]).number :=
  Nat.lt_trans (fork_number_child_left child (children [])) (fork_number_child_right (.atom tag) (children [child]))

private theorem exprTree_step_lt {first next : Expr kind n d} (move : UniverseReduction.Step first next) :
    (exprTree next).number < (exprTree first).number := by
  induction move with
  | decodeQuote type =>
    exact Nat.lt_trans (node_one_child_lt 5 (exprTree type)) (node_one_child_lt 6 (exprTree (.quote type)))
  | quoteDecode code =>
    exact Nat.lt_trans (node_one_child_lt 6 (exprTree code)) (node_one_child_lt 5 (exprTree (.decode code)))
  | piDomain tail _ ih => exact node_replacement_lt 1 [] [exprTree tail] ih
  | piCodomain head _ ih => exact node_replacement_lt 1 [exprTree head] [] ih
  | sigmaDomain tail _ ih => exact node_replacement_lt 2 [] [exprTree tail] ih
  | sigmaCodomain head _ ih => exact node_replacement_lt 2 [exprTree head] [] ih
  | pathFamily lower upper _ ih => exact node_replacement_lt 3 [] [termTree lower, termTree upper] ih
  | underQuote _ ih => exact node_replacement_lt 5 [] [] ih
  | underDecode _ ih => exact node_replacement_lt 6 [] [] ih
  | glueBase guard part forward extension _ ih =>
    exact node_replacement_lt 7 [dimensionTree guard] [exprTree part, termTree forward, .atom extension] ih
  | gluePart guard base forward extension _ ih =>
    exact node_replacement_lt 7 [dimensionTree guard, exprTree base] [termTree forward, .atom extension] ih

/-- Erasing a quotation/decoding pair shrinks the same complete key
used by ascription orientation, including under all expression binders. -/
theorem exprNumber_step_lt {first next : Expr kind n d} (move : UniverseReduction.Step first next) :
    exprNumber next < exprNumber first :=
  node_replacement_lt (kindTag kind) [.atom n, .atom d] [] (exprTree_step_lt move)

/-- The same number determines the indices as well as the expression. -/
theorem exprNumber_heterogeneous {firstKind nextKind : Kind} {n d m e : Nat}
    (first : Expr firstKind n d) (next : Expr nextKind m e) :
    exprNumber first = exprNumber next ↔ firstKind = nextKind ∧ n = m ∧ d = e ∧ HEq first next := by
  constructor
  · intro equal
    obtain ⟨tag, fields⟩ := node_eq.mp (Tree.number_inj equal)
    have kinds := (kindTag_eq _ _).mp tag
    have terms := Tree.atom.inj (List.cons.inj fields).1
    have dimensions := Tree.atom.inj (List.cons.inj (List.cons.inj fields).2).1
    have body := (List.cons.inj (List.cons.inj (List.cons.inj fields).2).2).1
    subst nextKind
    subst m
    subst e
    exact ⟨rfl, rfl, rfl, heq_of_eq ((exprTree_eq _ _).mp body)⟩
  · rintro ⟨rfl, rfl, rfl, same⟩
    exact congrArg exprNumber (eq_of_heq same)

theorem exprNumber_inj {first next : Expr kind n d} (equal : exprNumber first = exprNumber next) : first = next :=
  eq_of_heq ((exprNumber_heterogeneous first next).mp equal).2.2.2

theorem exprNumber_wellFounded (kind : Kind) (n d : Nat) :
    WellFounded (fun first next : Expr kind n d => exprNumber first < exprNumber next) :=
  (measure exprNumber).wf

end SyntaxKey

namespace CutSource

open SimpleFunctions (ReductionJoin)

/-- Use the complete written formation key for the ascription alias
rule. Its comparison can therefore orient every distinct spelling. -/
def writtenFormationRank : FormationRank := fun written => SyntaxKey.exprNumber written

theorem writtenFormationRank_inj {first next : Expr .formation n d}
    (equal : writtenFormationRank first = writtenFormationRank next) : first = next :=
  SyntaxKey.exprNumber_inj equal

/-- Every pair of checked type expressions presenting the same native
formation can be ordered. Re-ascription uses the original successful
conversion of the actual compiled body. -/
theorem checked_ascriptions_join (base : RootRelation) (host : Host)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {left right : Expr .formation count scope.dimensionCount} {goal : ExpectedType context}
    {beforePath nextPath : Option (ExpectedType.StandardPathHead goal)}
    (leftAt : Forms host scope decls left ⟨goal, beforePath⟩) (rightAt : Forms host scope decls right ⟨goal, nextPath⟩)
    {body : CutSource scope decls} {reading : SurfaceReading scope} {checked : SurfaceAt scope goal.form}
    (operand : Derives host body reading) (chosen : reading.coerce host.lexical.conversions goal.form = some checked) :
    ReductionJoin (ContextStep (withAscriptionAliases base host writtenFormationRank))
      (.ascribeBuilt left body) (.ascribeBuilt right body) :=
  ascriptions_join_of_separated_key base host writtenFormationRank leftAt rightAt operand chosen writtenFormationRank_inj

/-- The endpoint repair extends to ordered aliases of all written
formation expressions, preserving checked readback and termination. -/
theorem endpointRepair_withFormationAliases_sound (host : Host) :
    RootSound (withAscriptionAliases (withEndpointRepair host) host writtenFormationRank) host :=
  withAscriptionAliases_sound writtenFormationRank (withEndpointRepair_sound host)

theorem endpointRepair_withFormationAliases_stronglyNormalizing (host : Host)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope} :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (withAscriptionAliases (withEndpointRepair host) host writtenFormationRank) first next) :=
  withAscriptionAliases_stronglyNormalizing writtenFormationRank (withEndpointRepair_decreases host)

end CutSource

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct
