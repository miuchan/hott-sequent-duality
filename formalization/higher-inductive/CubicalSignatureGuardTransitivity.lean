import CubicalSignatureGuardEntailment

namespace NatCubical.Glue.Sections.PrincipalMatching.FiniteGuardPaths

universe v

variable {V : Type v} (edge : V → V → Prop)

/-- An equality path uses an actual edge even when its endpoints agree. -/
inductive Path : V → V → Prop where
  | edge {first next} : edge first next → Path first next
  | trans {first middle next} : Path first middle → Path middle next → Path first next

/-- Eliminate the finite list of possible intermediate vertices. -/
def Via : List V → V → V → Prop
  | [], first, next => edge first next
  | pivot :: rest, first, next =>
      Via rest first next ∨ (Via rest first pivot ∧ Via rest pivot next)

def decideVia (hasEdge : ∀ x y, Decidable (edge x y)) :
    (pivots : List V) → (x y : V) → Decidable (Via edge pivots x y)
  | [], x, y => hasEdge x y
  | p :: rest, x, y =>
    letI _direct := decideVia hasEdge rest x y
    letI _left := decideVia hasEdge rest x p
    letI _right := decideVia hasEdge rest p y
    inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

theorem direct (pivots : List V) {first next} (recorded : edge first next) : Via edge pivots first next := by
  induction pivots with
  | nil => exact recorded
  | cons _ _ previous => exact Or.inl previous

theorem sound (pivots : List V) {first next} (found : Via edge pivots first next) : Path edge first next := by
  induction pivots generalizing first next with
  | nil => exact .edge found
  | cons pivot rest earlier =>
    rcases found with short | ⟨enter, leave⟩
    · exact earlier short
    · exact .trans (earlier enter) (earlier leave)

theorem trans (pivots : List V) {first middle next}
    (included : middle ∈ pivots) (previous : Via edge pivots first middle) (following : Via edge pivots middle next) :
    Via edge pivots first next := by
  induction pivots generalizing first middle next with
  | nil => cases included
  | cons pivot rest earlier =>
    simp only [List.mem_cons] at included
    rcases included with rfl | old
    · have left : Via edge rest first middle := previous.elim id And.left
      have right : Via edge rest middle next := following.elim id And.right
      exact Or.inr ⟨left, right⟩
    · rcases previous with first | ⟨first, leave⟩ <;> rcases following with next | ⟨enter, next⟩
      · exact Or.inl (earlier old first next)
      · exact Or.inr ⟨earlier old first enter, next⟩
      · exact Or.inr ⟨first, earlier old leave next⟩
      · exact Or.inr ⟨first, next⟩

theorem endpoints (pivots : List V) (closed : ∀ x y, edge x y → x ∈ pivots ∧ y ∈ pivots)
    {x y} (path : Path edge x y) : x ∈ pivots ∧ y ∈ pivots := by
  induction path with
  | edge given => exact closed _ _ given
  | trans _ _ left right => exact ⟨left.1, right.2⟩

/-- The finite decision recognizes all paths, without a bound on the
    number of times a source proof uses a written equality. -/
theorem via_iff (pivots : List V) (closed : ∀ x y, edge x y → x ∈ pivots ∧ y ∈ pivots) {x y} :
    Via edge pivots x y ↔ Path edge x y := by
  refine ⟨sound edge pivots, ?_⟩
  intro found
  induction found with
  | edge given => exact direct edge pivots given
  | trans previous _ enter leave =>
    exact trans edge pivots (endpoints edge pivots closed previous).2 enter leave

end NatCubical.Glue.Sections.PrincipalMatching.FiniteGuardPaths

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.GuardTransitivity

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} {scope : DemandScope.{m,m,m} J}

open DemandComparison (Packed pack)

def ends : DemandTest R scope → Option (Packed R scope × Packed R scope)
  | .defined _ => none
  | .equal first next => some (pack first, pack next)

variable (assumptions : List (DemandTest R scope))

def edges : List (Packed R scope × Packed R scope) := assumptions.filterMap ends

def Edge (x y : Packed R scope) : Prop := (x,y) ∈ edges assumptions ∨ (y,x) ∈ edges assumptions

def pivots : List (Packed R scope) := (edges assumptions).flatMap fun edge => [edge.1, edge.2]

theorem edge_in_pivots (x y : Packed R scope) (edge : Edge assumptions x y) :
    x ∈ pivots assumptions ∧ y ∈ pivots assumptions := by
  rcases edge with first | next
  · exact ⟨List.mem_flatMap.mpr ⟨(x, y), first, by simp⟩, List.mem_flatMap.mpr ⟨(x, y), first, by simp⟩⟩
  · exact ⟨List.mem_flatMap.mpr ⟨(y, x), next, by simp⟩, List.mem_flatMap.mpr ⟨(y, x), next, by simp⟩⟩

/-- The closed equality fragment consists of nonempty symmetric
    paths through written equalities. Written definedness premises
    remain usable directly. -/
def Known : DemandTest R scope → Prop
  | .defined term => .defined term ∈ assumptions
  | .equal first next => FiniteGuardPaths.Path (Edge assumptions) (pack first) (pack next)

private def testOf (x : Packed R scope) : DemandTest R scope := .defined x.2.2

private theorem testOf_inj {x y : Packed R scope} (same : testOf x = testOf y) : x = y := by
  obtain ⟨i, d, first⟩ := x
  obtain ⟨j, e, next⟩ := y
  change DemandTest.defined first = DemandTest.defined next at same
  cases same
  rfl

def decideKnown (testEq : DecidableEq (DemandTest R scope)) : (test : DemandTest R scope) → Decidable (Known assumptions test)
  | .defined term =>
    letI := testEq
    inferInstanceAs (Decidable (DemandTest.defined term ∈ assumptions))
  | .equal first next =>
    letI : DecidableEq (Packed R scope) := fun x y =>
      match testEq (testOf x) (testOf y) with
      | .isTrue same => .isTrue (testOf_inj same)
      | .isFalse different => .isFalse fun same => different (congrArg testOf same)
    let edgeTest := fun x y => inferInstanceAs (Decidable ((x,y) ∈ edges assumptions ∨ (y,x) ∈ edges assumptions))
    let exactSearch := FiniteGuardPaths.via_iff (Edge assumptions) (pivots assumptions) (edge_in_pivots assumptions)
      (x := pack first) (y := pack next)
    match FiniteGuardPaths.decideVia (Edge assumptions) edgeTest (pivots assumptions) (pack first) (pack next) with
    | .isTrue hit => .isTrue (exactSearch.mp hit)
    | .isFalse fail => .isFalse fun existsPath => fail (exactSearch.mpr existsPath)

variable {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R} {available : DemandTest R scope → Prop}

private def TypedEq (available : DemandTest R scope → Prop) (x y : Packed R scope) : Prop :=
  ∃ (i : J.Obj) (d : Nat) (first next : DemandTerm R scope i d), pack first = x ∧ pack next = y ∧
    DemandTest.Entails templates available (.equal first next)

private theorem typed_forward (includes : ∀ test, test ∈ assumptions → available test)
    {x y : Packed R scope} (edge : (x, y) ∈ edges assumptions) :
    TypedEq (templates := templates) available x y := by
  obtain ⟨test, recorded, equality⟩ := List.mem_filterMap.mp edge
  cases test with
  | defined term => cases equality
  | equal first next =>
    have same := Option.some.inj equality
    exact ⟨_, _, first, next, congrArg Prod.fst same, congrArg Prod.snd same, .hyp (includes _ recorded)⟩

private theorem typed_path (includes : ∀ test, test ∈ assumptions → available test)
    {x y : Packed R scope} (path : FiniteGuardPaths.Path (Edge assumptions) x y) :
    TypedEq (templates := templates) available x y := by
  induction path with
  | edge edge =>
    rcases edge with original | reversed
    · exact typed_forward assumptions includes original
    · obtain ⟨_, _, next, first, result, origin, fact⟩ := typed_forward (templates := templates) assumptions includes reversed
      exact ⟨_, _, first, next, origin, result, fact.symmetric⟩
  | trans _ _ previous following =>
    obtain ⟨i, d, first, middle, source, atMiddle, read⟩ := previous
    obtain ⟨j, e, middleAgain, next, atMiddleAgain, target, returns⟩ := following
    have agreement := atMiddle.trans atMiddleAgain.symm
    cases agreement
    exact ⟨_, _, first, next, source, target, read.transitive returns⟩

theorem entails_of (includes : ∀ test, test ∈ assumptions → available test)
    {test : DemandTest R scope} (checked : Known assumptions test) : DemandTest.Entails templates available test := by
  cases test with
  | defined term => exact .hyp (includes _ checked)
  | equal first next =>
    obtain ⟨i, d, observed, expected, origin, target, equation⟩ := typed_path (templates := templates) assumptions includes checked
    cases origin
    cases target
    exact equation

theorem entails {test : DemandTest R scope} (checked : Known assumptions test) :
    DemandTest.Entails templates (· ∈ assumptions) test :=
  entails_of assumptions (fun _ given => given) checked

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.GuardTransitivity

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ComputedGuards.Support

open ConstructorOperands

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J}

/-- Enumerate every actual guard of a supported context. An unguarded
    slot contributes no entry, and a guarded slot contributes its own. -/
def guards : ∀ {arity} {ctx : Signature.Context signature.lower arity}, Support ctx → List ctx.Guard
  | _, _, .empty => []
  | _, _, .extend (fibres := fibres) earlier group =>
    ((guards earlier).map Sum.inl) ++ (List.ofFn group.slot).filterMap fun tag =>
      if defined : (fibres tag).isSome then some (Sum.inr ⟨tag, defined⟩) else none

theorem all_listed : ∀ {arity} {ctx : Signature.Context signature.lower arity} (support : Support ctx)
    (guard : ctx.Guard), guard ∈ guards support
  | _, _, .empty, guard => PEmpty.elim guard
  | _, _, .extend (base := base) (fibres := fibres) earlier group, guard => by
    change Sum base.Guard {tag // (fibres tag).isSome} at guard
    cases guard with
    | inl old =>
      simp only [guards]
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨old, all_listed earlier old, rfl⟩))
    | inr added =>
      simp only [guards]
      refine List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr ⟨added.val, ?_, ?_⟩))
      · rw [List.mem_ofFn]
        exact ⟨group.number added.val, group.slot_number added.val⟩
      · rw [dite_eq_left added.property]
        rfl
termination_by structural _ _ support _ => support

def tests {arity} {ctx : Signature.Context signature.lower arity} (support : Support ctx) :
    List (DemandTest (signature.lower.profile C) arity.scope) :=
  (guards support).map (ctx.test C)

theorem mem_tests {arity} {ctx : Signature.Context signature.lower arity} (support : Support ctx)
    (test : DemandTest (signature.lower.profile C) arity.scope) :
    test ∈ support.tests ↔ RawBoundary.DecodedTyping.InPrefix (C := C) ctx test := by
  constructor
  · intro written
    obtain ⟨guard, _, same⟩ := List.mem_map.mp written
    exact ⟨guard, same⟩
  · rintro ⟨guard, same⟩
    exact List.mem_map.mpr ⟨guard, all_listed support guard, same⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ComputedGuards.Support
