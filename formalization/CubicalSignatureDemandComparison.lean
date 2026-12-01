import CubicalSignatureGuardReflection

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DemandComparison

open BoundSides (CubeSub)
open ConstructorOperands

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} {scope : DemandScope.{m,m,m} J}

mutual
/-- Keep the source and target of every structural operation in the
    comparison key. Constructor children are traversed in their actual
    generated slot order. -/
inductive Tree (Variable Operation Face Arrow : Type m) : Type m where
  | var (name : Variable)
  | restrict (face : Face) (body : Tree Variable Operation Face Arrow)
  | project (arrow : Arrow) (body : Tree Variable Operation Face Arrow)
  | call (op : Operation) (children : Forest Variable Operation Face Arrow)

inductive Forest (Variable Operation Face Arrow : Type m) : Type m where
  | nil
  | cons (first : Tree Variable Operation Face Arrow) (next : Forest Variable Operation Face Arrow)
end

deriving instance DecidableEq for Tree, Forest

namespace Forest

variable {A B D E : Type m}

def ofList : List (Tree A B D E) → Forest A B D E
  | [] => .nil
  | first :: next => .cons first (ofList next)

def toList : Forest A B D E → List (Tree A B D E)
  | .nil => []
  | .cons first next => first :: toList next

theorem toList_ofList : ∀ (terms : List (Tree A B D E)), (ofList terms).toList = terms
  | [] => rfl
  | first :: tail => congrArg (first :: ·) (toList_ofList tail)

end Forest

abbrev Face := (before : Nat) × (after : Nat) × CubeSub before after
abbrev Arrow (J : SortCategory.{m,m}) := (before : J.Obj) × (after : J.Obj) × J.Hom before after

private def faceEq : DecidableEq Face := by
  rintro ⟨before, after, action⟩ ⟨source, target, probe⟩
  by_cases earlier : before = source
  · subst source
    by_cases later : after = target
    · subst target
      cases Finite.all before (fun i => action i = probe i) (fun _ => inferInstance) with
      | isTrue valid => exact .isTrue (congrArg (fun sub => (⟨before, after, sub⟩ : Face)) (funext valid))
      | isFalse bad => exact .isFalse fun same => by cases same; exact bad (fun _ => rfl)
    · exact .isFalse fun same => later (congrArg (fun (face : Face) => face.2.1) same)
  · exact .isFalse fun same => earlier (congrArg Sigma.fst same)

private def arrowEq (sortEq : DecidableEq J.Obj) (projectionEq : ∀ i k, DecidableEq (J.Hom i k)) :
    DecidableEq (Arrow J) := by
  rintro ⟨before, after, arrow⟩ ⟨source, target, project⟩
  letI := sortEq
  by_cases earlier : before = source
  · subst source
    by_cases later : after = target
    · subst target
      cases projectionEq before after arrow project with
      | isTrue valid => exact .isTrue (congrArg (fun arrow => (⟨before, after, arrow⟩ : Arrow J)) valid)
      | isFalse bad => exact .isFalse fun same => by cases same; exact bad rfl
    · exact .isFalse fun same => later (congrArg (fun (arrow : Arrow J) => arrow.2.1) same)
  · exact .isFalse fun same => earlier (congrArg Sigma.fst same)

abbrev Key (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) (scope : DemandScope.{m,m,m} J) :=
  Tree scope.Variable R.Operation (ULift.{m,0} Face) (Arrow J)

variable (slots : ∀ op : R.Operation, Layout (R.Slot op))

def encode : ∀ {i d}, DemandTerm R scope i d → Key R scope
  | _, _, .var name => .var name
  | _, after, .restrict (d := before) action body => .restrict ⟨⟨before, after, action⟩⟩ (encode body)
  | after, _, .project (i := before) arrow body => .project ⟨before, after, arrow⟩ (encode body)
  | _, _, .call op children => .call op (Forest.ofList (List.ofFn fun position => encode (children ((slots op).slot position))))

abbrev Packed (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) (scope : DemandScope.{m,m,m} J) :=
  (i : J.Obj) × (d : Nat) × DemandTerm R scope i d

abbrev pack {i d} (term : DemandTerm R scope i d) : Packed R scope := ⟨i, d, term⟩

private theorem unpack_injective {i d} {first next : DemandTerm R scope i d} (same : pack first = pack next) :
    first = next :=
  eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj same).2)).2

/-- The code is injective on typed terms, including their indices.
    In an application, the finite traversal is inverted at each actual
    dependent slot, so no input can be erased by the comparison. -/
theorem encode_injective {i d} (first : DemandTerm R scope i d) :
    ∀ {j e} (next : DemandTerm R scope j e), encode slots first = encode slots next → pack first = pack next := by
  induction first with
  | var name =>
    intro j e next agrees
    cases next with
    | var other => exact congrArg (fun x => pack (DemandTerm.var (R := R) (scope := scope) x)) (Tree.var.inj agrees)
    | restrict _ _ => cases agrees
    | project _ _ => cases agrees
    | call _ _ => cases agrees
  | @restrict i before after face body recurse =>
    intro j probeDim next agrees
    cases next with
    | restrict sub argument =>
      have ⟨sameFace, sameBody⟩ := Tree.restrict.inj agrees
      have fullFace := congrArg ULift.down sameFace
      change (⟨before, after, face⟩ : Face) = _ at fullFace
      cases fullFace
      have cooked := recurse argument sameBody
      have sort := congrArg Sigma.fst cooked
      cases sort
      exact congrArg (fun term => pack (DemandTerm.restrict face term)) (unpack_injective cooked)
    | var _ => cases agrees
    | project _ _ => cases agrees
    | call _ _ => cases agrees
  | @project before after d arrow body recurse =>
    intro j e next agrees
    cases next with
    | project project child =>
      have ⟨sameArrow, sameBody⟩ := Tree.project.inj agrees
      change (⟨before, after, arrow⟩ : Arrow J) = _ at sameArrow
      cases sameArrow
      have cooked := recurse child sameBody
      have cube := congrArg (fun (value : Packed R scope) => value.2.1) cooked
      cases cube
      exact congrArg (fun term => pack (DemandTerm.project arrow term)) (unpack_injective cooked)
    | var _ => cases agrees
    | restrict _ _ => cases agrees
    | call _ _ => cases agrees
  | call op children recurse =>
    intro j e next agrees
    cases next with
    | call other arguments =>
      obtain ⟨sameOp, sameChildren⟩ := Tree.call.inj agrees
      subst other
      have listed := congrArg Forest.toList sameChildren
      simp only [Forest.toList_ofList] at listed
      have equal : children = arguments := by
        funext slot
        let point := (slots op).number slot
        have observed := congrArg (fun (tree : List (Key R scope)) => tree[point.val]?) listed
        simp only [List.getElem?_ofFn, dite_eq_left point.isLt, Option.some.injEq] at observed
        change encode slots (children ((slots op).slot point)) = encode slots (arguments ((slots op).slot point)) at observed
        rw [(slots op).slot_number slot] at observed
        exact unpack_injective (recurse slot (arguments slot) observed)
      exact congrArg (fun inputs => pack (DemandTerm.call (R := R) op inputs)) equal
    | var _ => cases agrees
    | restrict _ _ => cases agrees
    | project _ _ => cases agrees

inductive TestKey (Term : Type m) where
  | defined (term : Term)
  | equal (first next : Term)
  deriving DecidableEq

def testKey : DemandTest R scope → TestKey (Key R scope)
  | .defined term => .defined (encode slots term)
  | .equal first next => .equal (encode slots first) (encode slots next)

theorem testKey_injective : ∀ {first next : DemandTest R scope}, testKey slots first = testKey slots next → first = next
  | .defined first, .defined next, agrees => by
    have packed := encode_injective slots first next (TestKey.defined.inj agrees)
    have sort := congrArg Sigma.fst packed
    cases sort
    have cube := congrArg (fun (arg : Packed R scope) => arg.2.1) packed
    cases cube
    exact congrArg DemandTest.defined (unpack_injective packed)
  | .defined _, .equal _ _, agrees => by cases agrees
  | .equal _ _, .defined _, agrees => by cases agrees
  | .equal first tail, .equal next rest, agrees => by
    obtain ⟨front, back⟩ := TestKey.equal.inj agrees
    have packed := encode_injective slots first next front
    have sort := congrArg Sigma.fst packed
    cases sort
    have cube := congrArg (fun (arg : Packed R scope) => arg.2.1) packed
    cases cube
    have firstEq := unpack_injective packed
    have nextEq := unpack_injective (encode_injective slots tail rest back)
    exact (congrArg (fun term => DemandTest.equal term tail) firstEq).trans
      (congrArg (DemandTest.equal next) nextEq)

/-- Literal equality of the full finite typed test is decidable. The
    only supplied comparisons concern the source symbols themselves. -/
def decideTest (variables : Layout scope.Variable) (operations : DecidableEq R.Operation)
    (sorts : DecidableEq J.Obj) (arrows : ∀ i k, DecidableEq (J.Hom i k)) : DecidableEq (DemandTest R scope) :=
  letI : DecidableEq scope.Variable := variables.eq
  letI : DecidableEq R.Operation := operations
  letI : DecidableEq Face := faceEq
  letI : DecidableEq (Arrow J) := arrowEq sorts arrows
  fun first next =>
    if same : testKey slots first = testKey slots next then .isTrue (testKey_injective slots same)
    else .isFalse fun agrees => same (congrArg (testKey slots) agrees)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DemandComparison
