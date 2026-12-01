import CubicalSignatureFiniteLaws
import CubicalGeneratedGuardCanonical

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open BoundSides (CubeSub Dimension)
open ConstructorOperands

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

namespace ConstructorOperands.Layout

def eq {A : Type m} (layout : Layout A) : DecidableEq A :=
  fun first next =>
    if same : layout.number first = layout.number next then
      .isTrue ((layout.slot_number first).symm.trans ((congrArg layout.slot same).trans (layout.slot_number next)))
    else .isFalse fun equal => same (congrArg layout.number equal)

def any {A : Type m} (layout : Layout A) (P : A → Prop) (check : ∀ x, Decidable (P x)) :
    Decidable (∃ x, P x) := by
  have finite : ∀ n (Q : Fin n → Prop), (∀ i, Decidable (Q i)) → Decidable (∃ i, Q i) := by
    intro n
    induction n with
    | zero =>
      intro Q _
      exact .isFalse fun ⟨i, _⟩ => i.elim0
    | succ n prior =>
      intro Q check
      cases check 0 with
      | isTrue yes => exact .isTrue ⟨0, yes⟩
      | isFalse no =>
        cases prior (fun i => Q i.succ) (fun i => check i.succ) with
        | isTrue yes =>
          exact .isTrue (let ⟨i, found⟩ := yes; ⟨i.succ, found⟩)
        | isFalse absent =>
          refine .isFalse ?_
          rintro ⟨i, good⟩
          revert good
          exact Fin.cases no (fun i good => absent ⟨i, good⟩) i
  cases finite layout.size (fun i => P (layout.slot i)) (fun i => check (layout.slot i)) with
  | isTrue yes => exact .isTrue (let ⟨i, good⟩ := yes; ⟨layout.slot i, good⟩)
  | isFalse no =>
    exact .isFalse fun ⟨x, good⟩ => no ⟨layout.number x, (layout.slot_number x).symm ▸ good⟩

end ConstructorOperands.Layout

namespace VariableGuards

variable {scope : DemandScope.{m,m,m} J}

/-- A guard compares the restriction and projection of one variable
    with a second variable, both in the actual lexical scope. -/
structure View (scope : DemandScope.{m,m,m} J) where
  source : scope.Variable
  target : scope.Variable
  face : CubeSub (scope.cube source) (scope.cube target)
  projection : J.Hom (scope.sort source) (scope.sort target)

namespace View

variable (view : View scope)

def test : DemandTest R scope :=
  .equal (.project view.projection (.restrict view.face (.var view.source))) (.var view.target)

private structure Variable {i d} (term : DemandTerm R scope i d) where
  name : scope.Variable
  sort : scope.sort name = i
  cube : scope.cube name = d
  shape : HEq (DemandTerm.var (R := R) name) term

private def readVariable : {i : J.Obj} → {d : Nat} → (term : DemandTerm R scope i d) → Option (Variable term)
  | _, _, .var name => some ⟨name, rfl, rfl, HEq.rfl⟩
  | _, _, _ => none

private structure Restricted {i d} (term : DemandTerm R scope i d) where
  source : scope.Variable
  sort : scope.sort source = i
  face : CubeSub (scope.cube source) d
  shape : HEq (DemandTerm.restrict (R := R) face (.var source)) term

private def takeRestriction {i d e} {term : DemandTerm R scope i d} (face : CubeSub d e)
    (v : Variable term) : Restricted (DemandTerm.restrict face term) := by
  obtain ⟨name, sorted, indexed, shape⟩ := v
  cases indexed
  have agrees : HEq (DemandTerm.restrict (R := R) face (.var name)) (DemandTerm.restrict face term) := by
    cases sorted
    exact heq_of_eq (congrArg (DemandTerm.restrict face) (eq_of_heq shape))
  exact ⟨name, sorted, face, agrees⟩

private def readRestricted : {i : J.Obj} → {d : Nat} → (term : DemandTerm R scope i d) → Option (Restricted term)
  | _, _, .restrict face term => (readVariable term).map (takeRestriction face)
  | _, _, _ => none

private structure Projected {i d} (term : DemandTerm R scope i d) where
  source : scope.Variable
  face : CubeSub (scope.cube source) d
  projection : J.Hom (scope.sort source) i
  shape : DemandTerm.project projection (.restrict face (.var source)) = term

private def takeProjection {i k d} {term : DemandTerm R scope i d} (arrow : J.Hom i k)
    (r : Restricted term) : Projected (DemandTerm.project arrow term) := by
  obtain ⟨source, sorted, face, shape⟩ := r
  cases sorted
  exact ⟨source, face, arrow, congrArg (DemandTerm.project arrow) (eq_of_heq shape)⟩

private def readProjected : {i : J.Obj} → {d : Nat} → (term : DemandTerm R scope i d) → Option (Projected term)
  | _, _, .project arrow term => (readRestricted term).map (takeProjection arrow)
  | _, _, _ => none

private def finish {i d} {observed expected : DemandTerm R scope i d}
    (p : Projected observed) (v : Variable expected) : {view : View scope // view.test = .equal observed expected} := by
  obtain ⟨name, sorted, indexed, shape⟩ := v
  cases sorted
  cases indexed
  exact ⟨⟨p.source, name, p.face, p.projection⟩,
    (congrArg (fun term => DemandTest.equal term (.var name)) p.shape).trans
      (congrArg (DemandTest.equal observed) (eq_of_heq shape))⟩

/-- Reification examines the exact instantiated syntactic test.
    The equality in the return type certifies the readback. -/
def read : (test : DemandTest R scope) → Option {view : View scope // view.test = test}
  | .equal observed expected => do
    let p ← readProjected observed
    let v ← readVariable expected
    return finish p v
  | .defined _ => none

theorem read_test : read (R := R) view.test = some ⟨view, rfl⟩ := by
  cases view
  rfl

private def cubeEq (before after : Nat) : DecidableEq (CubeSub before after) :=
  fun first next =>
    match Finite.all before (fun i => first i = next i) (fun _ => inferInstance) with
    | .isTrue equal => .isTrue (funext equal)
    | .isFalse diff => .isFalse fun equal => diff (congrFun equal)

def eq (variables : Layout scope.Variable) (compare : ∀ a b, DecidableEq (J.Hom a b)) :
    DecidableEq (View scope) := by
  rintro ⟨source, target, face, arrow⟩ ⟨another, result, probe, projection⟩
  letI := variables.eq
  by_cases a : source = another
  · subst another
    by_cases b : target = result
    · subst result
      cases cubeEq _ _ face probe with
      | isFalse bad => exact .isFalse (fun equal => by cases equal; exact bad rfl)
      | isTrue same =>
        subst probe
        cases compare _ _ arrow projection with
        | isTrue agree => subst projection; exact .isTrue rfl
        | isFalse bad => exact .isFalse (fun equal => by cases equal; exact bad rfl)
    · exact .isFalse fun same => b (congrArg View.target same)
  · exact .isFalse fun same => a (congrArg View.source same)

theorem test_injective {first next : View scope} (equal : first.test (R := R) = next.test) : first = next := by
  have both := congrArg (fun x => (read (R := R) x).map Subtype.val) equal
  rw [first.read_test, next.read_test] at both
  exact Option.some.inj both

/-- A generated view can be compared with any instantiated demand.
    A demand of a different shape cannot match the original guard. -/
def compareTest (variables : Layout scope.Variable) (arrowEq : ∀ a b, DecidableEq (J.Hom a b))
    (query : DemandTest R scope) : Decidable (view.test = query) := by
  cases result : read query with
  | none =>
    refine .isFalse ?_
    intro same
    rw [← same, view.read_test] at result
    cases result
  | some matched =>
    cases View.eq variables arrowEq view matched.val with
    | isTrue yes => exact .isTrue ((congrArg (View.test (R := R)) yes).trans matched.property)
    | isFalse no => exact .isFalse fun equal => no (test_injective (equal.trans matched.property.symm))

end View

variable {signature : InterleavedSignature J}

/-- A declared dependent fibre reads a variable from the earlier
    telescope, at the declared structural projection and restriction. -/
structure Dependency (scope : DemandScope.{m,m,m} J) (sort : J.Obj) (cube : Nat) where
  previous : scope.Variable
  face : CubeSub cube (scope.cube previous)
  project : J.Hom sort (scope.sort previous)

def Dependency.decode (dep : Dependency scope sort cube) : Signature.IndexAt signature.lower scope sort cube :=
  ⟨scope.sort dep.previous, scope.cube dep.previous, dep.project, dep.face, .var dep.previous⟩

inductive Telescope : Arity J → Type (m+1) where
  | empty : Telescope .empty
  | extend {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      (earlier : Telescope prior) (positions : Layout I)
      (fields : ∀ i, Option (Dependency prior.scope (sort i) (cube i))) :
      Telescope (.extend prior I sort cube)

namespace Telescope

def decode : ∀ {arity}, Telescope (J := J) arity → Signature.Context signature.lower arity
  | _, .empty => .empty
  | _, .extend prior _ fields => .extend (decode prior) (fun i => (fields i).map Dependency.decode)

def variables : ∀ {arity}, Telescope (J := J) arity → Layout arity.scope.Variable
  | _, .empty => Layout.empty
  | _, .extend prior positions _ => (variables prior).merge positions

private def append {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat} (view : View prior.scope) :
    View (Arity.extend prior I sort cube).scope :=
  ⟨.inl view.source, .inl view.target, view.face, view.projection⟩

private theorem append_test {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat} (view : View prior.scope) :
    (append (I := I) (sort := sort) (cube := cube) view).test (R := R) =
      (view.test (R := R)).substitutePositive
        (fun name => DemandTerm.var (scope := (Arity.extend prior I sort cube).scope) (Sum.inl name)) := rfl

private def current {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
    (tag : I) (dep : Dependency prior.scope (sort tag) (cube tag)) : View (Arity.extend prior I sort cube).scope :=
  ⟨.inr tag, .inl dep.previous, dep.face, dep.project⟩

/-- Every guard produced by this dependent telescope has exact readback
    as a variable view, including after weakening into a later prefix. -/
def guardView : ∀ {arity} (telescope : Telescope (J := J) arity)
    (guard : (telescope.decode (signature := signature)).Guard),
    {view : View arity.scope // view.test (R := signature.lower.profile C) = telescope.decode.test C guard}
  | _, .empty, guard => PEmpty.elim guard
  | _, @Telescope.extend _ before I sort cube prior _ fields, guard => by
    change Sum (prior.decode (signature := signature)).Guard
      {tag : I // ((fields tag).map (Dependency.decode (signature := signature))).isSome} at guard
    cases guard with
    | inl old =>
      let previous := guardView prior old
      exact ⟨append previous.val, (append_test previous.val).trans
        (congrArg (fun test => test.substitutePositive (fun name =>
          DemandTerm.var (scope := (Arity.extend before I sort cube).scope) (Sum.inl name))) previous.property)⟩
    | inr added =>
      have actual {labels : Type m} {base : Arity J} {sorts : labels → J.Obj} {cubes : labels → Nat}
          (ctx : Signature.Context signature.lower base) (tag : labels)
          (value : Option (Dependency base.scope (sorts tag) (cubes tag)))
          (fields : ∀ i, Option (Dependency base.scope (sorts i) (cubes i)))
          (agrees : fields tag = value) (h : ((fields tag).map (Dependency.decode (signature := signature))).isSome) :
          {view : View (Arity.extend base labels sorts cubes).scope // view.test (R := signature.lower.profile C) =
            (Signature.Context.extend ctx (fun i => (fields i).map Dependency.decode)).test C
              (.inr ⟨tag, h⟩)} := by
        cases value with
        | none =>
          have absent : (fields tag).map (Dependency.decode (signature := signature)) = none := congrArg (Option.map Dependency.decode) agrees
          have impossible := (congrArg Option.isSome absent).symm.trans h
          cases impossible
        | some dep =>
          let idx := (fields tag).map (Dependency.decode (signature := signature))
          have valueAt : idx = some dep.decode := congrArg (Option.map Dependency.decode) agrees
          have observed := Option.get_of_eq_some h valueAt
          refine ⟨current tag dep, ?_⟩
          change (current tag dep).test (R := signature.lower.profile C) =
            DemandTest.equal (.project (idx.get h).project
              (.restrict (idx.get h).restrict (DemandTerm.var (scope := (Arity.extend base labels sorts cubes).scope) (Sum.inr tag))))
              (((idx.get h).expected.lower C).substitutePositive
                (fun name => DemandTerm.var (scope := (Arity.extend base labels sorts cubes).scope) (Sum.inl name)))
          rw [observed]
          rfl
      exact actual prior.decode added.val (fields added.val) fields rfl added.property
termination_by structural _ telescope _ => telescope

/-- Search precisely the retained guards, including all guarded
    positions of each small product. -/
def search : ∀ {arity} (telescope : Telescope (J := J) arity)
    (P : (telescope.decode (signature := signature)).Guard → Prop),
    (∀ guard, Decidable (P guard)) → Decidable (∃ guard, P guard)
  | _, .empty, _, _ => .isFalse fun ⟨guard, _⟩ => PEmpty.elim guard
  | _, @Telescope.extend _ before I sort cube prior layout fields, P, decideGuard => by
    let Present := fun tag => ((fields tag).map (Dependency.decode (signature := signature))).isSome = true
    let Guard := Sum (prior.decode (signature := signature)).Guard {tag : I // Present tag}
    let inherited : (prior.decode (signature := signature)).Guard → Guard := Sum.inl
    let added : (tag : I) → Present tag → Guard := fun tag valid => Sum.inr ⟨tag, valid⟩
    cases search prior (fun guard => P (inherited guard)) (fun guard => decideGuard (inherited guard)) with
    | isTrue found => exact .isTrue (let ⟨guard, good⟩ := found; ⟨inherited guard, good⟩)
    | isFalse noEarlier =>
      let atTag (tag : I) : Decidable (∃ proof : Present tag, P (added tag proof)) :=
        if valid : Present tag then
          match decideGuard (added tag valid) with
          | .isTrue yes => .isTrue ⟨valid, yes⟩
          | .isFalse no => .isFalse fun ⟨_, mismatch⟩ => no mismatch
        else .isFalse fun ⟨proof, _⟩ => valid proof
      cases layout.any _ atTag with
      | isTrue found => exact .isTrue (let ⟨tag, valid, good⟩ := found; ⟨added tag valid, good⟩)
      | isFalse noNew =>
        refine .isFalse ?_
        rintro ⟨guard, good⟩
        change Sum (prior.decode (signature := signature)).Guard {tag : I // Present tag} at guard
        cases guard with
        | inl old => exact noEarlier ⟨old, good⟩
        | inr new => exact noNew ⟨new.val, new.property, good⟩
termination_by structural _ telescope _ _ => telescope

def all {arity} (telescope : Telescope (J := J) arity)
    (P : (telescope.decode (signature := signature)).Guard → Prop)
    (decidePoint : ∀ guard, Decidable (P guard)) : Decidable (∀ guard, P guard) :=
  match telescope.search (fun guard => ¬ P guard) (fun guard =>
      letI := decidePoint guard
      inferInstance) with
  | .isTrue missing => .isFalse fun present =>
    let ⟨guard, bad⟩ := missing
    bad (present guard)
  | .isFalse absent => .isTrue fun guard =>
    match decidePoint guard with
    | .isTrue valid => valid
    | .isFalse missing => (absent ⟨guard, missing⟩).elim

def decidesAvailable {arity} (telescope : Telescope (J := J) arity)
    (arrowEq : ∀ a b, DecidableEq (J.Hom a b)) (test : DemandTest (signature.lower.profile C) arity.scope) :
    Decidable (∃ guard, (telescope.decode (signature := signature)).test C guard = test) :=
  telescope.search _ fun guard =>
    let read := telescope.guardView (C := C) guard
    match read.val.compareTest telescope.variables arrowEq test with
    | .isTrue yes => .isTrue (read.property.symm.trans yes)
    | .isFalse no => .isFalse fun same => no (read.property.trans same)

theorem typed (domains : Signature.Domains signature.lower) :
    ∀ {arity} (telescope : Telescope (J := J) arity),
      RawBoundary.DecodedTyping.ContextTyped (C := C) domains (telescope.decode (signature := signature))
  | _, .empty => True.intro
  | _, .extend prior _ fields => by
    refine ⟨typed domains prior, ?_⟩
    intro tag
    have part : ((fields tag.val).map (Dependency.decode (signature := signature))).isSome := tag.property
    cases present : fields tag.val with
    | none => simp [present] at part
    | some dep =>
      have read := Option.get_of_eq_some part (congrArg (Option.map (Dependency.decode (signature := signature))) present)
      change ((Option.map Dependency.decode (fields tag.val)).get part).expected.Licensed domains C _
      rw [read]
      exact .var dep.previous

end Telescope

end VariableGuards

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
