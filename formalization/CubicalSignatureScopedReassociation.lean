import CubicalSignatureBodyReassociation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open Signature
open BoundSides (CubeSub)
open OperationReindex.DisjointAppend (typedOperation typed_head checked_lookup)
open BodyReassociation

universe m

namespace ScopedReassociation

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token A B D AL BL DL : Type m}
  (a : Table SortLabel VarLabel Token A AL) (b : Table SortLabel VarLabel Token B BL) (d : Table SortLabel VarLabel Token D DL)
  {sorts : Names SortLabel J.Obj} (checkedA : Table.Checked sorts a) (checkedB : Table.Checked sorts b)
  (checkedD : Table.Checked sorts d)

set_option hygiene false in
local notation "Left" => Table.append (Table.append a b) d
set_option hygiene false in
local notation "Right" => Table.append a (Table.append b d)
set_option hygiene false in
local notation "LHeader" => Table.appendChecked (Table.append a b) d sorts
  (Table.appendChecked a b sorts checkedA checkedB) checkedD
set_option hygiene false in
local notation "RHeader" => Table.appendChecked a (Table.append b d) sorts
  checkedA (Table.appendChecked b d sorts checkedB checkedD)
set_option hygiene false in
local notation "LeftOp" => typedOperation a b d checkedA checkedB checkedD

/-- The inverse of the checked operation associator preserves each
    external choice and its dependent telescope literally on every branch. -/
def rightOperation : (LHeader).signature.Operation → (RHeader).signature.Operation
  | ⟨.inl (.inl root), choice⟩ => ⟨.inl root, choice⟩
  | ⟨.inl (.inr root), choice⟩ => ⟨.inr (.inl root), choice⟩
  | ⟨.inr root, choice⟩ => ⟨.inr (.inr root), choice⟩

set_option hygiene false in
local notation "RightOp" => rightOperation a b d checkedA checkedB checkedD

theorem right_left (op : (RHeader).signature.Operation) : RightOp (LeftOp op) = op := by
  rcases op with ⟨root | root | root, choice⟩ <;> rfl

theorem left_right (op : (LHeader).signature.Operation) : LeftOp (RightOp op) = op := by
  rcases op with ⟨(root | root) | root, choice⟩ <;> rfl

theorem right_head (op : (LHeader).signature.Operation) :
    (LHeader).signature.head op = (RHeader).signature.head (RightOp op) := by
  rcases op with ⟨(root | root) | root, choice⟩ <;> rfl

theorem right_lookup (label : Table.HeadName (RootLabel := (AL ⊕ BL) ⊕ DL) (Token := Token)) :
    (RHeader).names.lookup (rightName label) = ((LHeader).names.lookup label).map RightOp := by
  have lookup := checked_lookup a b d checkedA checkedB checkedD (rightName label)
  change (LHeader).names.lookup (leftName (rightName label)) = _ at lookup
  rw [name_left_right] at lookup
  have inverse : RightOp ∘ LeftOp = id := funext (right_left a b d checkedA checkedB checkedD)
  have transported := congrArg (Option.map RightOp) lookup
  rw [Option.map_map, inverse, Option.map_id] at transported
  exact transported.symm

def rightReference {label : Table.HeadName (RootLabel := (AL ⊕ BL) ⊕ DL) (Token := Token)}
    (ref : (LHeader).names.Reference label) : (RHeader).names.Reference (rightName label) :=
  ⟨RightOp ref.val, ((RHeader).names.exact _ _).mp
    ((right_lookup a b d checkedA checkedB checkedD label).trans
      (congrArg (Option.map RightOp) (((LHeader).names.exact _ _).mpr ref.property)))⟩

set_option hygiene false in
local notation "Send" => rightReference a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "Back" => leftCheckedReference a b d checkedA checkedB checkedD

@[simp] theorem back_send {label : Table.HeadName (RootLabel := (AL ⊕ BL) ⊕ DL) (Token := Token)}
    (ref : (LHeader).names.Reference label) : Back (Send ref) = ref :=
  Subtype.ext (left_right a b d checkedA checkedB checkedD ref.val)

@[simp] theorem send_back {label : Table.HeadName (RootLabel := (AL ⊕ BL) ⊕ DL) (Token := Token)}
    (ref : (RHeader).names.Reference (rightName label)) : Send (Back ref) = ref :=
  Subtype.ext (right_left a b d checkedA checkedB checkedD ref.val)

section Expressions

variable {scope : DemandScope.{m,m,m} J}

/-- Retain the selected constructor instance but change its root prefix. -/
def code : ∀ {i e}, Code (LHeader).signature scope i e → Code (RHeader).signature scope i e
  | _, _, .var name => .var name
  | _, _, .restrict sub child => .restrict sub (code child)
  | _, _, .project arrow child => .project arrow (code child)
  | _, _, .apply ⟨Sum.inl (Sum.inl root), choice⟩ children =>
    Signature.Code.apply (sig := (RHeader).signature) (scope := scope) ⟨Sum.inl root, choice⟩ (fun place => code (children place))
  | _, _, .apply ⟨Sum.inl (Sum.inr root), choice⟩ children =>
    Signature.Code.apply (sig := (RHeader).signature) (scope := scope) ⟨Sum.inr (Sum.inl root), choice⟩ (fun place => code (children place))
  | _, _, .apply ⟨Sum.inr root, choice⟩ children =>
    Signature.Code.apply (sig := (RHeader).signature) (scope := scope) ⟨Sum.inr (Sum.inr root), choice⟩ (fun place => code (children place))

set_option hygiene false in
local notation "Code" => code a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "Raw" => namedTerm a b d checkedA checkedB checkedD

/-- The named compiler's actual reading persists at exactly the decoded
    code and the reassociated selected heads. -/
theorem reads {names : Names VarLabel scope.Variable} {i e}
    {raw : DeclarativeRaw.Named.Raw VarLabel (LHeader).names} {actual : Signature.Code (LHeader).signature scope i e}
    (original : DeclarativeRaw.Named.Reads names raw actual) :
    DeclarativeRaw.Named.Reads names (Raw raw) (Code actual) := by
  induction original with
  | var token name known => exact .var token name known
  | restrict face _ ih => exact .restrict face ih
  | project arrow _ ih => exact .project arrow ih
  | @call label args ref children visits ih =>
    rcases ref with ⟨⟨(root | root) | root, choice⟩, lookup⟩
    · apply DeclarativeRaw.Named.Reads.call (Send ⟨⟨.inl (.inl root), choice⟩, lookup⟩)
      exact ih
    · apply DeclarativeRaw.Named.Reads.call (Send ⟨⟨.inl (.inr root), choice⟩, lookup⟩)
      exact ih
    · apply DeclarativeRaw.Named.Reads.call (Send ⟨⟨.inr root, choice⟩, lookup⟩)
      exact ih

end Expressions

section Scoping

set_option hygiene false in
local notation "Code" => code a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "Named" => namedSource a b d checkedA checkedB checkedD

def index {prior : Arity J} {sort cube} (written : IndexAt (LHeader).signature prior.scope sort cube) :
    IndexAt (RHeader).signature prior.scope sort cube :=
  ⟨written.parent, written.indexCube, written.project, written.restrict, Code written.expected⟩

def context : ∀ {arity}, Context (LHeader).signature arity → Context (RHeader).signature arity
  | _, .empty => .empty
  | _, .extend earlier fields => .extend (context earlier) fun place =>
      (fields place).map (index a b d checkedA checkedB checkedD)

set_option hygiene false in
local notation "Context" => context a b d checkedA checkedB checkedD

theorem index_read {arity : Arity J} {sort cube} {names : Names VarLabel arity.scope.Variable}
    {raw : Option (DeclarativeRaw.Named.IndexDecl VarLabel (LHeader).names arity sort cube)}
    {typed : Option (IndexAt (LHeader).signature arity.scope sort cube)}
    (original : DeclarativeRaw.Named.Telescope.FieldRead names raw typed) :
    DeclarativeRaw.Named.Telescope.FieldRead names (raw.map (namedIndex a b d checkedA checkedB checkedD))
      (typed.map (index a b d checkedA checkedB checkedD)) := by
  cases original with
  | absent => exact .absent
  | present raw found =>
    exact .present (namedIndex a b d checkedA checkedB checkedD raw) (reads a b d checkedA checkedB checkedD found)

theorem telescope_reads {arity : Arity J} {raw : DeclarativeRaw.Named.Telescope VarLabel (LHeader).names arity}
    {typed : Signature.Context (LHeader).signature arity} (original : raw.Reads typed) :
    (namedTelescope a b d checkedA checkedB checkedD raw).Reads (Context typed) := by
  induction original with
  | empty => exact .empty
  | extend _ each ih => exact .extend ih (fun place => index_read a b d checkedA checkedB checkedD (each place))

def checkedArgument {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names} (original : source.Scoped)
    (op : (RHeader).signature.Operation) : DeclarativeRaw.Named.Telescope.Checked ((Named source).arguments op) := by
  let before := original.arguments (LeftOp op)
  rcases op with ⟨root | root | root, choice⟩
  all_goals exact ⟨Context before.context, telescope_reads a b d checkedA checkedB checkedD before.reads⟩

def checkedEquation {i e} {raw : DeclarativeRaw.Named.Equation VarLabel (LHeader).names i e}
    (original : raw.Checked) : (namedEquation a b d checkedA checkedB checkedD raw).Checked := by
  rcases original with ⟨op, rhs⟩
  refine ⟨Send op, ?_⟩
  rcases op with ⟨⟨(root | root) | root, choice⟩, lookup⟩
  all_goals exact ⟨Code rhs.code, reads a b d checkedA checkedB checkedD rhs.read⟩

def checkedCell {e} {raw : DeclarativeRaw.Named.Cell VarLabel (LHeader).names e}
    (original : raw.Checked) : (namedCell a b d checkedA checkedB checkedD raw).Checked := by
  rcases original with ⟨op, ends⟩
  refine ⟨Send op, fun side => ?_⟩
  rcases op with ⟨⟨(root | root) | root, choice⟩, lookup⟩
  all_goals exact ⟨Code (ends side).code, reads a b d checkedA checkedB checkedD (ends side).read⟩

/-- Transport all actual scope certificates, including each written
    law and both cell endpoints at their decoded subjects. -/
def transportScope {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names} (original : source.Scoped) : (Named source).Scoped where
  arguments op := checkedArgument a b d checkedA checkedB checkedD original op
  indices address := checkedEquation a b d checkedA checkedB checkedD (original.indices address)
  cells name := checkedCell a b d checkedA checkedB checkedD (original.cells name)

set_option hygiene false in
local notation "Scoped" => transportScope a b d checkedA checkedB checkedD

theorem scoped_domain {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names} (original : source.Scoped)
    (op : (RHeader).signature.Operation) :
    HEq ((Scoped original).domains.context op) (Context (original.domains.context (LeftOp op))) := by
  rcases op with ⟨root | root | root, choice⟩ <;> rfl

theorem scoped_index {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names} (original : source.Scoped)
    (address : source.IndexAddress) :
    let first := original.indices address
    let next := (Scoped original).indices address
    next.op.val = RightOp first.op.val ∧
      HEq (next.body.code) (Code first.body.code) ∧
      HEq (((Named source).index address.2.2).face next.op) ((source.index address.2.2).face first.op) ∧
      HEq (((Named source).index address.2.2).arrow next.op) ((source.index address.2.2).arrow first.op) := by
  dsimp only [transportScope]
  generalize original.indices address = first
  rcases first with ⟨⟨⟨(root | root) | root, choice⟩, lookup⟩, rhs⟩ <;> exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

theorem scoped_cell {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names} (original : source.Scoped)
    (name : source.Identity) :
    let first := original.cells name
    let next := (Scoped original).cells name
    next.op.val = RightOp first.op.val ∧ ∀ side, HEq (next.ends side).code (Code (first.ends side).code) := by
  dsimp only [transportScope]
  generalize original.cells name = first
  rcases first with ⟨⟨⟨(root | root) | root, choice⟩, lookup⟩, rhs⟩ <;> exact ⟨rfl, fun _ => HEq.rfl⟩

/-- The actual complete scope pass returns the precise translated
    code and context witnesses. -/
theorem scope_replay {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names} (original : source.Scoped)
    (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete) :
    (Named source).scope sortEq solver = some (Scoped original) :=
  (Named source).scope_replay sortEq solver complete (Scoped original)

theorem body_scope_replay (body : Body (J := J) (Left)) {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names}
    (original : source.Scoped) (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    (lowered : body.lower (LHeader) sortEq solver = some source) :
    (rightBody a b d body).lower (RHeader) sortEq solver = some (Named source) ∧
      (Named source).scope sortEq solver = some (Scoped original) :=
  ⟨lower_body_replay a b d checkedA checkedB checkedD sortEq solver complete body source lowered,
    scope_replay a b d checkedA checkedB checkedD original sortEq solver complete⟩

end Scoping

section Guards

variable {S : DirectedStages.{m}} (C : DiagramChain.{m,m,m,m} S J)

set_option hygiene false in
local notation "LProfile" => (LHeader).signature.profile C
set_option hygiene false in
local notation "RProfile" => (RHeader).signature.profile C
set_option hygiene false in
local notation "Code" => code a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "Context" => context a b d checkedA checkedB checkedD

section Terms

variable {scope : DemandScope.{m,m,m} J}

def term : ∀ {i e}, DemandTerm LProfile scope i e → DemandTerm RProfile scope i e
  | _, _, .var name => .var name
  | _, _, .restrict face child => .restrict face (term child)
  | _, _, .project arrow child => .project arrow (term child)
  | _, _, .call op arguments => match (op : (LHeader).signature.Operation) with
    | ⟨.inl (.inl root), choice⟩ =>
      DemandTerm.call (R := RProfile) (scope := scope) ⟨.inl root, choice⟩ (fun place => term (arguments place))
    | ⟨.inl (.inr root), choice⟩ =>
      DemandTerm.call (R := RProfile) (scope := scope) ⟨.inr (.inl root), choice⟩ (fun place => term (arguments place))
    | ⟨.inr root, choice⟩ =>
      DemandTerm.call (R := RProfile) (scope := scope) ⟨.inr (.inr root), choice⟩ (fun place => term (arguments place))

set_option hygiene false in
local notation "Term" => term a b d checkedA checkedB checkedD C

theorem code_lower {i e} (written : Signature.Code (LHeader).signature scope i e) : (Code written).lower C = Term (written.lower C) := by
  induction written with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | apply op children ih =>
    rcases op with ⟨(root | root) | root, choice⟩
    all_goals exact congrArg (DemandTerm.call (R := RProfile) (RightOp ⟨_, choice⟩)) (funext ih)

def test : DemandTest LProfile scope → DemandTest RProfile scope
  | .defined body => .defined (Term body)
  | .equal lhs rhs => .equal (Term lhs) (Term rhs)

theorem term_substitute {target : DemandScope.{m,m,m} J} (inputs : DemandSubstitution LProfile scope target)
    {i e} (written : DemandTerm LProfile scope i e) :
    Term (written.substitutePositive inputs) = (Term written).substitutePositive (fun place => Term (inputs place)) := by
  induction written with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op children ih =>
    rcases op with ⟨(root | root) | root, choice⟩
    all_goals exact congrArg (DemandTerm.call (R := RProfile) (RightOp ⟨_, choice⟩)) (funext ih)

theorem test_substitute {target : DemandScope.{m,m,m} J} (inputs : DemandSubstitution LProfile scope target)
    (written : DemandTest LProfile scope) :
    test a b d checkedA checkedB checkedD C (written.substitutePositive inputs) =
      (test a b d checkedA checkedB checkedD C written).substitutePositive (fun place => Term (inputs place)) := by
  cases written with
  | defined body => exact congrArg DemandTest.defined (term_substitute a b d checkedA checkedB checkedD C inputs body)
  | equal left right =>
    exact (congrArg (fun lhs => DemandTest.equal lhs (Term (right.substitutePositive inputs)))
      (term_substitute a b d checkedA checkedB checkedD C inputs left)).trans
      (congrArg (DemandTest.equal ((Term left).substitutePositive (fun place => Term (inputs place))))
        (term_substitute a b d checkedA checkedB checkedD C inputs right))

end Terms

set_option hygiene false in
local notation "Term" => term a b d checkedA checkedB checkedD C
set_option hygiene false in
local notation "Test" => test a b d checkedA checkedB checkedD C

def backGuard : ∀ {arity} (ctx : Signature.Context (LHeader).signature arity), (Context ctx).Guard → ctx.Guard
  | _, .empty, impossible => impossible.elim
  | _, .extend before fields, guard =>
    match (show Sum (Context before).Guard {place // ((fields place).map (index a b d checkedA checkedB checkedD)).isSome} from guard) with
    | .inl earlier => .inl (backGuard before earlier)
    | .inr place => .inr ⟨place.val, by simpa only [Option.isSome_map] using place.property⟩

private theorem backGuard_surjective {arity} (ctx : Signature.Context (LHeader).signature arity) :
    ∀ old : ctx.Guard, ∃ next : (Context ctx).Guard, backGuard a b d checkedA checkedB checkedD ctx next = old := by
  induction ctx with
  | empty => intro impossible; exact impossible.elim
  | extend before fields ih =>
    intro old
    rcases old with earlier | ⟨slot, present⟩
    · obtain ⟨next, same⟩ := ih earlier
      exact ⟨.inl next, congrArg Sum.inl same⟩
    · exact ⟨.inr ⟨slot, by simpa only [Option.isSome_map] using present⟩, rfl⟩

theorem context_test {arity} (ctx : Signature.Context (LHeader).signature arity) (tag : (Context ctx).Guard) :
    (Context ctx).test C tag = Test (ctx.test C (backGuard a b d checkedA checkedB checkedD ctx tag)) := by
  induction ctx with
  | empty => exact tag.elim
  | @extend prior I sort cube earlier fields ih =>
    let weaken : DemandSubstitution LProfile prior.scope (Arity.extend prior I sort cube).scope :=
      fun place => DemandTerm.var (scope := (Arity.extend prior I sort cube).scope) (Sum.inl place)
    rcases tag with before | written
    · simp only [context, Signature.Context.test, backGuard]
      rw [ih before]
      exact (test_substitute a b d checkedA checkedB checkedD C weaken
        (earlier.test C (backGuard a b d checkedA checkedB checkedD earlier before))).symm
    · let present : (fields written.val).isSome := by simpa only [Option.isSome_map] using written.property
      let first := (fields written.val).get present
      have exactField : ((fields written.val).map (index a b d checkedA checkedB checkedD)).get written.property =
          index a b d checkedA checkedB checkedD first := Option.get_map
      let weakenNew : DemandSubstitution RProfile prior.scope (Arity.extend prior I sort cube).scope :=
        fun place => DemandTerm.var (scope := (Arity.extend prior I sort cube).scope) (Sum.inl place)
      let request (fibre : IndexAt (RHeader).signature prior.scope (sort written.val) (cube written.val)) :
          DemandTest RProfile (Arity.extend prior I sort cube).scope :=
        .equal (.project fibre.project (.restrict fibre.restrict (DemandTerm.var (scope := (Arity.extend prior I sort cube).scope)
          (.inr written.val)))) ((fibre.expected.lower C).substitutePositive weakenNew)
      change request (((fields written.val).map (index a b d checkedA checkedB checkedD)).get written.property) = _
      rw [exactField]
      simp only [Signature.Context.test, backGuard, test, term]
      apply congrArg (DemandTest.equal
        (.project first.project (.restrict first.restrict (DemandTerm.var (scope := (Arity.extend prior I sort cube).scope) (.inr written.val)))))
      exact (congrArg (fun body => body.substitutePositive weakenNew) (code_lower a b d checkedA checkedB checkedD C first.expected)).trans
        (term_substitute a b d checkedA checkedB checkedD C weaken (first.expected.lower C)).symm

theorem guard_substitute {arity} (ctx : Signature.Context (LHeader).signature arity)
    {scope : DemandScope.{m,m,m} J} (inputs : DemandSubstitution LProfile arity.scope scope)
    (tag : (Context ctx).Guard) :
    ((Context ctx).test C tag).substitutePositive (fun place => Term (inputs place)) =
      Test ((ctx.test C (backGuard a b d checkedA checkedB checkedD ctx tag)).substitutePositive inputs) := by
  rw [context_test]
  exact (test_substitute a b d checkedA checkedB checkedD C inputs _).symm

theorem prefix_assumption {arity} (ctx : Signature.Context (LHeader).signature arity)
    {query : DemandTest LProfile arity.scope} (written : DeclarativeRaw.PrefixAssumptions C ctx query) :
    DeclarativeRaw.PrefixAssumptions C (Context ctx) (Test query) := by
  obtain ⟨old, rfl⟩ := written
  obtain ⟨tag, read⟩ := backGuard_surjective a b d checkedA checkedB checkedD ctx old
  exact ⟨tag, (context_test a b d checkedA checkedB checkedD C ctx tag).trans
    (congrArg (fun oldTag => Test (ctx.test C oldTag)) read)⟩

def domains (original : Signature.Domains (LHeader).signature) : Signature.Domains (RHeader).signature where
  context op := match op with
    | ⟨.inl root, choice⟩ => Context (original.context ⟨.inl (.inl root), choice⟩)
    | ⟨.inr (.inl root), choice⟩ => Context (original.context ⟨.inl (.inr root), choice⟩)
    | ⟨.inr (.inr root), choice⟩ => Context (original.context ⟨.inr root, choice⟩)

set_option hygiene false in
local notation "Domains" => domains a b d checkedA checkedB checkedD

theorem scoped_domains {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names} (original : source.Scoped) :
    (transportScope a b d checkedA checkedB checkedD original).domains = Domains original.domains := by
  apply congrArg Signature.Domains.mk
  funext op
  rcases op with ⟨root | root | root, choice⟩ <;> rfl

/-- Preserve a supplied typed entailment for the full guard calculus,
    including the actual premises of infinitary constructor applications. -/
theorem entails {scope : DemandScope.{m,m,m} J} (original : Signature.Domains (LHeader).signature)
    {old : DemandTest LProfile scope → Prop} {new : DemandTest RProfile scope → Prop}
    (hypotheses : ∀ query, old query → new (Test query))
    {query : DemandTest LProfile scope} (derivation : DemandTest.Entails (original.templates C) old query) :
    DemandTest.Entails ((Domains original).templates C) new (Test query) := by
  induction derivation with
  | hyp guard => exact .hyp (hypotheses _ guard)
  | lexical name => exact .lexical name
  | leftDefined _ ih => exact .leftDefined ih
  | rightDefined _ ih => exact .rightDefined ih
  | reflexive _ ih => exact .reflexive ih
  | symmetric _ ih => exact .symmetric ih
  | transitive _ _ before after => exact .transitive before after
  | restrict face _ ih => exact .restrict face ih
  | project arrow _ ih => exact .project arrow ih
  | application op args _ _ entries guards =>
    rcases op with ⟨(root | root) | root, choice⟩
    all_goals
      first
      | let op : (LHeader).signature.Operation := ⟨.inl (.inl root), choice⟩
      | let op : (LHeader).signature.Operation := ⟨.inl (.inr root), choice⟩
      | let op : (LHeader).signature.Operation := ⟨.inr root, choice⟩
      refine DemandTest.Entails.application (templates := (Domains original).templates C) (assumptions := new) (RightOp op) (fun place => Term (args place)) entries ?_
      intro tag
      let oldContext := original.context op
      have selected := guard_substitute a b d checkedA checkedB checkedD C oldContext args tag
      exact Eq.mp (congrArg (DemandTest.Entails ((Domains original).templates C) new) selected.symm)
        (guards (backGuard a b d checkedA checkedB checkedD oldContext tag))
  | congruence op before after _ _ defined same =>
    rcases op with ⟨(root | root) | root, choice⟩
    all_goals
      first
      | let op : (LHeader).signature.Operation := ⟨.inl (.inl root), choice⟩
      | let op : (LHeader).signature.Operation := ⟨.inl (.inr root), choice⟩
      | let op : (LHeader).signature.Operation := ⟨.inr root, choice⟩
      exact DemandTest.Entails.congruence (templates := (Domains original).templates C) (assumptions := new) (RightOp op) (fun place => Term (before place))
        (fun place => Term (after place)) defined same

/-- Every constructor required by a licensed expression is licensed at
    the translated argument table, with the exact original guards. -/
theorem licensed {scope : DemandScope.{m,m,m} J} (original : Signature.Domains (LHeader).signature)
    {old : DemandTest LProfile scope → Prop} {new : DemandTest RProfile scope → Prop}
    (hypotheses : ∀ query, old query → new (Test query))
    {i e} {value : Signature.Code (LHeader).signature scope i e} (checked : value.Licensed original C old) :
    (Code value).Licensed (Domains original) C new := by
  induction checked with
  | var name => exact .var name
  | restrict face _ ih => exact .restrict face ih
  | project arrow _ ih => exact .project arrow ih
  | apply op args _ required ih =>
    rcases op with ⟨(root | root) | root, choice⟩
    all_goals
      first
      | let op : (LHeader).signature.Operation := ⟨.inl (.inl root), choice⟩
      | let op : (LHeader).signature.Operation := ⟨.inl (.inr root), choice⟩
      | let op : (LHeader).signature.Operation := ⟨.inr root, choice⟩
      refine Signature.Code.Licensed.apply (RightOp op) (fun place => Code (args place)) ih ?_
      intro tag
      let ctx := original.context op
      let old : DemandSubstitution LProfile ((LProfile).scopeOf op) scope := fun place => (args place).lower C
      have matchArgs : (fun place => (Code (args place)).lower C) = (fun place => Term (old place)) :=
        funext (fun place => code_lower a b d checkedA checkedB checkedD C (args place))
      have matched := (congrArg (((Context ctx).test C tag).substitutePositive) matchArgs).trans
        (guard_substitute a b d checkedA checkedB checkedD C ctx old tag)
      exact Eq.mp (congrArg new matched.symm)
        (hypotheses _ (required (backGuard a b d checkedA checkedB checkedD ctx tag)))

theorem licensed_in_context {arity} (original : Signature.Domains (LHeader).signature) (ctx : Signature.Context (LHeader).signature arity)
    {i e} {body : Signature.Code (LHeader).signature arity.scope i e}
    (checked : body.Licensed original C (DemandTest.Entails (original.templates C) (DeclarativeRaw.PrefixAssumptions C ctx))) :
    (Code body).Licensed (Domains original) C
      (DemandTest.Entails ((Domains original).templates C) (DeclarativeRaw.PrefixAssumptions C (Context ctx))) :=
  licensed a b d checkedA checkedB checkedD C original
    (fun _ => entails a b d checkedA checkedB checkedD C original
      (fun _ => prefix_assumption a b d checkedA checkedB checkedD C ctx)) checked

theorem prefix_typed {arity} (original : Signature.Domains (LHeader).signature) (ctx : Signature.Context (LHeader).signature arity)
    (checked : DeclarativeRaw.PrefixTyped C original ctx) : DeclarativeRaw.PrefixTyped C (Domains original) (Context ctx) := by
  induction ctx with
  | empty => exact True.intro
  | extend base fields ih =>
    refine ⟨ih checked.1, ?_⟩
    intro tag
    let before : {place // (fields place).isSome} := ⟨tag.val, by simpa only [Option.isSome_map] using tag.property⟩
    let old := (fields before.val).get before.property
    have later : ((fields tag.val).map (index a b d checkedA checkedB checkedD)).get tag.property =
      index a b d checkedA checkedB checkedD old := Option.get_map
    change (((fields tag.val).map (index a b d checkedA checkedB checkedD)).get tag.property).expected.Licensed
      (Domains original) C (DemandTest.Entails ((Domains original).templates C) (DeclarativeRaw.PrefixAssumptions C (Context base)))
    rw [later]
    exact licensed_in_context a b d checkedA checkedB checkedD C original base (checked.2 before)

set_option hygiene false in
local notation "Scoped" => transportScope a b d checkedA checkedB checkedD

private theorem equation_licensed (original : Signature.Domains (LHeader).signature) {i e}
    {raw : DeclarativeRaw.Named.Equation VarLabel (LHeader).names i e} (checked : raw.Checked)
    (guarded : checked.body.code.Licensed original C
      (DemandTest.Entails (original.templates C) (DeclarativeRaw.PrefixAssumptions C (original.context checked.op.val)))) :
    let retained := checkedEquation a b d checkedA checkedB checkedD checked
    retained.body.code.Licensed (Domains original) C (DemandTest.Entails ((Domains original).templates C)
      (DeclarativeRaw.PrefixAssumptions C ((Domains original).context retained.op.val))) := by
  rcases checked with ⟨⟨⟨(root | root) | root, choice⟩, found⟩, body⟩
  all_goals exact licensed_in_context a b d checkedA checkedB checkedD C original _ guarded

private theorem endpoint_licensed (original : Signature.Domains (LHeader).signature) {e}
    {raw : DeclarativeRaw.Named.Cell VarLabel (LHeader).names e} (checked : raw.Checked) (side : Bool)
    (guarded : (checked.ends side).code.Licensed original C
      (DemandTest.Entails (original.templates C) (DeclarativeRaw.PrefixAssumptions C (original.context checked.op.val)))) :
    let retained := checkedCell a b d checkedA checkedB checkedD checked
    (retained.ends side).code.Licensed (Domains original) C (DemandTest.Entails ((Domains original).templates C)
      (DeclarativeRaw.PrefixAssumptions C ((Domains original).context retained.op.val))) := by
  rcases checked with ⟨⟨⟨(root | root) | root, choice⟩, found⟩, body⟩
  all_goals exact licensed_in_context a b d checkedA checkedB checkedD C original _ guarded

/-- A fully accepted named source yields the declarative guard and
    computation certificate for the exact reassociated scope. Its
    original policy is used only through the accepted typed evidence. -/
def transportCertificate {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names}
    {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (LHeader).signature) C}
    (accepted : source.Accepted policy) : (Scoped accepted.named).direct.Certificate C := by
  let previous := accepted.certificate
  let next := Scoped accepted.named
  have exactDomains : next.domains = Domains accepted.named.domains := scoped_domains a b d checkedA checkedB checkedD accepted.named
  refine ⟨next.domains, next.directShape.arguments, ?_, ?_, ?_, ?_⟩
  · intro op
    rw [exactDomains]
    rcases op with ⟨root | root | root, choice⟩
    all_goals exact prefix_typed a b d checkedA checkedB checkedD C accepted.named.domains _ (previous.prefixes (LeftOp ⟨_, choice⟩))
  · intro i e rule
    let address : source.IndexAddress := ⟨i, e, rule⟩
    refine ⟨next.directShape.index address, next.directShape.indexRead address, ?_⟩
    rw [exactDomains]
    exact equation_licensed a b d checkedA checkedB checkedD C accepted.named.domains (accepted.named.indices address)
      (previous.index rule).typed
  · intro name
    exact (congrArg (fun head => head.cube) (right_head a b d checkedA checkedB checkedD (accepted.named.cells name).op.val)).symm.trans
      (previous.dimension name)
  · intro name side
    refine ⟨next.directShape.endpoint name side, next.directShape.endpointRead name side, ?_⟩
    rw [exactDomains]
    exact endpoint_licensed a b d checkedA checkedB checkedD C accepted.named.domains (accepted.named.cells name) side
      (previous.face name side).typed

/-- Actual whole body lowering and the actual named scoping pass
    replay before the transported declarative certificate is used. -/
theorem accepted_body_scope_and_certificate (body : Body (J := J) (Left))
    {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names}
    {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (LHeader).signature) C}
    (accepted : source.Accepted policy) (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    (lowered : body.lower (LHeader) sortEq solver = some source) :
    (rightBody a b d body).lower (RHeader) sortEq solver = some (namedSource a b d checkedA checkedB checkedD source) ∧
      (namedSource a b d checkedA checkedB checkedD source).scope sortEq solver = some (Scoped accepted.named) ∧
      Nonempty ((Scoped accepted.named).direct.Certificate C) := by
  have replay := body_scope_replay a b d checkedA checkedB checkedD body accepted.named sortEq solver complete lowered
  exact ⟨replay.1, replay.2, ⟨transportCertificate a b d checkedA checkedB checkedD C accepted⟩⟩

end Guards

end ScopedReassociation

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
