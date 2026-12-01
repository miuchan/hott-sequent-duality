import CubicalSignatureRawPrefixPolicy

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

namespace RawInclusion
variable {SortLabel VarLabel Token A B D AL BL DL : Type m}
  {first : Table SortLabel VarLabel Token A AL}
  {middle : Table SortLabel VarLabel Token B BL}
  {last : Table SortLabel VarLabel Token D DL}
  (inward : RawInclusion first middle) (outward : RawInclusion middle last)

/-- Compose inclusions at the level of the independently written
    lookup tables, retaining the layouts of each external choice. -/
def trans : RawInclusion first last where
  name := outward.name ∘ inward.name
  apply := outward.apply ∘ inward.apply
  layout op := (outward.layout (inward.apply op)).trans (inward.layout op)
  lookup label := by
    change last.rawLookup (outward.name (inward.name label)) = _
    rw [outward.lookup, inward.lookup, Option.map_map]

theorem pull_trans {label : Table.HeadName (RootLabel := AL) (Token := Token)}
    (found : last.RawReference ((inward.trans outward).name label)) :
    (inward.trans outward).pull found = inward.pull (outward.pull found) :=
  Subtype.ext (Option.some.inj (((inward.trans outward).pull found).property.symm.trans
    (inward.pull (outward.pull found)).property))

theorem slot_trans {label : Table.HeadName (RootLabel := AL) (Token := Token)}
    (found : last.RawReference ((inward.trans outward).name label)) (place : (last.rawLayout found.val).Slot) :
    HEq ((inward.trans outward).slot found place) (inward.slot (outward.pull found) (outward.slot found place)) :=
  (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm

private theorem indexed_eq {A : Type _} {B : A → Type _} {X : Type _}
    (data : ∀ a, B a → X) {first next : A} {left : B first} {right : B next}
    (address : first = next) (same : HEq left right) : data first left = data next right := by
  cases address
  exact congrArg (data first) (eq_of_heq same)

private theorem indexed_heq {A : Type _} {B : A → Type _} (data : ∀ a, B a)
    {first next : A} (same : first = next) : HEq (data first) (data next) := by
  cases same
  rfl

variable {J : SortCategory.{m,m}}

theorem term_trans (raw : Term (J := J) first) :
    (inward.trans outward).term raw = outward.term (inward.term raw) := by
  induction raw with
  | var _ => rfl
  | restrict fromCube toCube sub _ ih =>
    exact congrArg (Term.restrict fromCube toCube sub) ih
  | project fromSort toSort arrow _ ih =>
    exact congrArg (Term.project fromSort toSort arrow) ih
  | call label args ih =>
    rw [RawInclusion.term, RawInclusion.term, RawInclusion.term]
    apply congrArg (Term.call (outward.name (inward.name label)))
    funext ref place
    let direct := (inward.trans outward).pull ref
    let slot := (inward.trans outward).slot ref place
    have child := indexed_eq args (pull_trans inward outward ref) (slot_trans inward outward ref place)
    exact (ih direct slot).trans (congrArg (fun body => outward.term (inward.term body)) child)

theorem bindings_trans {label : Table.HeadName (RootLabel := AL) (Token := Token)}
    (names : ∀ ref : first.RawReference label, Names VarLabel (first.rawLayout ref.val).Slot)
    (ref : last.RawReference ((inward.trans outward).name label)) :
    (inward.trans outward).bindings names ref = outward.bindings (inward.bindings names) ref := by
  apply eq_of_heq
  exact (cast_heq _ _).trans ((indexed_heq names (pull_trans inward outward ref)).trans
    ((cast_heq _ _).trans (cast_heq _ _)).symm)

theorem index_trans (raw : Index (J := J) first) :
    (inward.trans outward).index raw = outward.index (inward.index raw) :=
  congrArg (Index.mk raw.parent raw.dimension raw.observe) (term_trans inward outward raw.expected)

theorem domains_trans {layout} (raw : Domains (J := J) first layout) :
    (inward.trans outward).domains raw = outward.domains (inward.domains raw) := by
  induction raw with
  | empty => rfl
  | extend previous names fields ih =>
    change Domains.extend ((inward.trans outward).domains previous) names _ =
      Domains.extend (outward.domains (inward.domains previous)) names _
    rw [ih]
    apply congrArg (Domains.extend _ names)
    funext pos
    change (fields pos).map (inward.trans outward).index = ((fields pos).map inward.index).map outward.index
    cases fields pos with
    | none => rfl
    | some idx => exact congrArg some (index_trans inward outward idx)

theorem equation_trans {i d} (raw : Equation (J := J) first i d) :
    (inward.trans outward).equation raw = outward.equation (inward.equation raw) := by
  have bindings := funext (bindings_trans inward outward raw.names)
  have result : ∀ ref, ((inward.trans outward).equation raw).rhs ref =
      (outward.equation (inward.equation raw)).rhs ref := by
    intro ref
    exact (term_trans inward outward (raw.rhs ((inward.trans outward).pull ref))).trans
      (congrArg (fun address => outward.term (inward.term (raw.rhs address))) (pull_trans inward outward ref))
  change Equation.mk ((inward.trans outward).name raw.subject) raw.observe _ _ =
    Equation.mk ((inward.trans outward).name raw.subject) raw.observe _ _
  exact (congrArg (fun chosen => Equation.mk _ raw.observe chosen ((inward.trans outward).equation raw).rhs) bindings).trans
    (congrArg (Equation.mk _ raw.observe (outward.bindings (inward.bindings raw.names))) (funext result))

theorem cell_trans (raw : Cell (J := J) first) :
    (inward.trans outward).cell raw = outward.cell (inward.cell raw) := by
  have bindings := funext (bindings_trans inward outward raw.names)
  have result : ∀ ref side, ((inward.trans outward).cell raw).endpoint ref side =
      (outward.cell (inward.cell raw)).endpoint ref side := by
    intro ref side
    exact (term_trans inward outward (raw.endpoint ((inward.trans outward).pull ref) side)).trans
      (congrArg (fun address => outward.term (inward.term (raw.endpoint address side))) (pull_trans inward outward ref))
  change Cell.mk ((inward.trans outward).name raw.subject) raw.dimension _ _ =
    Cell.mk ((inward.trans outward).name raw.subject) raw.dimension _ _
  exact (congrArg (fun chosen => Cell.mk _ raw.dimension chosen ((inward.trans outward).cell raw).endpoint) bindings).trans
    (congrArg (Cell.mk _ raw.dimension (outward.bindings (inward.bindings raw.names))) (funext fun ref => funext (result ref)))

section Faithful

variable (insert : RawInclusion first last)

private def argumentSlot {name : Table.HeadName (RootLabel := AL) (Token := Token)}
    (ref : first.RawReference name) (position : (first.rawLayout ref.val).Slot) :
    (last.rawLayout (insert.includeReference ref).val).Slot :=
  cast (congrArg Layout.Slot (insert.layout ref.val).symm) position

private theorem argument_slot_inverse {name : Table.HeadName (RootLabel := AL) (Token := Token)}
    (ref : first.RawReference name) (position : (first.rawLayout ref.val).Slot) :
    HEq (insert.slot (insert.includeReference ref) (argumentSlot insert ref position)) position :=
  (cast_heq _ _).trans (cast_heq _ _)

private theorem argument_at {name : Table.HeadName (RootLabel := AL) (Token := Token)}
    (args : ∀ ref : first.RawReference name, (first.rawLayout ref.val).Slot → Term (J := J) first)
    (ref : first.RawReference name) (position : (first.rawLayout ref.val).Slot) :
    args (insert.pull (insert.includeReference ref)) (insert.slot (insert.includeReference ref) (argumentSlot insert ref position)) =
      args ref position :=
  indexed_eq args (insert.pull_include ref) (argument_slot_inverse insert ref position)

variable (namesInjective : ∀ {a b}, insert.name a = insert.name b → a = b)

include namesInjective in
/-- Raw lookup injectivity on names suffices for reflection. At a call,
    every actual source argument can be observed at its included slot. -/
theorem term_inj {one two : Term (J := J) first} (same : insert.term one = insert.term two) : one = two := by
  induction one generalizing two with
  | var name =>
    cases two <;> simp only [RawInclusion.term] at same
    all_goals first | exact congrArg Term.var (Term.var.inj same) | cases same
  | restrict d e face child ih =>
    cases two <;> simp only [RawInclusion.term] at same
    case restrict =>
      obtain ⟨rfl, rfl, geometry, result⟩ := Term.restrict.inj same
      cases geometry
      exact congrArg (Term.restrict d e face) (ih result)
    all_goals cases same
  | project i k arrow child ih =>
    cases two <;> simp only [RawInclusion.term] at same
    case project =>
      obtain ⟨rfl, rfl, geometry, result⟩ := Term.project.inj same
      cases geometry
      exact congrArg (Term.project i k arrow) (ih result)
    all_goals cases same
  | call head args ih =>
    cases two <;> simp only [RawInclusion.term] at same
    case call newHead newArgs =>
      obtain ⟨named, _⟩ := Term.call.inj same
      have sameHead := namesInjective named
      subst newHead
      have exactArgs := eq_of_heq (Term.call.inj same).2
      refine congrArg (Term.call head) (funext fun ref => funext fun pos => ih ref pos ?_)
      have reads := congrFun (congrFun exactArgs (insert.includeReference ref)) (argumentSlot insert ref pos)
      exact (congrArg insert.term (argument_at insert args ref pos)).symm.trans
        (reads.trans (congrArg insert.term (argument_at insert newArgs ref pos)))
    all_goals cases same

theorem bindings_inj {name : Table.HeadName (RootLabel := AL) (Token := Token)}
    {one two : ∀ ref : first.RawReference name, Names VarLabel (first.rawLayout ref.val).Slot}
    (same : insert.bindings one = insert.bindings two) : one = two := by
  funext ref
  have first : HEq (insert.bindings one (insert.includeReference ref)) (one ref) :=
    (cast_heq _ _).trans (indexed_heq one (insert.pull_include ref))
  have next : HEq (insert.bindings two (insert.includeReference ref)) (two ref) :=
    (cast_heq _ _).trans (indexed_heq two (insert.pull_include ref))
  exact eq_of_heq (first.symm.trans ((heq_of_eq (congrFun same (insert.includeReference ref))).trans next))

include namesInjective in
theorem index_inj {one two : Index (J := J) first} (same : insert.index one = insert.index two) : one = two := by
  rcases one with ⟨parent, dim, observed, expected⟩
  rcases two with ⟨parent', dim', observed', expected'⟩
  obtain ⟨rfl, rfl, metadata, child⟩ := Index.mk.inj same
  cases metadata
  exact congrArg (Index.mk parent dim observed) (term_inj insert namesInjective child)

include namesInjective in
theorem domains_inj {layout} {one two : Domains (J := J) first layout}
    (same : insert.domains one = insert.domains two) : one = two := by
  induction one with
  | empty => cases two; rfl
  | extend before names fields ih =>
    cases two with
    | extend earlier bind nextFields =>
      obtain ⟨original, rfl, fieldEq⟩ := Domains.extend.inj same
      have previous := ih original
      subst earlier
      apply congrArg (Domains.extend before names)
      funext slot
      have point : (fields slot).map insert.index = (nextFields slot).map insert.index := congrFun fieldEq slot
      cases oneField : fields slot <;> cases nextField : nextFields slot <;> simp only [oneField, nextField, Option.map_some, Option.map_none] at point
      · rfl
      · cases point
      · cases point
      · exact congrArg some (index_inj insert namesInjective (Option.some.inj point))

include namesInjective in
theorem equation_inj {i d} {one two : Equation (J := J) first i d}
    (same : insert.equation one = insert.equation two) : one = two := by
  rcases one with ⟨head, obs, names, rhs⟩
  rcases two with ⟨head', obs', names', rhs'⟩
  obtain ⟨named, rfl, bindings, result⟩ := Equation.mk.inj same
  have exactHead : head = head' := namesInjective named
  subst head'
  have exactNames : names = names' := bindings_inj insert (eq_of_heq bindings)
  cases exactNames
  have right : rhs = rhs' := by
    funext ref
    apply term_inj insert namesInjective
    exact (insert.equation_rhs ⟨head, obs, names, rhs⟩ ref).symm.trans
      ((congrFun (eq_of_heq result) (insert.includeReference ref)).trans
        (insert.equation_rhs ⟨head, obs, names, rhs'⟩ ref))
  cases right
  rfl

include namesInjective in
theorem cell_inj {one two : Cell (J := J) first} (same : insert.cell one = insert.cell two) : one = two := by
  rcases one with ⟨head, dimension, names, endpoint⟩
  rcases two with ⟨head', dimension', names', endpoint'⟩
  obtain ⟨named, rfl, bindings, result⟩ := Cell.mk.inj same
  have exactHead : head = head' := namesInjective named
  subst head'
  have exactNames : names = names' := bindings_inj insert (eq_of_heq bindings)
  cases exactNames
  have ends : endpoint = endpoint' := by
    funext ref side
    apply term_inj insert namesInjective
    exact (insert.cell_endpoint ⟨head, dimension, names, endpoint⟩ ref side).symm.trans
      ((congrFun (congrFun (eq_of_heq result) (insert.includeReference ref)) side).trans
        (insert.cell_endpoint ⟨head, dimension, names, endpoint'⟩ ref side))
  cases ends
  rfl

end Faithful

end RawInclusion

namespace NestedTyping

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (base : Signature J) {A B : Type m} (first : A → base.Constructor) (next : B → A)
  {scope : DemandScope.{m,m,m} J}

theorem term_compose {i d} (value : DemandTerm ((OperationReindex.indexed base (first ∘ next)).profile C) scope i d) :
    OperationReindex.term base first C (OperationReindex.term (OperationReindex.indexed base first) next C value) =
      OperationReindex.term base (first ∘ next) C value := by
  induction value with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op _ ih =>
    exact congrArg (DemandTerm.call (R := base.profile C) (OperationReindex.operation base (first ∘ next) op)) (funext ih)

theorem test_compose (value : DemandTest ((OperationReindex.indexed base (first ∘ next)).profile C) scope) :
    OperationReindex.test base first C (OperationReindex.test (OperationReindex.indexed base first) next C value) =
      OperationReindex.test base (first ∘ next) C value := by
  cases value with
  | defined term => exact congrArg DemandTest.defined (term_compose base first next term)
  | equal left right =>
    change DemandTest.equal
      (OperationReindex.term base first C (OperationReindex.term (OperationReindex.indexed base first) next C left))
      (OperationReindex.term base first C (OperationReindex.term (OperationReindex.indexed base first) next C right)) =
      DemandTest.equal (OperationReindex.term base (first ∘ next) C left) (OperationReindex.term base (first ∘ next) C right)
    rw [term_compose, term_compose]

open GuardTransitivity.Local (PrefixSupport)

section Policies

variable (firstInjective : ∀ {a b}, first a = first b → a = b)
  (nextInjective : ∀ {a b}, next a = next b → a = b)
  (wide : DeclarativeRaw.Named.Source.GuardPolicy (sig := base) C)

set_option hygiene false in
local notation "MidPolicy" => OperationReindex.pullPolicy base first firstInjective wide
set_option hygiene false in
local notation "NestedPolicy" => OperationReindex.pullPolicy (OperationReindex.indexed base first) next nextInjective (MidPolicy)
set_option hygiene false in
local notation "DirectPolicy" => OperationReindex.pullPolicy base (first ∘ next) (fun proof => nextInjective (firstInjective proof)) wide

/-- Guard certification is independent of taking a nested or direct
    restriction, with the exact outer guard test in both routes. -/
theorem earlier_policy_coherent {arity} (context : Context (OperationReindex.indexed base (first ∘ next)) arity)
    (query : DemandTest ((OperationReindex.indexed base (first ∘ next)).profile C) arity.scope) :
    ((NestedPolicy).earlier context).CertifiedQuery query ↔ ((DirectPolicy).earlier context).CertifiedQuery query := by
  have inMid := OperationReindex.pullSupport_exact (OperationReindex.indexed base first) next context
    ((MidPolicy).earlier (OperationReindex.context (OperationReindex.indexed base first) next context)) nextInjective query
  have inWhole := OperationReindex.pullSupport_exact base first
    (OperationReindex.context (OperationReindex.indexed base first) next context)
    (wide.earlier (OperationReindex.context base first (OperationReindex.context (OperationReindex.indexed base first) next context))) firstInjective
    (OperationReindex.test (OperationReindex.indexed base first) next C query)
  have direct := OperationReindex.pullSupport_exact base (first ∘ next) context
    (wide.earlier (OperationReindex.context base (first ∘ next) context))
    (fun proof => nextInjective (firstInjective proof)) query
  refine inMid.trans (inWhole.trans ?_)
  erw [OperationReindex.context_compose, test_compose]
  exact direct.symm

theorem law_policy_coherent (op : (OperationReindex.indexed base (first ∘ next)).Operation)
    (context : Context (OperationReindex.indexed base (first ∘ next)) ((OperationReindex.indexed base (first ∘ next)).head op).inputs)
    (query : DemandTest ((OperationReindex.indexed base (first ∘ next)).profile C)
      ((OperationReindex.indexed base (first ∘ next)).head op).inputs.scope) :
    ((NestedPolicy).law op context).CertifiedQuery query ↔ ((DirectPolicy).law op context).CertifiedQuery query := by
  let midOp := OperationReindex.operation (OperationReindex.indexed base first) next op
  have inMid := OperationReindex.pullSupport_exact (OperationReindex.indexed base first) next context
    ((MidPolicy).law midOp (OperationReindex.context (OperationReindex.indexed base first) next context)) nextInjective query
  have inWhole := OperationReindex.pullSupport_exact base first
    (OperationReindex.context (OperationReindex.indexed base first) next context)
    (wide.law (OperationReindex.operation base first midOp)
      (OperationReindex.context base first (OperationReindex.context (OperationReindex.indexed base first) next context)))
    firstInjective (OperationReindex.test (OperationReindex.indexed base first) next C query)
  have direct := OperationReindex.pullSupport_exact base (first ∘ next) context
    (wide.law (OperationReindex.operation base (first ∘ next) op) (OperationReindex.context base (first ∘ next) context))
    (fun proof => nextInjective (firstInjective proof)) query
  refine inMid.trans (inWhole.trans ?_)
  erw [OperationReindex.context_compose, test_compose]
  exact direct.symm

end Policies
section TypedFaithfulness

variable (includes : ∀ {x y}, first x = first y → x = y)

private def restored (sig : Signature J) : ∀ {i d}, DemandTerm (sig.profile C) scope i d → Code sig scope i d
  | _, _, .var name => .var name
  | _, _, .restrict face before => .restrict face (restored sig before)
  | _, _, .project arrow before => .project arrow (restored sig before)
  | _, _, .call op args => .apply op (fun slot => restored sig (args slot))

include C in
private theorem restored_lower (sig : Signature J) {i d} (term : Code sig scope i d) :
    restored sig (term.lower C) = term := by
  induction term with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (Code.restrict face) ih
  | project arrow _ ih => exact congrArg (Code.project arrow) ih
  | apply op _ ih => exact congrArg (Code.apply op) (funext ih)

include includes C in
theorem code_inj {i d} {one two : Code (OperationReindex.indexed base first) scope i d}
    (same : OperationReindex.code base first one = OperationReindex.code base first two) :
    one = two := by
  have lowered := congrArg (fun written => written.lower C) same
  rw [OperationReindex.lower_code, OperationReindex.lower_code] at lowered
  have exact := eq_of_heq (OperationReindex.term_heq base first includes (one.lower C) (two.lower C) rfl rfl (heq_of_eq lowered))
  exact (restored_lower (C := C) _ one).symm.trans
    ((congrArg (restored (OperationReindex.indexed base first)) exact).trans (restored_lower (C := C) _ two))

include includes C in
theorem index_inj {arity : Arity J} {i d}
    {one two : IndexAt (OperationReindex.indexed base first) arity.scope i d}
    (same : OperationReindex.index base first one = OperationReindex.index base first two) :
    one = two := by
  rcases one with ⟨parent, dim, arrow, face, source⟩
  rcases two with ⟨parent', dim', arrow', face', destination⟩
  obtain ⟨rfl, rfl, geometry, signed, code⟩ := IndexAt.mk.inj same
  cases geometry
  cases signed
  exact congrArg (IndexAt.mk parent dim arrow face) (code_inj (C := C) base first includes (eq_of_heq code))

include includes C in
theorem context_inj {arity} {one two : Context (OperationReindex.indexed base first) arity}
    (same : OperationReindex.context base first one = OperationReindex.context base first two) :
    one = two := by
  induction one with
  | empty => cases two; rfl
  | extend preceding fields ih =>
    cases two with
    | extend past nextFields =>
      obtain ⟨old, present⟩ := Context.extend.inj same
      have agreed := ih old
      subst past
      apply congrArg (Context.extend preceding)
      funext slot
      have field : (fields slot).map (OperationReindex.index base first) =
          (nextFields slot).map (OperationReindex.index base first) := congrFun present slot
      cases a : fields slot <;> cases b : nextFields slot <;> simp only [a,b,Option.map_some,Option.map_none] at field
      · rfl
      · cases field
      · cases field
      · exact congrArg some (index_inj (C := C) base first includes (Option.some.inj field))

include includes C in
theorem equation_inj {i d}
    {one two : Signature.Equation (OperationReindex.indexed base first) i d}
    (same : OperationReindex.equation base first one = OperationReindex.equation base first two) : one = two := by
  rcases one with ⟨op, face, map, outcome⟩
  rcases two with ⟨op', face', map', outcome'⟩
  obtain ⟨operation, shape, arrow, code⟩ := Signature.Equation.mk.inj same
  have exactOp : op = op' := OperationReindex.operation_inj base first includes operation
  subst op'
  cases shape
  cases arrow
  exact congrArg (Signature.Equation.mk op face map) (code_inj (C := C) base first includes (eq_of_heq code))

include includes C in
theorem cell_inj {one two : HeaderInclusion.CellData (OperationReindex.indexed base first)}
    (same : HeaderInclusion.reindexCell base first one = HeaderInclusion.reindexCell base first two) : one = two := by
  rcases one with ⟨dim, op, shape, ends⟩
  rcases two with ⟨dim', op', shape', ends'⟩
  obtain ⟨rfl, body⟩ := Sigma.mk.inj same
  obtain ⟨operation, rest⟩ := Sigma.mk.inj (eq_of_heq body)
  have exactOp : op = op' := OperationReindex.operation_inj base first includes operation
  subst op'
  have all := IdentityConstructor.mk.inj (eq_of_heq rest)
  have endsEq : ends = ends' :=
    funext fun side => code_inj (C := C) base first includes (congrFun all side)
  cases endsEq
  rfl

theorem cell_compose (value : HeaderInclusion.CellData (OperationReindex.indexed base (first ∘ next))) :
    HeaderInclusion.reindexCell base first (HeaderInclusion.reindexCell (OperationReindex.indexed base first) next value) =
      HeaderInclusion.reindexCell base (first ∘ next) value := by
  rcases value with ⟨dim, op, shape, endpoints⟩
  apply congrArg (Sigma.mk dim)
  apply congrArg (Sigma.mk (OperationReindex.operation base (first ∘ next) op))
  apply congrArg (IdentityConstructor.mk (sig := base)
    (op := OperationReindex.operation base (first ∘ next) op) (d := dim) shape)
  funext side
  exact OperationReindex.code_compose base first next (endpoints side)

end TypedFaithfulness

end NestedTyping

namespace RawPrefixRecovery

variable {SortLabel VarLabel Token Root Label : Type m}
  (whole : Table SortLabel VarLabel Token Root Label)

theorem names_include (visible : Root → Prop) (name : {label : Label // StableName (whole := whole) visible label}) :
    ((table whole visible).names.lookup name).map Subtype.val = whole.names.lookup name.val := by
  change ((whole.names.lookup name.val).attach.map (fun found =>
      (⟨found.val, name.property found.val found.property⟩ : {root : Root // visible root}))).map Subtype.val = _
  rw [Option.map_map]
  exact Option.attach_map_subtype_val _

private theorem names_selected (visible : Root → Prop)
    (name : {label : Label // StableName (whole := whole) visible label}) {root : Root}
    (found : whole.names.lookup name.val = some root) :
    (table whole visible).names.lookup name = some ⟨root, name.property root found⟩ := by
  have picked := (names_include whole visible name).trans found
  obtain ⟨source, lookup, same⟩ := Option.map_eq_some_iff.mp picked
  exact lookup.trans (congrArg some (Subtype.ext same))

namespace Nested

variable (first second : Root → Prop)

set_option hygiene false in
local notation "Both" => (fun root => first root ∧ second root)
set_option hygiene false in
local notation "Mid" => table whole first
set_option hygiene false in
local notation "Direct" => table whole Both
set_option hygiene false in
local notation "LiftSecond" => (fun root : {r : Root // first r} => second root.val)
set_option hygiene false in
local notation "NestedTable" => table Mid LiftSecond
set_option hygiene false in
local notation "MidNames" => {label : Label // StableName (whole := whole) first label}
set_option hygiene false in
local notation "NestedNames" => {label : MidNames // StableName (whole := Mid) LiftSecond label}
set_option hygiene false in
local notation "DirectNames" => {label : Label // StableName (whole := whole) Both label}

def flattenRoot (value : {root : {root : Root // first root} // second root.val}) : {root : Root // Both root} :=
  ⟨value.val.val, value.val.property, value.property⟩

def nestRoot (value : {root : Root // Both root}) : {root : {root : Root // first root} // second root.val} :=
  ⟨⟨value.val, value.property.1⟩, value.property.2⟩

theorem flatten_root_roundtrip (value : {root : Root // Both root}) :
    flattenRoot first second (nestRoot first second value) = value := rfl

theorem nest_root_roundtrip (value : {root : {root : Root // first root} // second root.val}) :
    nestRoot first second (flattenRoot first second value) = value := rfl

def flattenName (name : NestedNames) : DirectNames :=
  ⟨name.val.val, fun root lookup =>
    let inFirst := name.val.property root lookup
    ⟨inFirst, name.property ⟨root, inFirst⟩ (names_selected whole first name.val lookup)⟩⟩

def nestName (name : DirectNames) : NestedNames :=
  ⟨⟨name.val, fun root found => (name.property root found).1⟩, fun root lookup =>
    let earlier := names_include whole first ⟨name.val, fun root found => (name.property root found).1⟩
    let found := earlier.symm.trans (congrArg (Option.map Subtype.val) lookup)
    (name.property root.val found).2⟩

theorem flatten_name_roundtrip (value : DirectNames) :
    flattenName whole first second (nestName whole first second value) = value := rfl

theorem nest_name_roundtrip (value : NestedNames) :
    nestName whole first second (flattenName whole first second value) = value := rfl

private def flattenedOperation (op : (NestedTable).RawOperation) : (Direct).RawOperation :=
  ⟨flattenRoot first second op.1, op.2⟩

private theorem include_operations_inj (visible : Root → Prop)
    {one two : (table whole visible).RawOperation}
    (same : (inclusion whole visible).apply one = (inclusion whole visible).apply two) : one = two := by
  rcases one with ⟨root, choice⟩
  rcases two with ⟨next, picked⟩
  have equalRoot : root = next := Subtype.ext (congrArg Sigma.fst same)
  subst next
  exact Sigma.ext rfl (Sigma.mk.inj same).2

theorem include_name_inj (visible : Root → Prop)
    {one two : Table.HeadName (RootLabel := {label : Label // StableName (whole := whole) visible label}) (Token := Token)}
    (same : (inclusion whole visible).name one = (inclusion whole visible).name two) : one = two :=
  Prod.ext (Subtype.ext (congrArg Prod.fst same))
    (congrArg (fun head : Table.HeadName (RootLabel := Label) (Token := Token) => head.2) same)

private theorem map_inj {X Y : Type m} (f : X → Y) (injects : ∀ {x y}, f x = f y → x = y)
    {first next : Option X} (same : first.map f = next.map f) : first = next := by
  cases first <;> cases next
  · rfl
  · cases same
  · cases same
  · exact congrArg some (injects (Option.some.inj same))

/-- Change nested prefix addresses to the direct prefix addresses.
    Every retained lookup and external choice is unchanged. -/
def flatten : RawInclusion NestedTable Direct where
  name head := (flattenName whole first second head.1, head.2)
  apply := flattenedOperation whole first second
  layout _ := rfl
  lookup head := by
    apply map_inj (inclusion whole Both).apply (include_operations_inj whole Both)
    rw [← (inclusion whole Both).lookup, Option.map_map]
    exact ((inclusion Mid LiftSecond).trans (inclusion whole first)).lookup head

theorem flatten_composite :
    (flatten whole first second).trans (inclusion whole Both) = (inclusion Mid LiftSecond).trans (inclusion whole first) :=
  rfl

set_option hygiene false in
local notation "MidInto" => inclusion whole first
set_option hygiene false in
local notation "NestedInto" => inclusion Mid LiftSecond
set_option hygiene false in
local notation "DirectInto" => inclusion whole Both
set_option hygiene false in
local notation "Flat" => flatten whole first second

section RawComparison

variable {J : SortCategory.{m,m}}

theorem domain_flatten_exact {layout} (nested : Domains (J := J) NestedTable layout) (direct : Domains (J := J) Direct layout)
    (shared : (MidInto).domains ((NestedInto).domains nested) = (DirectInto).domains direct) :
    (Flat).domains nested = direct := by
  apply RawInclusion.domains_inj (DirectInto) (fun same => include_name_inj whole Both same)
  rw [← RawInclusion.domains_trans, flatten_composite, RawInclusion.domains_trans]
  exact shared

theorem index_flatten_exact {i d} (nested : Equation (J := J) NestedTable i d) (direct : Equation (J := J) Direct i d)
    (shared : (MidInto).equation ((NestedInto).equation nested) = (DirectInto).equation direct) :
    (Flat).equation nested = direct := by
  apply RawInclusion.equation_inj (DirectInto) (fun same => include_name_inj whole Both same)
  rw [← RawInclusion.equation_trans, flatten_composite, RawInclusion.equation_trans]
  exact shared

theorem cell_flatten_exact (nested : Cell (J := J) NestedTable) (direct : Cell (J := J) Direct)
    (shared : (MidInto).cell ((NestedInto).cell nested) = (DirectInto).cell direct) :
    (Flat).cell nested = direct := by
  apply RawInclusion.cell_inj (DirectInto) (fun same => include_name_inj whole Both same)
  rw [← RawInclusion.cell_trans, flatten_composite, RawInclusion.cell_trans]
  exact shared

end RawComparison

section Actual

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (body : Body (J := J) whole)
  {policy : ∀ header : Table.Checked sorts whole, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  (compiler : Independent.Compiled body sortEq Assembly.classical policy)
  (middleLaws : LawSelection whole body) (middleClosed : Closed whole first body compiler middleLaws)

set_option hygiene false in
local notation "MidSource" => recoverSource whole first body compiler middleLaws middleClosed
set_option hygiene false in
local notation "MidBody" => ((MidSource).assembled whole first body compiler middleLaws).raw
set_option hygiene false in
local notation "MidCompiler" => compiledPrefix whole first body compiler middleLaws middleClosed
set_option hygiene false in
local notation "MidHeader" => (MidCompiler).headers

variable (nestedLaws : LawSelection Mid MidBody) (nestedClosed : Closed Mid LiftSecond MidBody MidCompiler nestedLaws)
  (directLaws : LawSelection whole body) (directClosed : Closed whole Both body compiler directLaws)

set_option hygiene false in
local notation "NestedSource" => recoverSource Mid LiftSecond MidBody MidCompiler nestedLaws nestedClosed
set_option hygiene false in
local notation "DirectSource" => recoverSource whole Both body compiler directLaws directClosed
set_option hygiene false in
local notation "NestedBody" => ((NestedSource).assembled Mid LiftSecond MidBody MidCompiler nestedLaws).raw
set_option hygiene false in
local notation "DirectBody" => ((DirectSource).assembled whole Both body compiler directLaws).raw
set_option hygiene false in
local notation "NestedHeader" => checkedHeader Mid LiftSecond MidHeader
set_option hygiene false in
local notation "DirectHeader" => checkedHeader whole Both compiler.headers
set_option hygiene false in
local notation "MidRoot" => (fun value : {root : Root // first root} => value.val)
set_option hygiene false in
local notation "NestedRoot" => (fun value : {root : {root : Root // first root} // second root.val} => value.val)
set_option hygiene false in
local notation "DirectRoot" => (fun value : {root : Root // Both root} => value.val)

/-- The raw arguments read at every actual nested external choice
    become the literal direct raw arguments after flattening. -/
theorem compiled_raw_domain (op : (NestedHeader).signature.Operation) :
    let directOp := OperationReindex.operation (DirectHeader).signature (flattenRoot first second) op
    (Flat).domains ((NestedBody).arguments ((NestedHeader).rawOperation op)) =
      (DirectBody).arguments ((DirectHeader).rawOperation directOp) := by
  intro directOp
  apply domain_flatten_exact whole first second
  have atNested := (NestedSource).raw_domain Mid LiftSecond MidBody MidCompiler nestedLaws op
  have atMiddle := (MidSource).raw_domain whole first body compiler middleLaws
    (OperationReindex.operation (MidHeader).signature NestedRoot op)
  have atDirect := (DirectSource).raw_domain whole Both body compiler directLaws directOp
  exact (congrArg (MidInto).domains atNested).trans (atMiddle.trans atDirect.symm)

/-- Compare the actual selected original address in either law
    family, retaining its complete raw dependency and observation. -/
theorem compiled_raw_index {i d}
    (nested : {name : (MidBody).IndexLaw i d // nestedLaws.index name})
    (direct : {name : body.IndexLaw i d // directLaws.index name})
    (address : nested.val.val = direct.val) :
    (Flat).equation ((NestedBody).index nested) = (DirectBody).index direct := by
  apply index_flatten_exact whole first second
  have atNested := (NestedSource).raw_index Mid LiftSecond MidBody MidCompiler nestedLaws nested
  have atMiddle := (MidSource).raw_index whole first body compiler middleLaws nested.val
  have atDirect := (DirectSource).raw_index whole Both body compiler directLaws direct
  exact (congrArg (MidInto).equation atNested).trans
    (atMiddle.trans ((congrArg body.index address).trans atDirect.symm))

theorem compiled_raw_cell
    (nested : {name : (MidBody).Identity // nestedLaws.cell name})
    (direct : {name : body.Identity // directLaws.cell name})
    (address : nested.val.val = direct.val) :
    (Flat).cell ((NestedBody).identity nested) = (DirectBody).identity direct := by
  apply cell_flatten_exact whole first second
  have atNested := (NestedSource).raw_cell Mid LiftSecond MidBody MidCompiler nestedLaws nested
  have atMiddle := (MidSource).raw_cell whole first body compiler middleLaws nested.val
  have atDirect := (DirectSource).raw_cell whole Both body compiler directLaws direct
  exact (congrArg (MidInto).cell atNested).trans
    (atMiddle.trans ((congrArg body.identity address).trans atDirect.symm))

set_option hygiene false in
local notation "NestedCompiler" => compiledPrefix Mid LiftSecond MidBody MidCompiler nestedLaws nestedClosed
set_option hygiene false in
local notation "DirectCompiler" => compiledPrefix whole Both body compiler directLaws directClosed
set_option hygiene false in
local notation "OuterWritten" => compiler.result.certificate.lower
set_option hygiene false in
local notation "MidWritten" => (MidCompiler).result.certificate.lower
set_option hygiene false in
local notation "NestedWritten" => (NestedCompiler).result.certificate.lower
set_option hygiene false in
local notation "DirectWritten" => (DirectCompiler).result.certificate.lower
set_option hygiene false in
local notation "FlatRoot" => flattenRoot first second

theorem compiled_context (op : (NestedHeader).signature.Operation) :
    OperationReindex.context (DirectHeader).signature FlatRoot ((NestedWritten).domains.context op) =
      (DirectWritten).domains.context (OperationReindex.operation (DirectHeader).signature FlatRoot op) := by
  apply NestedTyping.context_inj (C := C) compiler.headers.signature DirectRoot (fun same => Subtype.ext same)
  let source := (NestedWritten).domains.context op
  let midOp := OperationReindex.operation (MidHeader).signature NestedRoot op
  let directOp := OperationReindex.operation (DirectHeader).signature FlatRoot op
  have fromNested : OperationReindex.context (MidHeader).signature NestedRoot source = (MidWritten).domains.context midOp :=
    (NestedSource).domainTyped op
  have fromMid : OperationReindex.context compiler.headers.signature MidRoot ((MidWritten).domains.context midOp) =
      (OuterWritten).domains.context (OperationReindex.operation compiler.headers.signature MidRoot midOp) :=
    (MidSource).domainTyped midOp
  have fromDirect : OperationReindex.context compiler.headers.signature DirectRoot ((DirectWritten).domains.context directOp) =
      (OuterWritten).domains.context (OperationReindex.operation compiler.headers.signature DirectRoot directOp) :=
    (DirectSource).domainTyped directOp
  have composed :=
    (OperationReindex.context_compose compiler.headers.signature DirectRoot FlatRoot source).trans
      (OperationReindex.context_compose compiler.headers.signature MidRoot NestedRoot source).symm
  have seen := congrArg (fun scope => OperationReindex.context compiler.headers.signature MidRoot scope) fromNested
  exact composed.trans (seen.trans (fromMid.trans fromDirect.symm))

private def indexAddress {i d} (name : body.IndexLaw i d) : (OuterWritten).IndexLaw i d :=
  cast (AppendConstruction.acceptedIndexType compiler.bodyRead compiler.result).symm name

theorem compiled_observation {i d}
    (nested : {name : (MidBody).IndexLaw i d // nestedLaws.index name})
    (direct : {name : body.IndexLaw i d // directLaws.index name})
    (address : nested.val.val = direct.val) :
    OperationReindex.equation (DirectHeader).signature FlatRoot ((NestedWritten).indexEquation nested) =
      (DirectWritten).indexEquation direct := by
  apply NestedTyping.equation_inj (C := C) compiler.headers.signature DirectRoot (fun same => Subtype.ext same)
  let source := (NestedWritten).indexEquation nested
  have fromNested : OperationReindex.equation (MidHeader).signature NestedRoot source =
      (MidWritten).indexEquation nested.val := (NestedSource).indexTyped nested
  have fromMid : OperationReindex.equation compiler.headers.signature MidRoot ((MidWritten).indexEquation nested.val) =
      (OuterWritten).indexEquation (indexAddress whole body compiler nested.val.val) := (MidSource).indexTyped nested.val
  have fromDirect : OperationReindex.equation compiler.headers.signature DirectRoot ((DirectWritten).indexEquation direct) =
      (OuterWritten).indexEquation (indexAddress whole body compiler direct.val) := (DirectSource).indexTyped direct
  calc
    OperationReindex.equation compiler.headers.signature DirectRoot
        (OperationReindex.equation (DirectHeader).signature FlatRoot source) =
      OperationReindex.equation compiler.headers.signature MidRoot
        (OperationReindex.equation (MidHeader).signature NestedRoot source) :=
          (OperationReindex.equation_compose compiler.headers.signature DirectRoot FlatRoot source).trans
            (OperationReindex.equation_compose compiler.headers.signature MidRoot NestedRoot source).symm
    _ = OperationReindex.equation compiler.headers.signature MidRoot ((MidWritten).indexEquation nested.val) :=
      congrArg (OperationReindex.equation compiler.headers.signature MidRoot) fromNested
    _ = (OuterWritten).indexEquation (indexAddress whole body compiler nested.val.val) := fromMid
    _ = (OuterWritten).indexEquation (indexAddress whole body compiler direct.val) :=
      congrArg (fun name => (OuterWritten).indexEquation (indexAddress whole body compiler name)) address
    _ = _ := fromDirect.symm

private def cellValue {sig : Signature J} (written : Presentation sig) (name : written.Identity) :
    HeaderInclusion.CellData sig :=
  ⟨written.dimension name, written.cell name, written.identity name⟩

private def cellAddress (name : body.Identity) : (OuterWritten).Identity :=
  cast (AppendConstruction.acceptedCellType compiler.bodyRead compiler.result).symm name

theorem compiled_endpoints
    (nested : {name : (MidBody).Identity // nestedLaws.cell name})
    (direct : {name : body.Identity // directLaws.cell name})
    (address : nested.val.val = direct.val) :
    HeaderInclusion.reindexCell (DirectHeader).signature FlatRoot (cellValue NestedWritten nested) =
      cellValue DirectWritten direct := by
  apply NestedTyping.cell_inj (C := C) compiler.headers.signature DirectRoot (fun same => Subtype.ext same)
  let source := cellValue NestedWritten nested
  have fromNested : HeaderInclusion.reindexCell (MidHeader).signature NestedRoot source = cellValue MidWritten nested.val :=
    (NestedSource).cellTyped nested
  have fromMid : HeaderInclusion.reindexCell compiler.headers.signature MidRoot (cellValue MidWritten nested.val) =
      cellValue OuterWritten (cellAddress whole body compiler nested.val.val) := (MidSource).cellTyped nested.val
  have fromDirect : HeaderInclusion.reindexCell compiler.headers.signature DirectRoot (cellValue DirectWritten direct) =
      cellValue OuterWritten (cellAddress whole body compiler direct.val) := (DirectSource).cellTyped direct
  calc
    HeaderInclusion.reindexCell compiler.headers.signature DirectRoot
        (HeaderInclusion.reindexCell (DirectHeader).signature FlatRoot source) =
      HeaderInclusion.reindexCell compiler.headers.signature MidRoot
        (HeaderInclusion.reindexCell (MidHeader).signature NestedRoot source) :=
          (NestedTyping.cell_compose compiler.headers.signature DirectRoot FlatRoot source).trans
            (NestedTyping.cell_compose compiler.headers.signature MidRoot NestedRoot source).symm
    _ = HeaderInclusion.reindexCell compiler.headers.signature MidRoot (cellValue MidWritten nested.val) :=
      congrArg (HeaderInclusion.reindexCell compiler.headers.signature MidRoot) fromNested
    _ = cellValue OuterWritten (cellAddress whole body compiler nested.val.val) := fromMid
    _ = cellValue OuterWritten (cellAddress whole body compiler direct.val) :=
      congrArg (fun name => cellValue OuterWritten (cellAddress whole body compiler name)) address
    _ = _ := fromDirect.symm

set_option hygiene false in
local notation "OriginalPolicy" => policy compiler.headers
set_option hygiene false in
local notation "MidSynth" => synthesizedPolicy whole first compiler.headers OriginalPolicy
set_option hygiene false in
local notation "NestedInstalled" => synthesizedPolicy Mid LiftSecond MidHeader (MidSynth MidHeader) NestedHeader
set_option hygiene false in
local notation "DirectInstalled" => synthesizedPolicy whole Both compiler.headers OriginalPolicy DirectHeader
set_option hygiene false in
local notation "MidPull" => OperationReindex.pullPolicy compiler.headers.signature MidRoot (fun same => Subtype.ext same) OriginalPolicy
set_option hygiene false in
local notation "DirectPull" => OperationReindex.pullPolicy compiler.headers.signature DirectRoot (fun same => Subtype.ext same) OriginalPolicy

private theorem nested_policy_exact :
    NestedInstalled = OperationReindex.pullPolicy (MidHeader).signature NestedRoot (fun same => Subtype.ext same) MidPull := by
  exact (synthesizedPolicy_at Mid LiftSecond MidHeader (MidSynth MidHeader)).trans
    (congrArg (OperationReindex.pullPolicy (MidHeader).signature NestedRoot (fun same => Subtype.ext same))
      (synthesizedPolicy_at whole first compiler.headers OriginalPolicy))

private theorem direct_policy_exact : DirectInstalled = DirectPull :=
  synthesizedPolicy_at whole Both compiler.headers OriginalPolicy

/-- The actually installed earlier-policy lookups recognize the same
    certified queries after flattening the nested checked context. -/
theorem compiled_prefix_guards {arity} (context : Context (NestedHeader).signature arity)
    (query : DemandTest ((NestedHeader).signature.profile C) arity.scope) :
    ((NestedInstalled).earlier context).CertifiedQuery query ↔
      ((DirectInstalled).earlier (OperationReindex.context (DirectHeader).signature FlatRoot context)).CertifiedQuery
        (OperationReindex.test (DirectHeader).signature FlatRoot C query) := by
  rw [nested_policy_exact whole first second body compiler middleLaws middleClosed, direct_policy_exact whole first second body compiler]
  have byMid := NestedTyping.earlier_policy_coherent compiler.headers.signature MidRoot NestedRoot
    (fun same => Subtype.ext same) (fun same => Subtype.ext same) OriginalPolicy context query
  have byDirect := NestedTyping.earlier_policy_coherent compiler.headers.signature DirectRoot FlatRoot
    (fun same => Subtype.ext same) (fun same =>
      (congrArg (nestRoot first second) same : _)) OriginalPolicy context query
  have read := OperationReindex.pullSupport_exact (DirectHeader).signature FlatRoot context
    ((DirectPull).earlier (OperationReindex.context (DirectHeader).signature FlatRoot context))
    (fun same => (congrArg (nestRoot first second) same : _)) query
  exact byMid.trans (byDirect.symm.trans read)

theorem compiled_law_guards (op : (NestedHeader).signature.Operation)
    (context : Context (NestedHeader).signature ((NestedHeader).signature.head op).inputs)
    (query : DemandTest ((NestedHeader).signature.profile C) ((NestedHeader).signature.head op).inputs.scope) :
    ((NestedInstalled).law op context).CertifiedQuery query ↔
      ((DirectInstalled).law (OperationReindex.operation (DirectHeader).signature FlatRoot op)
        (OperationReindex.context (DirectHeader).signature FlatRoot context)).CertifiedQuery
        (OperationReindex.test (DirectHeader).signature FlatRoot C query) := by
  rw [nested_policy_exact whole first second body compiler middleLaws middleClosed, direct_policy_exact whole first second body compiler]
  have byMid := NestedTyping.law_policy_coherent compiler.headers.signature MidRoot NestedRoot
    (fun same => Subtype.ext same) (fun same => Subtype.ext same) OriginalPolicy op context query
  have byDirect := NestedTyping.law_policy_coherent compiler.headers.signature DirectRoot FlatRoot
    (fun same => Subtype.ext same) (fun same =>
      (congrArg (nestRoot first second) same : _)) OriginalPolicy op context query
  have read := OperationReindex.pullSupport_exact (DirectHeader).signature FlatRoot context
    ((DirectPull).law (OperationReindex.operation (DirectHeader).signature FlatRoot op)
      (OperationReindex.context (DirectHeader).signature FlatRoot context))
    (fun same => (congrArg (nestRoot first second) same : _)) query
  exact byMid.trans (byDirect.symm.trans read)

/-- Transport law selection to original addresses in both stages.
    The existential records exactly the retained original raw address. -/
def composeSelection : LawSelection whole body where
  index name := ∃ inMid : middleLaws.index name, nestedLaws.index ⟨name, inMid⟩
  cell name := ∃ inMid : middleLaws.cell name, nestedLaws.cell ⟨name, inMid⟩

set_option hygiene false in
local notation "ComposedSelection" => composeSelection whole first body compiler middleLaws middleClosed nestedLaws

def flattenIndexName {i d} (name : {name : (MidBody).IndexLaw i d // nestedLaws.index name}) :
    {name : body.IndexLaw i d // (ComposedSelection).index name} :=
  ⟨name.val.val, ⟨name.val.property, name.property⟩⟩

def flattenCellName (name : {name : (MidBody).Identity // nestedLaws.cell name}) :
    {name : body.Identity // (ComposedSelection).cell name} :=
  ⟨name.val.val, ⟨name.val.property, name.property⟩⟩

theorem flattenIndexName_onto {i d} (name : {name : body.IndexLaw i d // (ComposedSelection).index name}) :
    ∃ earlier, flattenIndexName whole first body compiler middleLaws middleClosed nestedLaws earlier = name := by
  obtain ⟨inMid, inNested⟩ := name.property
  exact ⟨⟨⟨name.val, inMid⟩, inNested⟩, rfl⟩

theorem flattenCellName_onto (name : {name : body.Identity // (ComposedSelection).cell name}) :
    ∃ earlier, flattenCellName whole first body compiler middleLaws middleClosed nestedLaws earlier = name := by
  obtain ⟨inMid, inNested⟩ := name.property
  exact ⟨⟨⟨name.val, inMid⟩, inNested⟩, rfl⟩

set_option hygiene false in
local notation "CompoundRoot" => (MidRoot ∘ NestedRoot)

include nestedClosed in
/-- Original dependency closure at the directly restricted selection
    follows from the accepted nested reconstruction itself. -/
theorem direct_closed :
    Closed whole Both body compiler ComposedSelection := by
  constructor
  · intro directOp root uses
    let nestedOp : (NestedHeader).signature.Operation := ⟨nestRoot first second directOp.1, directOp.2⟩
    let midOp := OperationReindex.operation (MidHeader).signature NestedRoot nestedOp
    let context := ((NestedSource).domains nestedOp).context
    have atNested := (NestedSource).domainTyped nestedOp
    have atMid := (MidSource).domainTyped midOp
    have exactContext : OperationReindex.context compiler.headers.signature CompoundRoot context =
        (OuterWritten).domains.context (OperationReindex.operation compiler.headers.signature DirectRoot directOp) :=
      (OperationReindex.context_compose compiler.headers.signature MidRoot NestedRoot context).symm.trans
        ((congrArg (fun domain => OperationReindex.context compiler.headers.signature MidRoot domain) atNested).trans atMid)
    have typed := (DependencyProvenance.compiler_domains_exact compiler.headers compiler.bodyRead compiler.result
      (OperationReindex.operation compiler.headers.signature DirectRoot directOp) root).mp uses
    obtain ⟨selected, agrees, _⟩ :=
      (DependencyProvenance.context_reindex compiler.headers.signature CompoundRoot context root).mp (exactContext.symm ▸ typed)
    exact agrees ▸ ⟨selected.val.property, selected.property⟩
  · intro i d directName root uses
    obtain ⟨inMid, inNested⟩ := directName.property
    let nested : {name : (MidBody).IndexLaw i d // nestedLaws.index name} := ⟨⟨directName.val, inMid⟩, inNested⟩
    let observation := HeaderInclusion.observation ((NestedSource).indices nested).checked
    have atNested := (NestedSource).indexTyped nested
    have atMid := (MidSource).indexTyped nested.val
    have exactLaw : OperationReindex.equation compiler.headers.signature CompoundRoot observation =
        (OuterWritten).indexEquation (indexAddress whole body compiler directName.val) :=
      (OperationReindex.equation_compose compiler.headers.signature MidRoot NestedRoot observation).symm.trans
        ((congrArg (OperationReindex.equation compiler.headers.signature MidRoot) atNested).trans atMid)
    have typed := (DependencyProvenance.compiler_index_exact compiler.headers compiler.bodyRead compiler.result directName.val root).mp uses
    obtain ⟨selected, agrees, _⟩ :=
      (DependencyProvenance.equation_reindex (base := compiler.headers.signature) CompoundRoot observation root).mp
        (exactLaw.symm ▸ typed)
    exact agrees ▸ ⟨selected.val.property, selected.property⟩
  · intro directName root side uses
    obtain ⟨inMid, inNested⟩ := directName.property
    let nested : {name : (MidBody).Identity // nestedLaws.cell name} := ⟨⟨directName.val, inMid⟩, inNested⟩
    let declared := (NestedSource).cells nested
    let data := HeaderInclusion.cellData (declared.body.lower NestedHeader) declared.checked declared.size
    have atNested := (NestedSource).cellTyped nested
    have atMid := (MidSource).cellTyped nested.val
    have exactCell : HeaderInclusion.reindexCell compiler.headers.signature CompoundRoot data =
        cellValue OuterWritten (cellAddress whole body compiler directName.val) :=
      (NestedTyping.cell_compose compiler.headers.signature MidRoot NestedRoot data).symm.trans
        ((congrArg (HeaderInclusion.reindexCell compiler.headers.signature MidRoot) atNested).trans atMid)
    let mentions (value : HeaderInclusion.CellData compiler.headers.signature) :=
      DependencyProvenance.equation root (value.2.2.equation side)
    have typed := (DependencyProvenance.compiler_endpoint_exact compiler.headers compiler.bodyRead compiler.result
      directName.val root side).mp uses
    have narrowed := Eq.mpr (congrArg mentions exactCell) typed
    obtain ⟨selected, agrees, _⟩ :=
      (DependencyProvenance.equation_reindex (base := compiler.headers.signature) CompoundRoot (data.2.2.equation side) root).mp narrowed
    exact agrees ▸ ⟨selected.val.property, selected.property⟩

end Actual

end Nested
end RawPrefixRecovery


end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
