import CubicalParameterContextReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)

/-- A scope and its dependent index, packaged for a finite operand
table whose entries may lie in different actual contexts. -/
structure RawScope where
  context : Presheaf.{0}
  count : Nat
  telescope : Telescope context count

namespace RawScope

abbrev of {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count) : RawScope :=
  ⟨context, count, scope⟩

abbrev Term (scope : RawScope) := ParameterRaw scope.telescope

end RawScope

/-- Every outer constructor with its original typed annotations and
without its recursive operands. -/
inductive Operator : RawScope → Type 1
  | given {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) (member : Section type) : Operator (.of scope)
  | variable {context : Presheaf.{0}} (scope : Telescope context count) (index : Fin count) : Operator (.of scope)
  | lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      (form : Derivation context domain) : Operator (.of scope)
  | apply {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation domain.family.total bodyType) : Operator (.of scope)
  | pair {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation domain.family.total bodyType) : Operator (.of scope)
  | first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation domain.family.total bodyType) : Operator (.of scope)
  | second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation domain.family.total bodyType) : Operator (.of scope)
  | substitute {context new : Presheaf.{0}} {scope : Telescope context count}
      (newScope : Telescope new newCount) {change : Map new context} (written : Code new scope change) :
      Operator (.of newScope)
  | ascribe {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) : Operator (.of scope)
  | pathAbstract {context : Presheaf.{0}} (scope : Telescope context count) : Operator (.of scope)
  | pathAbstractAt {context : Presheaf.{0}} (scope : Telescope context count)
      (written : WrittenPathAbstraction context) : Operator (.of scope)
  | pathApply {context : Presheaf.{0}} {scope : Telescope context count}
      (position : WrittenPosition scope) : Operator (.of scope)
  | glue {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input) :
      Operator (.of scope)
  | unglue {context : Presheaf.{0}} (scope : Telescope context count) : Operator (.of scope)
  | ascribeRussell {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0}) :
      Operator (.of scope)
  | compose {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (written : CodedComposition scope arity) : Operator (.of scope)

namespace Operator

abbrev arity : {scope : RawScope} → Operator scope → Nat
  | _, .given _ _ | _, .variable _ _ => 0
  | _, .lambda _ | _, .first _ _ | _, .second _ _ | _, .substitute _ _ | _, .ascribe _
  | _, .pathAbstract _ | _, .pathApply _ | _, .unglue _ => 1
  | _, .apply _ _ | _, .pair _ _ | _, .glue _ _ | _, .ascribeRussell _ _ => 2
  | _, .pathAbstractAt _ _ => 3
  | _, .compose (arity := count) _ => count + 1

abbrev operandScope : {scope : RawScope} → (head : Operator scope) → Fin head.arity → RawScope
  | _, .given _ _, index | _, .variable _ _, index => index.elim0
  | _, .lambda (scope := scope) (domain := domain) _, _ => .of (.term scope domain)
  | _, .substitute (scope := source) _ _, _ => .of source
  | _, .pathAbstract scope, _ => .of (.dimension scope)
  | _, .pathAbstractAt scope _, index =>
    Fin.cases (.of scope) (fun tail => Fin.cases (.of scope) (fun _ => .of (.dimension scope)) tail) index
  | _, .glue (scope := scope) formed _, index =>
    Fin.cases (.of scope) (fun _ => .of (.face scope formed.input.face)) index
  | _, .compose (scope := scope) written, index =>
    Fin.cases (.of scope) (fun wall => .of (written.sideScope wall)) index
  | scope, .apply _ _, _ | scope, .pair _ _, _ | scope, .first _ _, _ | scope, .second _ _, _
  | scope, .ascribe _, _ | scope, .pathApply _, _ | scope, .unglue _, _ | scope, .ascribeRussell _ _, _ => scope

abbrev Operands {scope : RawScope} (head : Operator scope) :=
  (index : Fin head.arity) → (head.operandScope index).Term

def build : {scope : RawScope} → (head : Operator scope) → head.Operands → scope.Term
  | _, .given form member, _ => .given form member
  | _, .variable scope index, _ => .variable scope index
  | _, .lambda form, values => .lambda form (values 0)
  | _, .apply head tail, values => .apply head tail (values 0) (values 1)
  | _, .pair head tail, values => .pair head tail (values 0) (values 1)
  | _, .first head tail, values => .first head tail (values 0)
  | _, .second head tail, values => .second head tail (values 0)
  | _, .substitute scope written, values => .substitute scope written (values 0)
  | _, .ascribe form, values => .ascribe form (values 0)
  | _, .pathAbstract _, values => .pathAbstract (values 0)
  | _, .pathAbstractAt _ written, values => .pathAbstractAt written (values 0) (values 1) (values 2)
  | _, .pathApply position, values => .pathApply (values 0) position
  | _, .glue formed test, values => .glue formed test (values 0) (values 1)
  | _, .unglue _, values => .unglue (values 0)
  | _, .ascribeRussell formed meaning, values => .ascribeRussell formed meaning (values 0) (values 1)
  | _, .compose written, values => .compose written (values 0) (fun i => values i.succ)

end Operator

/-- The written root and its actual operands are recovered without
search, type conversion, or equality on the annotations. -/
def layer : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    ParameterRaw scope → (head : Operator (.of scope)) × head.Operands
  | _, _, _, .given form member => ⟨.given form member, fun i => i.elim0⟩
  | _, _, _, .variable scope index => ⟨.variable scope index, fun i => i.elim0⟩
  | _, _, _, .lambda form body => ⟨.lambda form, fun _ => body⟩
  | _, _, _, .apply head tail fn arg => ⟨.apply head tail, Fin.cases fn (fun _ => arg)⟩
  | _, _, _, .pair head tail left right => ⟨.pair head tail, Fin.cases left (fun _ => right)⟩
  | _, _, _, .first head tail term => ⟨.first head tail, fun _ => term⟩
  | _, _, _, .second head tail term => ⟨.second head tail, fun _ => term⟩
  | _, _, _, .substitute scope written term => ⟨.substitute scope written, fun _ => term⟩
  | _, _, _, .ascribe form term => ⟨.ascribe form, fun _ => term⟩
  | _, _, scope, .pathAbstract body => ⟨.pathAbstract scope, fun _ => body⟩
  | _, _, scope, .pathAbstractAt written lower upper body =>
    ⟨.pathAbstractAt scope written, Fin.cases lower (Fin.cases upper (fun _ => body))⟩
  | _, _, _, .pathApply path position => ⟨.pathApply position, fun _ => path⟩
  | _, _, _, .glue formed test base part => ⟨.glue formed test, Fin.cases base (fun _ => part)⟩
  | _, _, scope, .unglue term => ⟨.unglue scope, fun _ => term⟩
  | _, _, _, .ascribeRussell formed meaning code value => ⟨.ascribeRussell formed meaning, Fin.cases code (fun _ => value)⟩
  | _, _, _, .compose written cap walls => ⟨.compose written, Fin.cases cap walls⟩

@[simp] theorem layer_build_back {context : Presheaf.{0}} {scope : Telescope context count}
    (term : ParameterRaw scope) : term.layer.1.build term.layer.2 = term := by
  cases term <;> rfl

@[simp] theorem Operator.layer_build {scope : RawScope} (head : Operator scope) (values : head.Operands) :
    (head.build values).layer = ⟨head, values⟩ := by
  cases head <;> simp only [Operator.build, layer]
  all_goals
    apply congrArg (Sigma.mk _)
    funext index
  all_goals first
    | exact index.elim0
    | have same : index = 0 := Subsingleton.elim _ _
      cases same
      rfl
    | exact Fin.cases rfl (fun _ => rfl) index
    | refine Fin.cases rfl (fun i => ?_) index
      have same : i = 0 := Subsingleton.elim _ _
      cases same
      rfl
    | refine Fin.cases rfl (fun i => Fin.cases rfl (fun j => ?_) i) index
      have same : j = 0 := Subsingleton.elim _ _
      cases same
      rfl

namespace Operator

def replace {scope : RawScope} {head : Operator scope} (values : head.Operands) (index : Fin head.arity)
    (newValue : (head.operandScope index).Term) : head.Operands :=
  fun other => if same : other = index then same.symm ▸ newValue else values other

@[simp] theorem replace_same {scope : RawScope} {head : Operator scope} (values : head.Operands)
    (index : Fin head.arity) (newValue : (head.operandScope index).Term) :
    replace values index newValue index = newValue := by
  simp only [replace]
  rfl

theorem replace_other {scope : RawScope} {head : Operator scope} (values : head.Operands)
    {index other : Fin head.arity} (different : other ≠ index) (newValue : (head.operandScope index).Term) :
    replace values index newValue other = values other :=
  dite_eq_right different

@[simp] theorem replace_replace_same {scope : RawScope} {head : Operator scope} (values : head.Operands)
    (index : Fin head.arity) (first next : (head.operandScope index).Term) :
    replace (replace values index first) index next = replace values index next := by
  funext row
  by_cases same : row = index
  · subst row
    simp
  · rw [replace_other (replace values index first) same next,
      replace_other values same first, replace_other values same next]

theorem replace_commute {scope : RawScope} {head : Operator scope} (values : head.Operands)
    {i j : Fin head.arity} (different : i ≠ j)
    (left : (head.operandScope i).Term) (right : (head.operandScope j).Term) :
    replace (replace values i left) j right = replace (replace values j right) i left := by
  funext row
  by_cases leftRow : row = i
  · subst row
    rw [replace_other (replace values i left) different right, replace_same, replace_same]
  by_cases rightRow : row = j
  · subst row
    rw [replace_other (replace values j right) leftRow left, replace_same, replace_same]
  · rw [replace_other (replace values i left) rightRow right, replace_other values leftRow left,
      replace_other (replace values j right) leftRow left, replace_other values rightRow right]

end Operator

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
