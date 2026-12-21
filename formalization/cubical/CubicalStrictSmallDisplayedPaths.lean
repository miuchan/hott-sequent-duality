import CubicalPresheafPathBaseChange

namespace NatCubical.Glue.Sections.StrictSmallDisplayedPaths

open BoundSides (CubeSub)

universe u v w x y

variable {context : Presheaf.{v}} {base : Presheaf.{w}}
  (family : Displayed.{v,u} context) (line : PathLine base family.projection)

/-- The compact fibre is a subtype of the actual ambient fibre.
The endpoint tests compare fibre values over the prescribed faces. -/
def Tests {d : Nat} (parameter : base.At d) (value : family.fibre (line.line parameter)) : Prop :=
  ∀ side : Bool, HEq (family.restrict value (CubeSub.close side)) ((line.endpoint side).apply parameter).2

abbrev Member {d : Nat} (parameter : base.At d) : Type u :=
  {value : family.fibre (line.line parameter) // Tests family line parameter value}

namespace Member

variable {family line} {parameter : base.At d}

private theorem heq_cast {A B : Type u} (same : A = B) (value : A) : HEq value (cast same value) := by
  cases same
  rfl

def encode (member : Member family line parameter) : line.Member parameter :=
  ⟨⟨line.line parameter, member.val⟩, rfl, fun side => Sigma.ext (line.endpoint_at side parameter).symm (member.property side)⟩

theorem pair_eq (member : line.Member parameter) :
    member.value = ⟨line.line parameter, cast (congrArg family.fibre member.atLine) member.value.2⟩ :=
  Sigma.ext member.atLine (heq_cast _ _)

private theorem sigma_value_heq {A : Type v} {B : A → Type u} {a b : Sigma B}
    (same : a = b) : HEq a.2 b.2 := by
  cases same
  rfl

def decode (member : line.Member parameter) : Member family line parameter :=
  ⟨cast (congrArg family.fibre member.atLine) member.value.2, fun side =>
    sigma_value_heq ((congrArg (fun value => family.total.restrict value (CubeSub.close side))
      (pair_eq member)).symm.trans (member.endpoint side))⟩

theorem encode_decode (member : line.Member parameter) : (decode (family := family) member).encode = member :=
  eq_of_heq (PathLine.Member.heq_value rfl (pair_eq member).symm)

theorem decode_encode (member : Member family line parameter) : decode (encode member) = member := by
  apply Subtype.ext
  rfl

theorem decode_heq {other : base.At d} {first : line.Member parameter} {next : line.Member other}
    (parameters : parameter = other) (same : HEq first next) :
    HEq (decode (family := family) first) (decode next) := by
  subst other
  cases same
  rfl

def restrict (member : Member family line parameter) (sub : CubeSub d e) :
    Member family line (base.restrict parameter sub) :=
  decode ((encode member).restrict sub)

theorem restrict_value_heq (member : Member family line parameter) (sub : CubeSub d e) :
    HEq (restrict member sub).val (family.restrict member.val sub.lift) :=
  (heq_cast _ _).symm

theorem value_heq {other : base.At d} (parameters : parameter = other)
    {first : Member family line parameter} {next : Member family line other} (same : HEq first next) :
    HEq first.val next.val := by
  subst other
  exact heq_of_eq (congrArg Subtype.val (eq_of_heq same))

end Member

def displayed : Displayed.{w,u} base where
  fibre := Member family line
  restrict := Member.restrict
  identity member := (Member.decode_heq (base.identity _) (line.displayed.identity (Member.encode member))).trans
    (heq_of_eq (Member.decode_encode member))
  compose {d e f parameter} member first next := by
    change HEq (Member.decode (Member.encode (Member.decode ((Member.encode member).restrict first)) |>.restrict next))
      (Member.decode ((Member.encode member).restrict (first.thenDo next)))
    rw [Member.encode_decode]
    exact Member.decode_heq (base.compose parameter first next) (line.displayed.compose (Member.encode member) first next)
  congruent := by
    intro d e parameter member first next same
    exact Member.decode_heq (base.congruent parameter same) (line.displayed.congruent (Member.encode member) same)

def encodeMap : Map (displayed family line).total line.displayed.total where
  apply parameter := ⟨parameter.1, Member.encode parameter.2⟩
  natural parameter sub := Sigma.ext rfl (heq_of_eq (Member.encode_decode ((Member.encode parameter.2).restrict sub)).symm)

def decodeMap : Map line.displayed.total (displayed family line).total where
  apply parameter := ⟨parameter.1, Member.decode parameter.2⟩
  natural parameter sub := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact congrArg (fun path : line.Member _ => Member.decode (path.restrict sub))
      (Member.encode_decode parameter.2)

section Comparison

variable {oldContext : Presheaf.{v}} {newContext : Presheaf.{x}}
  {oldBase : Presheaf.{w}} {newBase : Presheaf.{y}}
  (oldFamily : Displayed.{v,u} oldContext) (oldLine : PathLine oldBase oldFamily.projection)
  (newFamily : Displayed.{x,u} newContext) (newLine : PathLine newBase newFamily.projection)
  (change : Map newBase oldBase)

/-- Compare the ambient fibres on the full lines, their restrictions,
and the signed endpoint values. The two ambient contexts may differ. -/
structure Comparison : Prop where
  fibre : ∀ {d : Nat} (parameter : newBase.At d),
    oldFamily.fibre (oldLine.line (change.apply parameter)) = newFamily.fibre (newLine.line parameter)
  restrict : ∀ {d e : Nat} (parameter : newBase.At d)
    (before : oldFamily.fibre (oldLine.line (change.apply parameter))) (after : newFamily.fibre (newLine.line parameter)),
    HEq before after → (sub : CubeSub (d+1) e) →
      HEq (oldFamily.restrict before sub) (newFamily.restrict after sub)
  endpoint : ∀ {d : Nat} (parameter : newBase.At d) (side : Bool),
    HEq ((oldLine.endpoint side).apply (change.apply parameter)).2 ((newLine.endpoint side).apply parameter).2

namespace Comparison

variable {oldFamily oldLine newFamily newLine change}
  (compatible : Comparison oldFamily oldLine newFamily newLine change)

include compatible in
private theorem tests_rel {d : Nat} (parameter : newBase.At d)
    (before : oldFamily.fibre (oldLine.line (change.apply parameter))) (after : newFamily.fibre (newLine.line parameter))
    (same : HEq before after) :
    Tests oldFamily oldLine (change.apply parameter) before ↔ Tests newFamily newLine parameter after := by
  constructor
  · intro ends side
    exact (compatible.restrict parameter before after same (CubeSub.close side)).symm.trans
      ((ends side).trans (compatible.endpoint parameter side))
  · intro ends side
    exact (compatible.restrict parameter before after same (CubeSub.close side)).trans
      ((ends side).trans (compatible.endpoint parameter side).symm)

private theorem subtype_tests {A : Type u} {P Q : A → Prop}
    (related : ∀ (before after : A), HEq before after → (P before ↔ Q after)) : P = Q :=
  funext fun value => propext (related value value HEq.rfl)

private theorem subtype_eq {A B : Type u} {P : A → Prop} {Q : B → Prop} (same : A = B)
    (related : ∀ (before : A) (after : B), HEq before after → (P before ↔ Q after)) :
    Subtype P = Subtype Q := by
  subst B
  exact congrArg Subtype (subtype_tests related)

private theorem subtype_values {A B : Type u} {P : A → Prop} {Q : B → Prop} (same : A = B)
    (related : ∀ (before : A) (after : B), HEq before after → (P before ↔ Q after))
    {before : Subtype P} {after : Subtype Q} (members : HEq before after) :
    HEq before.val after.val := by
  subst B
  have tests := subtype_tests related
  subst Q
  exact heq_of_eq (congrArg Subtype.val (eq_of_heq members))

private theorem subtype_members {A B : Type u} {P : A → Prop} {Q : B → Prop} (same : A = B)
    (related : ∀ (before : A) (after : B), HEq before after → (P before ↔ Q after))
    {before : Subtype P} {after : Subtype Q} (values : HEq before.val after.val) :
    HEq before after := by
  subst B
  have tests := subtype_tests related
  subst Q
  exact heq_of_eq (Subtype.ext (eq_of_heq values))

include compatible

/-- The path fibre types are equal as Lean types across base change. -/
theorem fibre_eq {d : Nat} (parameter : newBase.At d) :
    Member oldFamily oldLine (change.apply parameter) = Member newFamily newLine parameter :=
  subtype_eq (compatible.fibre parameter) (tests_rel compatible parameter)

theorem values {d : Nat} (parameter : newBase.At d)
    {before : Member oldFamily oldLine (change.apply parameter)} {after : Member newFamily newLine parameter}
    (same : HEq before after) : HEq before.val after.val :=
  subtype_values (compatible.fibre parameter) (tests_rel compatible parameter) same

theorem members {d : Nat} (parameter : newBase.At d)
    {before : Member oldFamily oldLine (change.apply parameter)} {after : Member newFamily newLine parameter}
    (same : HEq before.val after.val) : HEq before after :=
  subtype_members (compatible.fibre parameter) (tests_rel compatible parameter) same

/-- Pullback preserves the compact path display by equality. Its
restrictions use the actual ambient substitution on both sides. -/
theorem reindex_eq :
    (displayed oldFamily oldLine).reindex change = displayed newFamily newLine := by
  refine Displayed.ext_fields (compatible.fibre_eq) ?_
  intro d e parameter before after same sub
  apply compatible.members (newBase.restrict parameter sub)
  have castRestriction := (displayed oldFamily oldLine).reindex_restrict_heq change before sub
  exact (Member.value_heq (change.natural parameter sub).symm castRestriction).trans
    ((Member.restrict_value_heq before sub).trans
      ((compatible.restrict parameter before.val after.val (compatible.values parameter same) sub.lift).trans
        (Member.restrict_value_heq after sub).symm))

omit compatible

/-- The compatible data for an actually pulled back ambient family.
Only the complete line and its signed ends need to be identified. -/
theorem ofReindex (ambient : Map newContext oldContext)
    (tail : PathLine newBase (oldFamily.reindex ambient).projection)
    (lineAt : ∀ {d : Nat} (parameter : newBase.At d),
      ambient.apply (tail.line parameter) = oldLine.line (change.apply parameter))
    (endpointAt : ∀ {d : Nat} (parameter : newBase.At d) (side : Bool),
      (oldFamily.reindexFamilyMap ambient).value.apply ((tail.endpoint side).apply parameter) =
        (oldLine.endpoint side).apply (change.apply parameter)) :
    Comparison oldFamily oldLine (oldFamily.reindex ambient) tail change where
  fibre parameter := congrArg oldFamily.fibre (lineAt parameter).symm
  restrict parameter before after same sub :=
    (oldFamily.restrict_heq (lineAt parameter).symm same sub).trans
      (oldFamily.reindex_restrict_heq ambient after sub).symm
  endpoint parameter side := by
    have project {P : Type v} {F : P → Type u} {before after : Sigma F} (same : before = after) :
        HEq before.2 after.2 := by cases same; rfl
    exact project (endpointAt parameter side).symm

theorem ofLinePull (ambient : Map newContext oldContext) (shape : PathLine.LinePull oldLine change ambient) :
    Comparison oldFamily oldLine (oldFamily.reindex ambient)
      (shape.path (oldFamily.reindexFamilyMap ambient) (oldFamily.reindexLift ambient)) change :=
  ofReindex ambient _ shape.over
    (fun parameter side => shape.endpoint_maps (oldFamily.reindexFamilyMap ambient) (oldFamily.reindexLift ambient) side parameter)

end Comparison

end Comparison

end NatCubical.Glue.Sections.StrictSmallDisplayedPaths
