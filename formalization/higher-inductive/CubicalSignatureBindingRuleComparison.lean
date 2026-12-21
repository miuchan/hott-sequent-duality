import CubicalSignatureDeclarationTelescope

namespace NatCubical.Glue.Sections.SignatureBindingRuleComparison

open SignatureIdentityCompiler SignatureLargeFormations
open SignatureDeclarationTelescope (Telescope Weakening)

universe u v

variable {A X Y : Context.{u}}

/-- A term of the result family at the given tuple of arguments. The
tuple is a map into the whole checked telescope, including its parameter
components. -/
abbrev Instance (result : Formed A) (arguments : Map X A) :=
  FamilyMap (Map.identityMap X) result.projection arguments

namespace Instance

theorem ext {result : Formed A} {arguments : Map X A}
    {left right : Instance result arguments} (same : left.value = right.value) : left = right := by
  cases left
  cases right
  cases same
  rfl

end Instance

/-- A term operation on all instances of the dependent suffix. Its
exchange law is naturality under simultaneous substitution of the
parameters and all arguments. -/
structure TermRule (result : Formed A) where
  atTuple : ∀ {X : Context.{u}} (arguments : Map X A), Instance result arguments
  exchange : ∀ {X Y : Context.{u}} (arguments : Map X A) (change : Map Y X),
    (atTuple (change.thenMap arguments)).value = change.thenMap (atTuple arguments).value

/-- The sequent head is a term of the result over the generic tuple. -/
abbrev Head (result : Formed A) := Instance result (Map.identityMap A)

namespace Head

variable {result : Formed A} (head : Head result)

def applyTuple (arguments : Map X A) : Instance result arguments :=
  ⟨arguments.thenMap head.value, fun point => head.over (arguments.apply point)⟩

def toTermRule : TermRule result where
  atTuple := head.applyTuple
  exchange _ _ := Map.equal_of_apply_eq fun _ => rfl

/-- The compiler cuts the selected head against the recursively compiled
tuple rather than re-reading the result as a named constant. -/
def cut {arguments : Map X A} (checked : Expr arguments) : Expr (head.applyTuple arguments).value :=
  .substitute (.named head.value) checked

theorem cut_shape {arguments : Map X A} (checked : Expr arguments) :
    (head.cut checked).compile.code = .cut (.read head.value) checked.compile.code := rfl

theorem cut_executes {arguments : Map X A} (checked : Expr arguments) :
    (head.cut checked).compile.code.execute = (head.applyTuple arguments).value :=
  (head.cut checked).compile.exactName

end Head

namespace TermRule

variable {result : Formed A} (rule : TermRule result)

def toHead : Head result := rule.atTuple (Map.identityMap A)

theorem head_application (arguments : Map X A) :
    (rule.toHead.applyTuple arguments).value = (rule.atTuple arguments).value :=
  (rule.exchange (Map.identityMap A) arguments).symm

theorem head_cut_executes {arguments : Map X A} (checked : Expr arguments) :
    (rule.toHead.cut checked).compile.code.execute = (rule.atTuple arguments).value :=
  (rule.toHead.cut_executes checked).trans (rule.head_application arguments)

theorem equation_iff {arguments : Map X A} (checked : Expr arguments)
    (right : Instance result arguments) :
    (rule.toHead.cut checked).compile.code.execute = right.value ↔ rule.atTuple arguments = right := by
  rw [rule.head_cut_executes checked]
  exact ⟨Instance.ext, congrArg FamilyMap.value⟩

end TermRule

/-- Reading the generic tuple and forming its explicit cut are inverse
for all rule interpretations, and preserve the result family. -/
theorem rule_round_trip {result : Formed A} (rule : TermRule result) :
    rule.toHead.toTermRule = rule := by
  have same : @TermRule.atTuple _ _ rule.toHead.toTermRule = @TermRule.atTuple _ _ rule := by
    funext X arguments
    exact Instance.ext (rule.head_application arguments)
  cases rule with
  | mk atTuple exchange =>
    generalize (TermRule.mk atTuple exchange).toHead.toTermRule = other at same ⊢
    cases other with
    | mk next natural =>
      cases same
      rfl

theorem head_round_trip {result : Formed A} (head : Head result) :
    head.toTermRule.toHead = head :=
  Instance.ext (Map.equal_of_apply_eq fun _ => rfl)

section BaseChange

variable {old new : Context.{u}} (change : Map new old) (result : Formed old)

def reindexResult : Formed new :=
  match result with
  | .small family => .small (family.reindex change)
  | .large family => .large (family.reindex change)

def resultMap : FamilyMap (reindexResult change result).projection result.projection change :=
  match result with
  | .small family => family.family.reindexFamilyMap change
  | .large family => family.family.reindexFamilyMap change

def resultLift : (resultMap change result).Lift :=
  match result with
  | .small family => family.family.reindexLift change
  | .large family => family.family.reindexLift change

variable {change result}

/-- Pull a checked value back through the literal displayed result
family at a change of the complete argument tuple. -/
def pullInstance (arguments : Map X new) (value : Instance result (arguments.thenMap change)) :
    Instance (reindexResult change result) arguments where
  value := {
    apply point := (resultLift change result).lift (arguments.apply point) (value.value.apply point) (value.over point)
    natural point sub := by
      apply (resultLift change result).ext
      · rw [← (reindexResult change result).projection.natural]
        let pull := resultLift change result
        exact (congrArg (fun parameter => new.restrict parameter sub) (pull.lift_parameter _ _ _)).trans
          ((arguments.natural point sub).trans (pull.lift_parameter _ _ _).symm)
      · rw [← (resultMap change result).value.natural]
        let pull := resultLift change result
        exact (congrArg (fun member => result.total.restrict member sub) (pull.lift_value _ _ _)).trans
          ((value.value.natural point sub).trans (pull.lift_value _ _ _).symm) }
  over point := (resultLift change result).lift_parameter (arguments.apply point) (value.value.apply point) (value.over point)

theorem pullInstance_exact (arguments : Map X new) (value : Instance result (arguments.thenMap change)) :
    (pullInstance arguments value).value.thenMap (resultMap change result).value = value.value :=
  Map.equal_of_apply_eq fun point => (resultLift change result).lift_value (arguments.apply point) (value.value.apply point) _

theorem pullInstance_unique (arguments : Map X new) (value : Instance result (arguments.thenMap change))
    (candidate : Instance (reindexResult change result) arguments)
    (exactValue : candidate.value.thenMap (resultMap change result).value = value.value) :
    candidate = pullInstance arguments value := by
  apply Instance.ext
  apply Map.equal_of_apply_eq
  intro d point
  apply (resultLift change result).ext
  · exact (candidate.over point).trans ((pullInstance arguments value).over point).symm
  · exact (congrArg (fun f : Map X result.total => f.apply point) exactValue).trans
      ((resultLift change result).lift_value (arguments.apply point) (value.value.apply point) _).symm

def Head.reindex (head : Head result) : Head (reindexResult change result) :=
  pullInstance (Map.identityMap new) (head.applyTuple ((Map.identityMap new).thenMap change))

def TermRule.reindex (rule : TermRule result) : TermRule (reindexResult change result) :=
  (rule.toHead.reindex (change := change)).toTermRule

/-- The pulled-back head has the same actual value as the original
operation on the mapped tuple. This is the exchange at an arbitrary
typed instance, before projecting any result coordinates. -/
theorem TermRule.reindex_exact (rule : TermRule result) (arguments : Map X new) :
    ((rule.reindex (change := change)).atTuple arguments).value.thenMap (resultMap change result).value =
      (rule.atTuple (arguments.thenMap change)).value := by
  apply Map.equal_of_apply_eq
  intro d point
  change (resultMap change result).value.apply
    ((pullInstance (Map.identityMap new)
      (rule.toHead.applyTuple ((Map.identityMap new).thenMap change))).value.apply (arguments.apply point)) = _
  let generic := rule.toHead.applyTuple ((Map.identityMap new).thenMap change)
  have exactGeneric := pullInstance_exact (Map.identityMap new) generic
  exact (congrArg (fun f : Map new result.total => f.apply (arguments.apply point)) exactGeneric).trans
    (congrArg (fun f : Map X result.total => f.apply point) (rule.head_application (arguments.thenMap change)))

/-- In particular, reindex a rule along the cartesian lift of the actual
checked declaration telescope. All its dependent arguments move at once. -/
theorem checkedTelescope_exchange {Local : Context.{u} → Type v} (weaken : Weakening Local)
    {Γ Δ : Context.{u}} (telescope : Telescope Local Γ) (parameters : Map Δ Γ)
    (result : Formed telescope.total) (rule : TermRule result)
    (tuple : Map X (telescope.reindex weaken parameters).telescope.total) :
    let lift := (telescope.reindex weaken parameters).project.value
    ((rule.reindex (change := lift)).atTuple tuple).value.thenMap (resultMap lift result).value =
      (rule.atTuple (tuple.thenMap lift)).value :=
  rule.reindex_exact tuple

end BaseChange

end NatCubical.Glue.Sections.SignatureBindingRuleComparison
