import CubicalSignatureCompleteSignature
import CubicalSignatureBindingSyntaxComparison

namespace NatCubical.Glue.Sections.SignatureWrittenBindingRules

open SignatureIdentityCompiler (Context)
open SignatureCompleteSignature (TypeHost Locals)
open SignatureLargeFormations (Raw)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureDeclarationTelescope (Telescope)

universe u v w

/-- Written binding data consists of a dependent argument telescope
and a single result expression in its terminal context. -/
structure Written (Syntax : Type v) where
  arguments : List (Raw Syntax)
  result : Raw Syntax

variable {Syntax : Type v} (host : TypeHost.{u,v} Syntax)
  {base : Context.{u}} {locals : Locals base} (written : Written Syntax)

structure Checked (base : Context.{u}) where
  telescope : Telescope Locals base
  result : TypeForm telescope.total

def Derives (checked : Checked base) : Prop :=
  SignatureDeclarationTelescope.Derives (SignatureCompleteSignature.DeclarationRule host)
    base locals written.arguments checked.telescope ∧
    SignatureCompleteSignature.Types.Derives host checked.telescope.total
      (checked.telescope.finalLocals locals) written.result checked.result

noncomputable def check (base : Context.{u}) (locals : Locals base) : Option (Checked base) := do
  let telescope ← SignatureCompleteSignature.elaborate host base locals written.arguments
  let result ← SignatureCompleteSignature.Types.elaborate host telescope.total
    (telescope.finalLocals locals) written.result
  return ⟨telescope, result⟩

theorem check_iff (checked : Checked base) :
    check host written base locals = some checked ↔ Derives host written (locals := locals) checked := by
  cases checked with
  | mk telescope result =>
    constructor
    · intro found
      obtain ⟨selected, args, next⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨formed, resultRead, same⟩ := Option.bind_eq_some_iff.mp next
      cases Option.some.inj same
      exact ⟨(SignatureCompleteSignature.elaborate_iff host).mp args,
        (SignatureCompleteSignature.Types.elaborate_iff host).mp resultRead⟩
    · rintro ⟨args, resultRead⟩
      exact Option.bind_eq_some_iff.mpr ⟨telescope, (SignatureCompleteSignature.elaborate_iff host).mpr args,
        Option.bind_eq_some_iff.mpr ⟨result, (SignatureCompleteSignature.Types.elaborate_iff host).mpr resultRead, rfl⟩⟩

theorem check_unique {first next : Checked base}
    (before : Derives host written (locals := locals) first) (after : Derives host written (locals := locals) next) :
    first = next :=
  Option.some.inj (((check_iff host written first).mpr before).symm.trans ((check_iff host written next).mpr after))

section Operations

open SignatureBindingSyntaxComparison
open SignatureBindingRuleComparison (TermRule)

variable {Name : Type w} (bases : Name → Context.{u}) (environment : (name : Name) → Locals (bases name))
  (rules : Name → Written Syntax)

/-- Compile any family of well-formed written binding declarations.
Every result is read under the locally bound arguments returned by the
checker. The index type can be arbitrary. -/
noncomputable def elaborate
    (wellFormed : ∀ name, ∃ checked : Checked (bases name),
      Derives host (rules name) (locals := environment name) checked) :
    (name : Name) → Checked (bases name) :=
  fun name => Classical.choose (wellFormed name)

theorem elaborate_replay
    (wellFormed : ∀ name, ∃ checked : Checked (bases name),
      Derives host (rules name) (locals := environment name) checked) (name : Name) :
    check host (rules name) (bases name) (environment name) =
      some (elaborate host bases environment rules wellFormed name) :=
  (check_iff host (rules name) _).mpr (Classical.choose_spec (wellFormed name))

theorem elaborate_exact
    (wellFormed : ∀ name, ∃ checked : Checked (bases name),
      Derives host (rules name) (locals := environment name) checked)
    {name : Name} (checked : Checked (bases name))
    (found : check host (rules name) (bases name) (environment name) = some checked) :
    elaborate host bases environment rules wellFormed name = checked :=
  Option.some.inj ((elaborate_replay host bases environment rules wellFormed name).symm.trans found)

noncomputable def presentation
    (wellFormed : ∀ name, ∃ checked : Checked (bases name),
      Derives host (rules name) (locals := environment name) checked) : Presentation Name :=
  let checked := elaborate host bases environment rules wellFormed
  Presentation.ofTelescopes bases (fun name => (checked name).telescope) (fun name => (checked name).result.formed)

/-- A declared equation between rule expressions in the checked
presentation holds in the term congruence exactly when its compiled
sequent equation holds. -/
theorem checked_equation
    (wellFormed : ∀ name, ∃ checked : Checked (bases name),
      Derives host (rules name) (locals := environment name) checked)
    {laws : Laws (presentation host bases environment rules wellFormed)}
    {X Y : Context.{u}} {left right : Terms (presentation host bases environment rules wellFormed) X Y} :
    SequentEq laws left.compile right.compile ↔ TermEq laws left right :=
  compile_reflects

theorem checked_rule_model
    (wellFormed : ∀ name, ∃ checked : Checked (bases name),
      Derives host (rules name) (locals := environment name) checked)
    {laws : Laws (presentation host bases environment rules wellFormed)}
    (model : (name : Name) → TermRule ((presentation host bases environment rules wellFormed).result name)) :
    SequentModels laws (fun name => (model name).toHead) ↔ TermModels laws model :=
  models_compile model

end Operations

end NatCubical.Glue.Sections.SignatureWrittenBindingRules
