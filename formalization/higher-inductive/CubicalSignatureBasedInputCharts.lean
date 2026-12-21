import CubicalSignatureBasedSourceReindex

namespace NatCubical.Glue.Sections.SignatureBasedInputCharts

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open BasedIdentity (PointedMap PointedFamily)
open SignatureIdentityCompiler (Context Binder Expr MotiveJudgement)
open SignatureSurface (Host Synthesized Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureBasedJReplay (InputsWithOutput)
open SignatureBasedSourceReindex (InputReindex memberCoordinates universeRead prepared_method_chart coordinates_weaken
  forgetMapOf forgetLiftOf)

universe m u

noncomputable section

section Names

variable {Γ Δ : Context.{u}}

private def namedExpr {A : Context.{u}} {term : Map Γ A} : Expr term → Bool
  | .named _ => true
  | _ => false

private def namedCore : Synthesized Γ → Bool
  | .code term => namedExpr term.expr
  | .member _ term => namedExpr term.term.expr
  | .codePath _ _ => false

/-- Weakening the actual named point by the identity inserts an
explicit substitution in the derivation. Its native binder can still
be identical. -/
theorem identity_weakening_changes_named_code (name : Map Γ russellUniverse.{u}) :
    SignatureLexical.weaken (Map.identityMap Γ) (.code (Term.named name)) ≠ .code (Term.named name) := by
  intro same
  have impossible : false = true := congrArg namedCore same
  cases impossible

theorem identity_weakening_same_named_binder (name : Map Γ russellUniverse.{u}) :
    SignatureSurface.Binding.fromPoint (SignatureLexical.weaken (Map.identityMap Γ) (.code (Term.named name))) =
      SignatureSurface.Binding.fromPoint (.code (Term.named name)) := by
  have same : (Map.identityMap Γ).thenMap name = name := Map.equal_of_apply_eq fun _ => rfl
  exact congrArg (fun code => some (Binder.codes code)) same

/-- A native member already named by a substitution can also change
its derivation under identity weakening. Its chart still agrees. -/
theorem identity_weakening_changes_followed_member {code : Map Γ russellUniverse.{u}} (term : MemberAt code) :
    let followed : MemberAt code := ⟨term.term.follow (Map.identityMap _), term.atParameter⟩
    SignatureLexical.weaken (Map.identityMap Γ) (.member code followed) ≠ .member code followed := by
  intro followed same
  have impossible : true = false := congrArg namedCore same
  cases impossible

theorem memberCoordinates_identity (value : Synthesized Γ) :
    memberCoordinates value = (memberCoordinates value).map (Map.identityMap Γ).thenMap := by
  cases memberCoordinates value with
  | none => rfl
  | some named => exact congrArg some (Map.equal_of_apply_eq fun _ => rfl)

/-- Two actual preparations compare at their native member charts.
The expressions retained by the checker can have different syntax. -/
theorem prepared_methods_coordinates
    (change : Map Δ Γ) {oldBinder : Binder Γ} {newBinder : Binder Δ}
    (oldHost nextHost : Host.{u})
    {oldType : Term oldBinder.scope russellUniverse.{u}} {newType : Term newBinder.scope russellUniverse.{u}}
    {oldValue : Synthesized Γ} {newValue : Synthesized Δ}
    {old : MotiveJudgement oldBinder} {oldBody : Expr old.code} {oldMethod : Expr old.method}
    {next : MotiveJudgement newBinder} {newBody : Expr next.code} {newMethod : Expr next.method}
    (oldRead : SignatureSurface.Binding.motive oldHost oldBinder oldType oldValue = some ⟨old, oldBody, oldMethod⟩)
    (nextRead : SignatureSurface.Binding.motive nextHost newBinder newType newValue = some ⟨next, newBody, newMethod⟩)
    (names : memberCoordinates newValue = (memberCoordinates oldValue).map change.thenMap) :
    next.method.thenMap (universeRead next.code) = (change.thenMap old.method).thenMap (universeRead old.code) := by
  have first := prepared_method_chart oldHost oldType oldRead
  have second := prepared_method_chart nextHost newType nextRead
  exact Option.some.inj (second.symm.trans (names.trans (congrArg (Option.map change.thenMap) first)))

end Names

section Identity

variable {Γ : Context.{u}} (binder : Binder Γ)

/-- The identity is a pointed map on the binder the native reader
actually selected, with no change of its source evidence. -/
def pointedIdentity : PointedMap binder.pointed binder.pointed (Map.identityMap Γ) :=
  ⟨FamilyMap.identityFamily binder.pointed.over, fun _ => rfl⟩

theorem identity_basedMap : (pointedIdentity binder).basedMap = Map.identityMap binder.scope :=
  Map.equal_of_apply_eq fun _ => PointedFamily.Based.equal rfl rfl

def identity_valuesLift : (pointedIdentity binder).values.Lift where
  lift _ original _ := original
  lift_parameter _ _ over := over
  lift_value _ _ _ := rfl
  ext _ same := same

theorem identity_arguments (arguments : Map Γ binder.scope) :
    arguments.thenMap (pointedIdentity binder).basedMap = (Map.identityMap Γ).thenMap arguments := by
  rw [identity_basedMap]
  exact Map.equal_of_apply_eq fun _ => rfl

end Identity

section CheckedInputs

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "Inputs" => InputsWithOutput registry environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output

variable {Γ Δ : Context.{u}} {locals : List (Value Γ)} {nextLocals : List (Value Δ)}
  {point motive method : SignatureCompleteTerms.Raw registry}
  (change : Map Δ Γ) (first : Inputs Γ locals point motive method) (second : Inputs Δ nextLocals point motive method)

/-- Compare the actual selected binders, motive codes and native method
charts without imposing equality of derivation syntax. -/
structure InputChartReindex where
  base : PointedMap second.binder.pointed first.binder.pointed change
  motive_codes : base.basedMap.thenMap first.motiveJudgement.code = second.motiveJudgement.code
  methodCoordinates : memberCoordinates second.methodValue = (memberCoordinates first.methodValue).map change.thenMap

namespace InputChartReindex

variable {change first second} (comparison : InputChartReindex change first second)

include comparison in
theorem motive_methods :
    second.motiveJudgement.method.thenMap (universeRead second.motiveJudgement.code) =
      (change.thenMap first.motiveJudgement.method).thenMap (universeRead first.motiveJudgement.code) :=
  prepared_methods_coordinates change environment.localCompiler.identity environment.localCompiler.identity
    first.preparedRead second.preparedRead comparison.methodCoordinates

def ofInputReindex (legacy : InputReindex change first second) : InputChartReindex change first second :=
  ⟨legacy.base, legacy.motive_codes,
    (congrArg memberCoordinates legacy.methodMatches).trans (coordinates_weaken change first.methodValue)⟩

/-- The same checked inputs admit actual identity comparison for every
native source derivation the checker can retain. -/
def identity (checked : Inputs Γ locals point motive method) :
    InputChartReindex (Map.identityMap Γ) checked checked :=
  ⟨pointedIdentity checked.binder,
    by rw [identity_basedMap]; exact Map.equal_of_apply_eq fun _ => rfl,
    memberCoordinates_identity checked.methodValue⟩

/-- Even self-comparison of a checked named point cannot satisfy the
literal weakening premise of the old interface. -/
theorem no_literal_identity_for_named_point (checked : Inputs Γ locals point motive method)
    (name : Map Γ russellUniverse.{u}) (named : checked.start = .code (Term.named name))
    (legacy : InputReindex (Map.identityMap Γ) checked checked) : False := by
  have literal := legacy.pointMatches.symm
  rw [named] at literal
  exact identity_weakening_changes_named_code name literal

abbrev forgetMap : FamilyMap second.binder.forget first.binder.forget change :=
  forgetMapOf comparison.base

/-- Cartesianity is only required by applications that transport
the entire opened motive scope. -/
def forgetLift (cartesian : comparison.base.values.Lift) : comparison.forgetMap.Lift :=
  forgetLiftOf comparison.base cartesian

end InputChartReindex

end CheckedInputs

end
end NatCubical.Glue.Sections.SignatureBasedInputCharts
