import CubicalSignatureSymbolicClosures

namespace NatCubical.Glue.Sections.SignatureOperationalClosureReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureIntrinsicBoundaries (Realizes)
open SignatureLexicalBoundaryLowering (Denotes)
open SignatureConstructorApplications (UnarySection)
open SignatureSymbolicClosures (Template Closure Captures ExternalSection SmallExternalSection nativeSmallApply)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table)
  {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (Γ : Context.{u})

/-- Read the continuation only after the actual native application.
Each function case retains the same checked shape of the pending
lexical value as the native interpretation. -/
def OperationalInterprets : ∀ {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable},
    Template header scope names → scope.Env Y → Value Γ → Prop
  | _, _, .ordinary term, values, result => Realizes header _ environment Γ values term result
  | _, _, .positive i d _ body, values, pending =>
    ∃ closure : UnarySection Γ, pending = closure.value ∧
      ∀ (argument result : Value Γ) (cube : (Y.carrier i).At d),
        Denotes header environment argument cube →
        Value.positiveApply environment.localCompiler.identity pending argument = some result →
        OperationalInterprets body (values.bindValue cube) result
  | _, _, .external available branches, values, pending =>
    ∃ closure : ExternalSection Γ, pending = closure.value ∧
      ∀ (token : Nat) (chosen : available token) (result : Value Γ),
        Value.externalLargeApply external pending token = some result →
        OperationalInterprets (branches token chosen) values result
  | _, _, .externalSmall available branches, values, pending =>
    ∃ closure : SmallExternalSection external Γ, pending = closure.native ∧
      ∀ (token : Nat) (chosen : available token) (result : Value Γ),
        nativeSmallApply external pending token = some result →
        OperationalInterprets (branches token chosen) values result

theorem interprets_iff {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
    (template : Template header scope names) :
    ∀ (values : scope.Env Y) (value : Value Γ),
      Template.Interprets header environment external Γ template values value ↔
        OperationalInterprets header environment external Γ template values value := by
  induction template with
  | ordinary term =>
    intro values value
    rfl
  | positive i d opened body ih =>
    intro values value
    constructor
    · rintro ⟨closure, rfl, operates⟩
      refine ⟨closure, rfl, ?_⟩
      rintro argument result cube ⟨core, erased, observed⟩ applied
      obtain ⟨code, member, checked, input, converted, rfl⟩ := (closure.applies _ _ _).mp applied
      have exactCore := Option.some.inj (erased.symm.trans input)
      exact (ih _ _).mp (operates code member checked cube converted (exactCore ▸ observed))
    · rintro ⟨closure, rfl, operates⟩
      refine ⟨closure, rfl, ?_⟩
      intro code member checked cube converted observed
      let argument : Value Γ := .core (.member code member)
      have applied := (closure.applies environment.localCompiler.identity argument (closure.instantiate checked)).mpr
        ⟨code, member, checked, rfl, converted, rfl⟩
      exact (ih _ _).mpr (operates argument _ cube ⟨.member code member, rfl, observed⟩ applied)
  | external available branches ih =>
    intro values value
    constructor
    · rintro ⟨closure, rfl, operates⟩
      refine ⟨closure, rfl, ?_⟩
      intro token chosen result applied
      obtain ⟨argument, selected, rfl⟩ := (closure.applies external token result).mp applied
      exact (ih token chosen values _).mp (operates token chosen argument selected)
    · rintro ⟨closure, rfl, operates⟩
      refine ⟨closure, rfl, ?_⟩
      intro token chosen argument selected
      have applied := (closure.applies external token (closure.instantiate argument)).mpr ⟨argument, selected, rfl⟩
      exact (ih token chosen values _).mpr (operates token chosen _ applied)
  | externalSmall available branches ih =>
    intro values value
    constructor
    · rintro ⟨closure, rfl, operates⟩
      refine ⟨closure, rfl, ?_⟩
      intro token chosen result applied
      obtain ⟨argument, selected, rfl⟩ := (closure.applies token result).mp applied
      exact (ih token chosen values _).mp (operates token chosen argument selected)
    · rintro ⟨closure, rfl, operates⟩
      refine ⟨closure, rfl, ?_⟩
      intro token chosen argument selected
      have applied := (closure.applies token (closure.instantiate argument)).mpr ⟨argument, selected, rfl⟩
      exact (ih token chosen values _).mpr (operates token chosen _ applied)

section Closed

variable {scope : DemandScope.{m,m,m} J} (names : Names VarLabel scope.Variable) (current : scope.Env Y)

def ClosedInterprets : Closure header names → Value Γ → Prop
  | .direct term, actual => Realizes header names environment Γ current term actual
  | .capture template assignment, actual =>
    ∃ values, Captures header names assignment rows values current ∧
      OperationalInterprets header environment external Γ template values actual

/-- The closed interpretation retains its original symbolic capture
assignment and replaces only the continuation relation. -/
theorem closed_interprets_iff (closure : Closure header names) (actual : Value Γ) :
    Closure.Interprets header names environment external Γ current closure actual ↔
      ClosedInterprets header environment external Γ names current closure actual := by
  cases closure with
  | direct term => rfl
  | capture template assignment =>
    constructor
    · rintro ⟨values, captures, body⟩
      exact ⟨values, captures, (interprets_iff header environment external Γ template values actual).mp body⟩
    · rintro ⟨values, captures, body⟩
      exact ⟨values, captures, (interprets_iff header environment external Γ template values actual).mpr body⟩

end Closed

end
end NatCubical.Glue.Sections.SignatureOperationalClosureReplay
