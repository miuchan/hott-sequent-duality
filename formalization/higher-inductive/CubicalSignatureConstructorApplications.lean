import CubicalSignatureIntrinsicBoundaries

namespace NatCubical.Glue.Sections.SignatureConstructorApplications

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open SignatureCompleteSignature (Locals fullHost termAdapter)
open SignatureLexicalBoundaryLowering (HeadNames Denotes)
open SignatureIntrinsicBoundaries (Symbolic Local Extension IsExtension Compiles Compatible Related Realizes)
open SignatureNestedInfinitary (Resolved)
open SignatureLargeApplication (Over)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open InfinitaryOperands (Slot Inputs)
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table) {scope : DemandScope.{m,m,m} J}
  (variables : Names VarLabel scope.Variable) (registry : HeadResolution.Registry header.interleaved)

set_option hygiene false in
local notation "LexRaw" => SignatureCompleteTerms.Raw registry

/-- An application spine retains the order and every written argument
of the actual left-associated lexical applications. -/
def applySpine (function : LexRaw) : ∀ {n : Nat}, (Fin n → LexRaw) → LexRaw
  | 0, _ => function
  | n+1, args => .positiveApply (applySpine function (fun k => args k.castSucc)) (args (Fin.last n))

theorem applySpine_extension {n : Nat} (positive : 0 < n) (function : LexRaw) (args : Fin n → LexRaw) :
    IsExtension header registry (applySpine header registry function args) := by
  cases n with
  | zero => cases positive
  | succ n => exact True.intro

/-- A function binding specifies the written constructor branch and
a bijection between its retained slots and the lexical argument order. -/
structure ConstructorBinding where
  head : Nat
  labels : List Nat
  selected : Resolved registry head labels
  found : registry.check head labels = some selected
  layout : ConstructorOperands.Layout (Slot selected.val)
  positive : 0 < layout.size

namespace ConstructorBinding

variable {header registry} (binding : ConstructorBinding header registry)

theorem argument_at {A : Type u} (args : Fin binding.layout.size → A) (index : Fin binding.layout.size) :
    args (binding.layout.number (binding.layout.slot index)) = args index :=
  congrArg args (binding.layout.number_slot index)

end ConstructorBinding

variable (heads : HeadNames header registry) (base : Extension header variables registry)

set_option hygiene false in
local notation "Scope" => List (Option (Local header variables))

/-- A lexical prefix declares the origin of a function position. The
table is read in the actual symbolic scope at that occurrence. -/
abbrev Origins := Scope → Nat → Option (ConstructorBinding header registry)

variable (origins : Origins header variables registry)

/-- This rule consumes exactly one argument per retained slot. Partial
applications remain available to the lexical evaluator as functions. -/
inductive Saturates : Extension header variables registry where
  | boundCall {locals : Scope} {index : Nat} (binding : ConstructorBinding header registry)
      (origin : origins locals index = some binding)
      (args : Fin binding.layout.size → LexRaw)
      (terms : ∀ slot : Slot binding.selected.val,
        Symbolic header variables ((header.signature.head binding.selected.val).inputs.scope.sort slot)
          ((header.signature.head binding.selected.val).inputs.scope.cube slot))
      (children : ∀ slot, Compiles header variables registry heads base locals
        (args (binding.layout.number slot)) (terms slot)) :
      Saturates locals (applySpine header registry (.localVar index) args)
        (Symbolic.call heads binding.selected terms)

abbrev withSaturation : Extension header variables registry :=
  fun locals source {_ _} term => base locals source term ∨ Saturates header variables registry heads base origins locals source term

namespace Saturates

variable {header variables registry heads base origins}

theorem isExtension {locals : Scope} {source : LexRaw} {i d} {term : Symbolic header variables i d}
    (accepted : Saturates header variables registry heads base origins locals source term) :
    IsExtension header registry source := by
  cases accepted with
  | boundCall binding _ args _ _ => exact applySpine_extension header registry binding.positive _ args

theorem compiles {locals : Scope} {source : LexRaw} {i d} {term : Symbolic header variables i d}
    (accepted : Saturates header variables registry heads base origins locals source term) :
    Compiles header variables registry heads (withSaturation header variables registry heads base origins)
      locals source term :=
  .extension accepted.isExtension (.inr accepted)

end Saturates

section Evaluation

variable {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u})
  (full : LedgerIteration.FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (Γ : Context.{u})

set_option hygiene false in
local notation "Check" => (fullHost registry environment external full supplier).term Γ

/-- The spine uses the ordinary typed lexical application at each
successive argument, including any dependent intermediate codomain. -/
noncomputable def runSpine (host : SignatureSurface.Host.{u}) (function : Value Γ) :
    ∀ {n : Nat}, (Fin n → Value Γ) → Option (Value Γ)
  | 0, _ => some function
  | n+1, args => (runSpine host function (fun k => args k.castSucc)).bind fun prior =>
      Value.positiveApply host prior (args (Fin.last n))

theorem check_spine_iff (lexical : Locals Γ) (function : LexRaw) :
    ∀ {n : Nat} (args : Fin n → LexRaw) (result : Value Γ),
      Check lexical (applySpine header registry function args) = some result ↔
        ∃ (fn : Value Γ) (values : Fin n → Value Γ), Check lexical function = some fn ∧
          (∀ k, Check lexical (args k) = some (values k)) ∧
          runSpine Γ environment.localCompiler.identity fn values = some result := by
  intro n
  induction n with
  | zero =>
    intro args result
    constructor
    · intro found
      exact ⟨result, Fin.elim0, found, fun k => k.elim0, rfl⟩
    · rintro ⟨fn, values, found, _, equal⟩
      cases Option.some.inj equal
      exact found
  | succ n ih =>
    intro args result
    change SignatureCompleteTerms.elaborate registry environment external full supplier
      (termAdapter environment.localCompiler.identity external) Γ lexical (.positiveApply
        (applySpine header registry function (fun k => args k.castSucc)) (args (Fin.last n))) = some result ↔ _
    rw [SignatureCompleteTerms.positive_apply_iff]
    constructor
    · rintro ⟨priorResult, argument, prefixAt, argumentAt, applied⟩
      obtain ⟨fn, prior, readFn, each, runPrior⟩ := (ih (fun k => args k.castSucc) _).mp prefixAt
      refine ⟨fn, Fin.lastCases argument prior, readFn, ?_, ?_⟩
      · intro slot
        induction slot using Fin.lastCases with
        | last => simpa only [Fin.lastCases_last, fullHost] using argumentAt
        | cast k => simpa only [Fin.lastCases_castSucc] using each k
      · simp only [runSpine, Fin.lastCases_castSucc, Fin.lastCases_last, runPrior, Option.bind_some]
        exact applied
    · rintro ⟨fn, values, readFn, each, run⟩
      rw [runSpine, Option.bind_eq_some_iff] at run
      obtain ⟨priorResult, runPrior, applied⟩ := run
      refine ⟨priorResult, values (Fin.last n), (ih (fun k => args k.castSucc) _).mpr ?_, each _, applied⟩
      exact ⟨fn, fun k => values k.castSucc, readFn, fun k => each k.castSucc, runPrior⟩

theorem runSpine_one (host : SignatureSurface.Host.{u}) (function : Value Γ)
    {n : Nat} (size : n = 1) (args : Fin n → Value Γ) :
    runSpine Γ host function args = Value.positiveApply host function (args (size.symm ▸ (0 : Fin 1))) := by
  subst n
  rfl

/-- The actual one-argument positive family and its closure. Applying
it retains the decoded member check and the genuine dependent codomain. -/
structure UnarySection (Γ : Context.{u}) where
  base : Context.{u}
  parameter : Map Γ base
  domain : Term base russellUniverse.{u}
  body : TypeForm (Russell.decodeFibrant domain.name).family.total
  function : Term Γ (TypeForm.inductiveProduct domain body).formed.total
  over : Over (TypeForm.inductiveProduct domain body).formed.projection parameter function

namespace UnarySection

variable {Γ} (closure : UnarySection Γ)

def value : Value Γ :=
  .bound ⟨closure.base, .inductiveProduct closure.domain closure.body, closure.parameter⟩ closure.function closure.over

abbrev CheckedArgument := MemberAt (closure.parameter.thenMap closure.domain.name)

noncomputable def instantiate (argument : closure.CheckedArgument) : Value Γ :=
  Value.applyAt closure.parameter closure.body closure.function closure.over
    (SignatureLargeApplication.decodedArgument closure.parameter closure.domain argument)
    (SignatureLargeApplication.decodedArgument_at closure.parameter closure.domain argument)

theorem applies (host : SignatureSurface.Host.{u}) (argument result : Value Γ) :
    Value.positiveApply host closure.value argument = some result ↔
      ∃ (actual : Map Γ russellUniverse.{u}) (member : MemberAt actual) (checked : closure.CheckedArgument),
        argument.eraseCore = some (.member actual member) ∧ host.member member = some checked ∧
        result = closure.instantiate checked :=
  Value.positiveApply_product_iff host closure.parameter closure.domain closure.body closure.function closure.over argument result

end UnarySection

variable (binding : ConstructorBinding header registry)

/-- An introduction certificate for a curried constructor relates the
bound function's actual applications to the declared input domain and
the output of the selected row. The lexical function is kept unchanged. -/
structure Curried (function : Value Γ) : Prop where
  domain : ∀ (args : Fin binding.layout.size → Value Γ) (inputs : Inputs Y binding.selected.val)
    (result : Value Γ),
    (∀ slot, Denotes header environment (args (binding.layout.number slot)) (inputs slot)) →
    runSpine Γ environment.localCompiler.identity function args = some result →
    (domains.context binding.selected.val).Valid rows inputs
  output : ∀ (args : Fin binding.layout.size → Value Γ) (row : rows.Row binding.selected.val) (result : Value Γ),
    (∀ slot, Denotes header environment (args (binding.layout.number slot)) (rows.input row slot)) →
    runSpine Γ environment.localCompiler.identity function args = some result →
    Denotes header environment result (rows.output row)

namespace Curried

variable {header registry environment Γ binding}

private theorem first_index {n : Nat} (size : n = 1) (slot : Fin n) : slot = size.symm ▸ (0 : Fin 1) := by
  subst n
  apply Fin.ext
  have bounded := slot.isLt
  change slot.val = 0
  omega

/-- Build the provenance certificate for an actual unary section. The
two premises compare its declared member check and instantiated section
with the named constructor's domain and its row. -/
theorem ofUnary (closure : UnarySection Γ) (size : binding.layout.size = 1)
    (slot : Slot binding.selected.val)
    (domain : ∀ (actual : Map Γ russellUniverse.{u}) (member : MemberAt actual) (checked : closure.CheckedArgument)
      (inputs : Inputs Y binding.selected.val),
      environment.localCompiler.identity.member member = some checked →
      (environment.host Γ).operand (.member actual member) (inputs slot) →
      (domains.context binding.selected.val).Valid rows inputs)
    (output : ∀ (actual : Map Γ russellUniverse.{u}) (member : MemberAt actual) (checked : closure.CheckedArgument)
      (row : rows.Row binding.selected.val),
      environment.localCompiler.identity.member member = some checked →
      (environment.host Γ).operand (.member actual member) (rows.input row slot) →
      Denotes header environment (closure.instantiate checked) (rows.output row)) :
    Curried header registry environment Γ binding closure.value := by
  constructor
  · intro args inputs result readings applied
    rw [runSpine_one Γ _ _ size, ← first_index size (binding.layout.number slot)] at applied
    obtain ⟨actual, member, checked, erased, converted, exactValue⟩ := (closure.applies _ _ _).mp applied
    obtain ⟨core, reading, input⟩ := readings slot
    have agrees := Option.some.inj (reading.symm.trans erased)
    exact domain actual member checked inputs converted (agrees ▸ input)
  · intro args row result readings applied
    rw [runSpine_one Γ _ _ size, ← first_index size (binding.layout.number slot)] at applied
    obtain ⟨actual, member, checked, erased, converted, exactValue⟩ := (closure.applies _ _ _).mp applied
    obtain ⟨core, reading, input⟩ := readings slot
    have agrees := Option.some.inj (reading.symm.trans erased)
    exact exactValue.symm ▸ output actual member checked row converted (agrees ▸ input)

end Curried

/-- The syntax and semantics use the same position, lexical value and
resolved constructor branch. -/
def BoundClosures (symbolic : Scope) (lexical : Locals Γ) : Prop :=
  ∀ (index : Nat) (found : ConstructorBinding header registry) (function : Value Γ),
    origins symbolic index = some found → lexical[index]? = some function →
    Curried header registry environment Γ found function

variable (valuation : scope.Env Y)

namespace Saturates

variable {header variables registry heads base origins environment external full supplier Γ valuation}

/-- Replay the actual lexical spine and retain its original binding,
every argument check, and the row witnessing the symbolic call. -/
theorem evaluates_row (laws : Compatible header variables registry base environment external full supplier Γ valuation)
    {symbolic : Scope} {lexical : Locals Γ} {result : Value Γ} {index : Nat}
    (binding : ConstructorBinding header registry) (origin : origins symbolic index = some binding)
    (args : Fin binding.layout.size → LexRaw)
    (terms : ∀ slot : Slot binding.selected.val,
      Symbolic header variables ((header.signature.head binding.selected.val).inputs.scope.sort slot)
        ((header.signature.head binding.selected.val).inputs.scope.cube slot))
    (children : ∀ slot, Compiles header variables registry heads base symbolic
        (args (binding.layout.number slot)) (terms slot))
    (related : Related header variables environment Γ valuation symbolic lexical)
    (closures : BoundClosures header variables registry origins environment Γ symbolic lexical)
    (checked : Check lexical (applySpine header registry (.localVar index) args) = some result) :
    ∃ (fn : Value Γ) (values : Fin binding.layout.size → Value Γ) (row : rows.Row binding.selected.val),
      lexical[index]? = some fn ∧
      (∀ k, Check lexical (args k) = some (values k)) ∧
      runSpine Γ environment.localCompiler.identity fn values = some result ∧
      (∀ slot, DemandTerm.Eval rows valuation ((terms slot).code.lower C) (rows.input row slot) ∧
        Denotes header environment (values (binding.layout.number slot)) (rows.input row slot)) ∧
      Denotes header environment result (rows.output row) := by
  obtain ⟨fn, values, functionAt, argumentsAt, ran⟩ :=
    (check_spine_iff header registry environment external full supplier Γ lexical _ args result).mp checked
  have found := closures _ binding fn origin functionAt
  have readEach : ∀ slot, Realizes header variables environment Γ valuation (terms slot)
      (values (binding.layout.number slot)) := fun slot =>
    (children slot).interprets laws related (argumentsAt _)
  classical
  let inputs : Inputs Y binding.selected.val := fun slot => Classical.choose (readEach slot)
  have evalEach (slot : Slot binding.selected.val) :
      DemandTerm.Eval rows valuation ((terms slot).code.lower C) (inputs slot) :=
    (Classical.choose_spec (readEach slot)).1
  have denoteEach (slot : Slot binding.selected.val) :
      Denotes header environment (values (binding.layout.number slot)) (inputs slot) :=
    (Classical.choose_spec (readEach slot)).2
  let row := (environment.host Γ).row binding.selected.val inputs (found.domain values inputs result denoteEach ran)
  refine ⟨fn, values, row.val, functionAt, argumentsAt, ran, ?_, ?_⟩
  · intro slot
    exact (row.property slot).symm ▸ ⟨evalEach slot, denoteEach slot⟩
  · exact found.output values row.val result (fun slot => (row.property slot).symm ▸ denoteEach slot) ran

/-- For every model and related valuation, the saturated application is
evaluated from the real lexical operands and the actual constructor row. -/
theorem interprets (laws : Compatible header variables registry base environment external full supplier Γ valuation)
    {symbolic : Scope} {source : LexRaw} {i d} {term : Symbolic header variables i d}
    (accepted : Saturates header variables registry heads base origins symbolic source term)
    {lexical : Locals Γ} {result : Value Γ}
    (related : Related header variables environment Γ valuation symbolic lexical)
    (closures : BoundClosures header variables registry origins environment Γ symbolic lexical)
    (checked : Check lexical source = some result) :
    Realizes header variables environment Γ valuation term result := by
  cases accepted with
  | boundCall binding origin args terms children =>
    obtain ⟨_, _, row, _, _, _, inputs, output⟩ :=
      evaluates_row laws binding origin args terms children related closures checked
    exact ⟨rows.output row, DemandTerm.Eval.call (records := rows) (env := valuation)
      (fun slot => (terms slot).code.lower C) row (fun slot => (inputs slot).1), output⟩

end Saturates

/-- A clause can use either its original extension or the certified
saturated constructor application at a related lexical prefix. -/
theorem withSaturation_sound (laws : Compatible header variables registry base environment external full supplier Γ valuation)
    {symbolic : Scope} {source : LexRaw} {i d} {term : Symbolic header variables i d}
    {lexical : Locals Γ} {result : Value Γ}
    (related : Related header variables environment Γ valuation symbolic lexical)
    (closures : BoundClosures header variables registry origins environment Γ symbolic lexical)
    (derives : withSaturation header variables registry heads base origins symbolic source term)
    (checked : Check lexical source = some result) :
    Realizes header variables environment Γ valuation term result :=
  derives.elim (fun previous => laws.extension previous related checked)
    (fun obtained => obtained.interprets laws related closures checked)

end Evaluation

end NatCubical.Glue.Sections.SignatureConstructorApplications
