import CubicalSignatureNativeConstructorModel
import CubicalSignatureInferredResultRealization
import CubicalSignatureFormedNativeCallReplay

namespace NatCubical.Glue.Sections.SignatureNativeBoundaryApplications

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDeclarativeApplications (PositiveCut ExternalCut)
open SignatureLargeApplication (Over)

universe u m

noncomputable section

/-- A section is a natural map to the actual formed native type. -/
structure Section {X : Context.{u}} (type : TypeForm X) where
  name : Map X type.formed.total
  over : ∀ {d} (point : X.At d), type.formed.projection.apply (name.apply point) = point

namespace Section

variable {X : Context.{u}} {type : TypeForm X} (bodyName : Section type)

/-- The section need only agree on its executed name. Native application
retains its original expression and need not return a named term. -/
def At {Γ : Context.{u}} (change : Map Γ X) (value : Value Γ) : Prop :=
  ∃ (term : Term Γ type.formed.total) (over : Over type.formed.projection change term),
    value = .bound ⟨X, type, change⟩ term over ∧ term.name = change.thenMap bodyName.name

def value {Γ : Context.{u}} (change : Map Γ X) : Value Γ :=
  .bound ⟨X, type, change⟩ (.named (change.thenMap bodyName.name)) (fun point => bodyName.over (change.apply point))

theorem value_at {Γ : Context.{u}} (change : Map Γ X) : bodyName.At change (bodyName.value change) :=
  ⟨.named (change.thenMap bodyName.name), fun point => bodyName.over (change.apply point), rfl, rfl⟩

end Section

section Abstraction

open SignatureLargeFormations (Formed)

variable {X : Context.{u}} {domain : Fibrant.{u+1,u} X} {body : TypeForm domain.family.total}

private def abstractProduct (type : Formed domain.family.total) (bodyName : Map domain.family.total type.total)
    (over : ∀ {d} (point : domain.family.total.At d), type.projection.apply (bodyName.apply point) = point) :
    Map X (Formed.product domain type).total := by
  cases type <;> exact DependentProduct.abstract bodyName over

private theorem abstractProduct_over (type : Formed domain.family.total) (bodyName : Map domain.family.total type.total)
    (over : ∀ {d} (point : domain.family.total.At d), type.projection.apply (bodyName.apply point) = point) :
    ∀ {d} (point : X.At d),
      (Formed.product domain type).projection.apply ((abstractProduct type bodyName over).apply point) = point := by
  cases type <;> intro _ _ <;> rfl

def Section.abstractPositive {code : Term X russellUniverse.{u}}
    {body : TypeForm (Russell.decodeFibrant code.name).family.total} (bodyName : Section body) :
    Section (.inductiveProduct code body) :=
  ⟨abstractProduct body.formed bodyName.name bodyName.over, abstractProduct_over body.formed bodyName.name bodyName.over⟩

def Section.abstractExternal (bodyName : Section body) : Section (.externalProduct domain body) :=
  ⟨abstractProduct body.formed bodyName.name bodyName.over, abstractProduct_over body.formed bodyName.name bodyName.over⟩

private theorem evaluate_abstract
    {D B : Context.{u}} {a : Map D X} {b : Map B D}
    (bodyName : Map D B) (over : ∀ {d} (point : D.At d), b.apply (bodyName.apply point) = point)
    {d : Nat} (point : X.At d) (argument : D.At d)
    (fits : a.apply argument = ((DependentProduct.abstract (a := a) (b := b) bodyName over).apply point).1) :
    DependentProduct.evaluate ((DependentProduct.abstract (a := a) (b := b) bodyName over).apply point) argument fits =
      bodyName.apply argument := rfl

private theorem kernel_abstract {Γ : Context.{u}}
    (type : Formed domain.family.total) (bodyName : Map domain.family.total type.total)
    (over : ∀ {d} (point : domain.family.total.At d), type.projection.apply (bodyName.apply point) = point)
    (change : Map Γ X) (function : Term Γ (Formed.product domain type).total)
    (fnOver : Over (Formed.product domain type).projection change function)
    (represented : function.name = change.thenMap (abstractProduct type bodyName over))
    (argument : Term Γ domain.family.total) (argOver : Over domain.family.projection change argument) :
    (SignatureLargeApplication.apply change type function fnOver argument argOver).name =
      argument.name.thenMap bodyName := by
  cases type with
  | small A =>
    apply Map.equal_of_apply_eq
    intro d point
    let witness := (argOver point).trans (fnOver point).symm
    change DependentProduct.evaluate (function.name.apply point) (argument.name.apply point) witness = _
    exact (DependentProduct.evaluate_eq
      (congrArg (fun name => name.apply point) represented) rfl witness
      (argOver point)).trans (evaluate_abstract bodyName over (change.apply point) (argument.name.apply point) (argOver point))
  | large A =>
    apply Map.equal_of_apply_eq
    intro d point
    let witness := (argOver point).trans (fnOver point).symm
    change DependentProduct.evaluate (function.name.apply point) (argument.name.apply point) witness = _
    exact (DependentProduct.evaluate_eq
      (congrArg (fun name => name.apply point) represented) rfl witness
      (argOver point)).trans (evaluate_abstract bodyName over (change.apply point) (argument.name.apply point) (argOver point))

private theorem applyAt_at {Γ : Context.{u}} (change : Map Γ X) (bodyName : Section body)
    (function : Term Γ (Formed.product domain body.formed).total)
    (fnOver : Over (Formed.product domain body.formed).projection change function)
    (represented : function.name = change.thenMap (abstractProduct body.formed bodyName.name bodyName.over))
    (argument : Term Γ domain.family.total) (argOver : Over domain.family.projection change argument) :
    bodyName.At argument.name (Value.applyAt change body function fnOver argument argOver) := by
  exact ⟨SignatureLargeApplication.apply change body.formed function fnOver argument argOver,
    fun point => SignatureLargeApplication.apply_at change body.formed function fnOver argument argOver point, rfl,
    kernel_abstract body.formed bodyName.name bodyName.over change function fnOver represented argument argOver⟩

/-- The real positive cut of an abstraction retains its cut expression
and executes the body at the converted argument's precise substitution. -/
theorem Section.positive_cut {Γ : Context.{u}} (identity : SignatureSurface.Host.{u}) (change : Map Γ X)
    {code : Term X russellUniverse.{u}} {body : TypeForm (Russell.decodeFibrant code.name).family.total}
    (bodyName : Section body) {function input result : Value Γ}
    (represented : (bodyName.abstractPositive).At change function)
    (cut : PositiveCut identity function input result) :
    ∃ (actual : Map Γ russellUniverse.{u}) (raw : MemberAt actual) (selected : MemberAt (change.thenMap code.name)),
      input.eraseCore = some (.member actual raw) ∧ identity.member raw = some selected ∧
      bodyName.At (SignatureLargeApplication.decodedArgument change code selected).name result := by
  obtain ⟨name, nameAt, rfl, represented⟩ := represented
  obtain ⟨actual, raw, selected, inputAt, converted, rfl⟩ :=
    (Value.positiveApply_product_iff identity change code body name nameAt input result).mp (PositiveCut.exact.mp cut)
  refine ⟨actual, raw, selected, inputAt, converted, ?_⟩
  exact applyAt_at change bodyName name nameAt represented
    (SignatureLargeApplication.decodedArgument change code selected)
    (SignatureLargeApplication.decodedArgument_at change code selected)

open SignatureKaposiKovacsSyntax (ExternalTheory)

theorem Section.external_cut (host : Host.{u}) (scope : Scope.{u}) (change : Map scope.total X)
    (bodyName : Section body) (token : Nat) {function result : Value scope.total}
    (represented : bodyName.abstractExternal.At change function)
    (cut : ExternalCut host scope function token result) :
    ∃ (external : Fibrant.{u+1,u} scope.base) (argument : SignatureExternalProducts.Argument external)
      (fits : external.reindex scope.parameters = domain.reindex change),
      host.external.term scope.base token = some ⟨external, argument⟩ ∧
      bodyName.At (SignatureLargeApplication.externalArgument change domain
        (fits ▸ ExternalTheory.pullArgument scope.parameters argument)).name result := by
  obtain ⟨name, nameAt, rfl, represented⟩ := represented
  obtain ⟨external, argument, fits, native, rfl⟩ :=
    (host.largeApply_iff scope change domain body name nameAt token result).mp (ExternalCut.exact.mp cut)
  let selected : SignatureExternalProducts.Argument (domain.reindex change) := fits ▸ ExternalTheory.pullArgument scope.parameters argument
  refine ⟨external, argument, fits, native, ?_⟩
  exact applyAt_at change bodyName name nameAt represented
    (SignatureLargeApplication.externalArgument change domain selected)
    (SignatureLargeApplication.externalArgument_at change domain selected)

end Abstraction

section Implementation

open SignatureKaposiKovacsSyntax (ExternalTheory)

/-- A typed section can be abstracted over the constructor's entire
written binder spine. Each binder uses its actual dependent formation. -/
inductive Implementation : ∀ {X : Context.{u}}, TypeForm X → List Argument → Type (u+2) where
  | terminal {X : Context.{u}} {type : TypeForm X} (value : Section type) : Implementation type []
  | positive {X : Context.{u}} {code : Term X russellUniverse.{u}} {rest : List Argument}
      {body : TypeForm (Russell.decodeFibrant code.name).family.total} {source : RawTerm}
      (child : Implementation body rest) : Implementation (.inductiveProduct code body) (.positive source :: rest)
  | external {X : Context.{u}} {domain : Fibrant.{u+1,u} X} {rest : List Argument}
      {body : TypeForm domain.family.total} {token : Nat}
      (child : Implementation body rest) : Implementation (.externalProduct domain body) (.external token :: rest)

def Implementation.abstraction : ∀ {X : Context.{u}} {type : TypeForm X} {args : List Argument},
    Implementation type args → Section type
  | _, _, _, .terminal value => value
  | _, _, _, .positive child => child.abstraction.abstractPositive
  | _, _, _, .external child => child.abstraction.abstractExternal

private def addOperand {args : List Argument} {source : RawTerm}
    {Operand : PositivePosition.{m} (.positive source :: args) → Type m}
    (first : Operand (.inl PUnit.unit)) (remaining : ∀ position : PositivePosition.{m} args, Operand (.inr position)) :
    ∀ position, Operand position
  | .inl ⟨⟩ => first
  | .inr position => remaining position

variable (host : Host.{u}) (scope : Scope.{u})

/-- Check the model only on the actual opened sections. Positive requirements
use the host's converted member, and external ones use its actual term lookup.
Only the terminal requires a law relating an executed map to a model output. -/
def Implementation.Requirements : ∀ {X : Context.{u}} {type : TypeForm X} {args : List Argument},
    Implementation type args → Map scope.total X →
    (Operand : PositivePosition.{m} args → Type m) →
    (∀ position, Value scope.total → Operand position → Prop) →
    ((∀ position, Operand position) → Value scope.total → Prop) → Prop
  | _, _, _, .terminal name, change, _, _, finish =>
    ∀ actual, name.At change actual → finish (fun point => point.elim) actual
  | _, _, _, .positive (code := code) child, change, Operand, sees, finish =>
    ∀ (input : Value scope.total) (cube : Operand (.inl PUnit.unit))
      (actual : Map scope.total russellUniverse.{u}) (written : MemberAt actual)
      (chosen : MemberAt (change.thenMap code.name)),
      sees (.inl PUnit.unit) input cube → input.eraseCore = some (.member actual written) →
        host.identity.member written = some chosen →
          child.Requirements (SignatureLargeApplication.decodedArgument change code chosen).name
            (fun position => Operand (.inr position)) (fun position => sees (.inr position))
            (fun later => finish (addOperand cube later))
  | _, _, _, .external (domain := domain) (token := token) child, change, Operand, sees, finish =>
    ∀ (actual : Fibrant.{u+1,u} scope.base) (written : SignatureExternalProducts.Argument actual)
      (fits : actual.reindex scope.parameters = domain.reindex change),
      host.external.term scope.base token = some ⟨actual, written⟩ →
        child.Requirements (SignatureLargeApplication.externalArgument change domain
          (fits ▸ ExternalTheory.pullArgument scope.parameters written)).name Operand sees finish

/-- A represented native root satisfies the existing curried model law
by exact application of its genuine abstraction at every reached binder. -/
theorem Implementation.curried {X : Context.{u}} {type : TypeForm X} {args : List Argument}
    (implementation : Implementation type args) (change : Map scope.total X)
    {Operand : PositivePosition.{m} args → Type m} {sees : ∀ position, Value scope.total → Operand position → Prop}
    {terminal : (∀ position, Operand position) → Value scope.total → Prop}
    (requirements : implementation.Requirements host scope change Operand sees terminal)
    {value : Value scope.total} (represented : implementation.abstraction.At change value) :
    Curried host scope Operand sees terminal value := by
  induction implementation generalizing value with
  | terminal name => exact requirements value represented
  | @positive X code rest body source child induction =>
    intro operand cube next observed cut
    obtain ⟨actual, written, chosen, raw, conversion, selected⟩ :=
      Section.positive_cut host.identity change child.abstraction represented cut
    exact induction _ (requirements operand cube actual written chosen observed raw conversion) selected
  | @external X domain rest body token child induction =>
    intro next cut
    obtain ⟨actual, written, fits, read, selected⟩ :=
      Section.external_cut host scope change child.abstraction token represented cut
    exact induction _ (requirements actual written fits read) selected

end Implementation

section Atlas

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsComputedAtlas (Atlas)

variable {host : Host.{u}}

/-- The data to supply at a native constructor declaration is one natural
section in the original terminal context, open over all earlier binders. -/
def TerminalSection : ∀ {scope : Scope.{u}} {raw : RawType} {type : TypeForm scope.total},
    Recipe host scope raw type → Type (u+1)
  | _, _, _, .universeType scope => Section (X := scope.total) .universeType
  | _, _, _, .decoded (code := code) _ => Section (.decoded code)
  | _, _, _, .identity (a := first) (b := next) _ _ => Section (.codeIdentity first next)
  | _, _, _, .positive _ tail => TerminalSection tail
  | _, _, _, .external _ tail => TerminalSection tail

def Implementation.compile : ∀ {scope : Scope.{u}} {raw : RawType} {type : TypeForm scope.total}
    (recipe : Recipe host scope raw type), TerminalSection recipe →
    (args : List Argument) → Option (Implementation type args)
  | _, _, _, .universeType _, value, [] => some (.terminal value)
  | _, _, _, .decoded _, value, [] => some (.terminal value)
  | _, _, _, .identity _ _, value, [] => some (.terminal value)
  | _, _, _, .positive _ tail, value, .positive _ :: rest => (compile tail value rest).map .positive
  | _, _, _, .external _ tail, value, .external _ :: rest => (compile tail value rest).map .external
  | _, _, _, _, _, _ => none

variable {J : SortCategory.{m,m}} {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {B : Context.{u}}
  {scope : Scope.{u}} {raw : RawType} {type : TypeForm scope.total}
  {recipe : Recipe host scope raw type} {chart : Map B scope.base} {vars : Type m}
  (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart vars)

theorem Implementation.available (value : TerminalSection recipe)
    (layout : Layout.{m}) (prior : layout.Slot → RawTerm) (args : List Argument)
    (saturated : ((Unary.ofAtlas atlas).read layout prior args).isSome) :
    (Implementation.compile recipe value args).isSome := by
  induction atlas generalizing layout args with
  | result =>
    cases args with
    | nil => rfl
    | cons => cases saturated
  | positive _ tail continuation =>
    cases args with
    | nil => cases saturated
    | cons next rest =>
      cases next with
      | external => cases saturated
      | positive source =>
        exact Option.isSome_map.trans (continuation value (.extend layout PUnit)
          (Sum.elim prior (fun _ => source)) rest (Option.isSome_map.symm.trans saturated))
  | external branch continuation =>
    cases args with
    | nil => cases saturated
    | cons next rest =>
      cases next with
      | positive => cases saturated
      | external token =>
        rw [Option.isSome_iff_exists] at saturated
        obtain ⟨accepted, exactRead⟩ := saturated
        obtain ⟨selected, _, childAt⟩ := Option.bind_eq_some_iff.mp exactRead
        obtain ⟨child, read, _⟩ := Option.map_eq_some_iff.mp childAt
        exact Option.isSome_map.trans
          (continuation selected.val value layout prior rest (Option.isSome_of_eq_some read))

/-- Recovery of the actual checked written binder sequence is sufficient
to build the typed native abstraction from its one open terminal section. -/
def Implementation.fromAtlas (value : TerminalSection recipe)
    (layout : Layout.{m}) (prior : layout.Slot → RawTerm) (args : List Argument)
    (saturated : ((Unary.ofAtlas atlas).read layout prior args).isSome) : Implementation type args :=
  (Implementation.compile recipe value args).get (Implementation.available atlas value layout prior args saturated)

private theorem read_cast {SortLabel VarLabel Slots : Type m}
    {first next : Written SortLabel VarLabel Token Slots} (same : first = next)
    (unary : Unary next) (layout : Layout.{m}) (prior : layout.Slot → RawTerm) (args : List Argument) :
    (((same.symm ▸ unary : Unary first)).read layout prior args).isSome =
      (unary.read layout prior args).isSome := by
  cases same
  rfl

/-- At an actually located call, a registration from this atlas supplies
the saturation proof directly. -/
def Implementation.atLocated {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
    {printRoot : Nat → Label} {bindings : Nat → Option (Binding (table := table) printRoot)}
    (checkedAtlas : Atlas (VarLabel := VarLabel) sorts recipe chart PEmpty)
    {source : RawTerm} (located : Located bindings source) (value : TerminalSection recipe)
    (head : Nat) (root : Root) (registered : table.names.lookup (printRoot head) = some root)
    (generated : table.declare root = checkedAtlas.constructorType.generate)
    (chosen : located.binding = Binding.ofAtlas (printRoot := printRoot) head root registered checkedAtlas generated) :
    Implementation type located.arguments := by
  have found : (located.binding.read located.arguments).isSome := Option.isSome_of_eq_some located.operandsRead
  rw [chosen] at found
  have saturated := (read_cast generated (Unary.ofAtlas checkedAtlas) .empty PEmpty.elim located.arguments).symm
  exact Implementation.fromAtlas checkedAtlas value .empty PEmpty.elim located.arguments (saturated.trans found)

end Atlas

section Modeled

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open InfinitaryOperands (SlotValue Inputs)
open SignatureLexicalBoundaryLowering (Denotes)
open SignatureUnifiedSurface (InfinitaryEnvironment)

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Root RootLabel : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root RootLabel} {header : Table.Checked sorts table}
  {printRoot : Nat → RootLabel} {bindings : Nat → Option (Binding (table := table) printRoot)}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains rows)
  (host : Host.{u}) (scope : Scope.{u}) {source : RawTerm} (located : Located bindings source)

set_option hygiene false in
local notation "Operation" => (located.checkedCall (header := header)).selected.val
set_option hygiene false in
local notation "Order" => located.schedule (header := header)

/-- Recover the typed row input family from the model's readings at
the actual positive binder positions. -/
def Located.inputsAt (observed : ∀ position, SlotValue Y (Operation) ((Order).slot position)) :
    Inputs Y (Operation) :=
  fun slot => (Order).slot_position slot ▸ observed ((Order).position slot)

variable (name : Naming (header := header) (Y := Y) scope located)

theorem modeled_of_implementation {X : Context.{u}} {type : TypeForm X}
    (implementation : Implementation type located.arguments) (change : Map scope.total X)
    (root : ∀ actual, scope.locals[located.index]? = some actual → implementation.abstraction.At change actual)
    (requirements : implementation.Requirements host scope change
      (fun position => SlotValue Y (Operation) ((Order).slot position))
      (fun _ native cube => Denotes header environment native cube)
      (fun observed => RowMeaning (rows := rows) scope located name (located.inputsAt observed))) :
    Modeled environment host scope located name :=
  fun actual found => implementation.curried host scope change requirements (root actual found)

theorem modeled_of_named_root {X : Context.{u}} {type : TypeForm X}
    (implementation : Implementation type located.arguments) (change : Map scope.total X)
    (root : scope.locals[located.index]? = some (implementation.abstraction.value change))
    (requirements : implementation.Requirements host scope change
      (fun position => SlotValue Y (Operation) ((Order).slot position))
      (fun _ native cube => Denotes header environment native cube)
      (fun observed => RowMeaning (rows := rows) scope located name (located.inputsAt observed))) :
    Modeled environment host scope located name := by
  apply modeled_of_implementation environment host scope located name implementation change _ requirements
  intro native found
  exact Option.some.inj (root.symm.trans found) ▸ implementation.abstraction.value_at change

end Modeled

section FullRowSections

open PrincipalMatching PrincipalMatching.DecodedConstructors LedgerIteration
open InfinitaryOperands (Inputs)
open BoundSides (CubeSub)
open SignatureInferredResultRealization (code name terminal)
open SignatureLexicalChartReindex (observeMember observe_lift)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (full : FullTarget rows (domains.templates C)) (operation : signature.lower.Operation) {X : Context.{m}}

set_option hygiene false in
local notation "Degree" => (signature.lower.head operation).cube
set_option hygiene false in
local notation "Carrier" => Y.carrier (signature.lower.head operation).sort

/-- An actual tuple at each point of the open native terminal context.
The tuple is kept by cubical substitution while its output is sampled at
the specified, possibly varying, cubical parameter. -/
structure RowFamily where
  inputs : ∀ {degree}, X.At degree → Inputs Y operation
  admitted : ∀ {degree} (point : X.At degree), (domains.context operation).Valid rows (inputs point)
  stable : ∀ {d e} (point : X.At d) (sub : CubeSub d e), inputs (X.restrict point sub) = inputs point
  parameter : Map X (representable Degree)

variable {operation} (family : RowFamily (domains := domains) (rows := rows) operation (X := X))

def RowFamily.row {d : Nat} (point : X.At d) : {row : rows.Row operation // ∀ slot, rows.input row slot = family.inputs point slot} :=
  let existsRow := (domains.argument_fibres_iff_rows C rows full operation (family.inputs point)).mp (family.admitted point)
  ⟨Classical.choose existsRow, Classical.choose_spec existsRow⟩

theorem RowFamily.output_restrict {d e : Nat} (point : X.At d) (sub : CubeSub d e) :
    rows.output (family.row full (X.restrict point sub)).val = rows.output (family.row full point).val :=
  full.functional _ _ (fun slot => ((family.row full (X.restrict point sub)).property slot).trans
    ((congrFun (family.stable point sub) slot).trans ((family.row full point).property slot).symm))

/-- Fullness supplies each row. Functionality and the actual parameter map
make the named outputs a genuine natural section. -/
def RowFamily.result : Map X (Carrier) where
  apply point := (nameMap (rows.output (family.row full point).val)).apply (family.parameter.apply point)
  natural point sub := by
    have same := family.output_restrict full point sub
    rw [same, ← family.parameter.natural]
    exact (nameMap (rows.output (family.row full point).val)).natural (family.parameter.apply point) sub

theorem RowFamily.result_along {Γ : Context.{m}} (change : Map Γ X) (inputs : Inputs Y operation)
    (seen : ∀ {d} (point : Γ.At d), family.inputs (change.apply point) = inputs)
    (row : rows.Row operation) (rowAt : ∀ slot, rows.input row slot = inputs slot) :
    change.thenMap (family.result full) = (change.thenMap family.parameter).thenMap (nameMap (rows.output row)) := by
  apply Map.equal_of_apply_eq
  intro d point
  have equal := full.functional (family.row full (change.apply point)).val row (fun slot =>
    ((family.row full (change.apply point)).property slot).trans
      ((congrFun (seen point) slot).trans (rowAt slot).symm))
  exact congrArg (fun output => (nameMap output).apply (family.parameter.apply (change.apply point))) equal

variable (kan : Kan Cofibrations.original (terminal (Carrier)))

def RowFamily.member : MemberAt (code kan X) := name kan (family.result full)

def RowFamily.implementation : Section (.decoded (.named (code kan X))) :=
  ⟨(family.member full kan).term.name, (family.member full kan).atParameter⟩

theorem RowFamily.implementation_reads {Γ : Context.{m}} (change : Map Γ X) {native : Value Γ}
    (represented : (family.implementation full kan).At change native) :
    ∃ read : MemberAt (change.thenMap (code kan X)),
      native.eraseCore = some (.member (change.thenMap (code kan X)) read) ∧
      observeMember read = change.thenMap (observeMember (family.member full kan)) := by
  obtain ⟨formed, over, rfl, exactName⟩ := represented
  let read := SignatureLexical.member change (code kan X) formed.name over
  exact ⟨read, rfl, (observe_lift change (code kan X) formed.name over).trans
    (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap (code kan X)).value) exactName)⟩

private theorem namedMember_equal {Γ : Context.{m}} {first next : Map Γ russellUniverse.{m}}
    (before : Map Γ (Russell.decodeFibrant first).family.total)
    (beforeAt : ∀ {d} (point : Γ.At d), (before.apply point).1 = point)
    (after : Map Γ (Russell.decodeFibrant next).family.total)
    (afterAt : ∀ {d} (point : Γ.At d), (after.apply point).1 = point)
    (sameCode : first = next)
    (agrees : observeMember (⟨.named before, beforeAt⟩ : MemberAt first) =
      observeMember (⟨.named after, afterAt⟩ : MemberAt next)) :
    SignatureSurface.Synthesized.member first ⟨.named before, beforeAt⟩ =
      SignatureSurface.Synthesized.member next ⟨.named after, afterAt⟩ := by
  cases sameCode
  have same := SignatureLexicalChartReindex.member_name_of_observe
    (⟨.named before, beforeAt⟩ : MemberAt first) ⟨.named after, afterAt⟩ agrees
  change before = after at same
  cases same
  rfl

private theorem observe_name {A : Presheaf.{m}} {Γ : Context.{m}}
    (kan : Kan Cofibrations.original (terminal A)) (value : Map Γ A) :
    observeMember (name kan value) =
      (value.thenMap (SignatureInferredResultRealization.pack A)).thenMap
        (Russell.classifyTotal (SignatureInferredResultRealization.ambient A kan)).value :=
  SignatureFormedNativeCallReplay.observe_terminalMember _ _

/-- The actual terminal native erasure names the model's selected
row after every local cut with the same tuple on its entire image. -/
theorem RowFamily.implementation_named {Γ : Context.{m}} (change : Map Γ X) {native : Value Γ}
    (represented : (family.implementation full kan).At change native)
    (inputs : Inputs Y operation) (seen : ∀ {d} (point : Γ.At d), family.inputs (change.apply point) = inputs)
    (chosen : rows.Row operation) (rowAt : ∀ slot, rows.input chosen slot = inputs slot) :
    native.eraseCore = some ((SignatureInferredResultRealization.resultName kan (change.thenMap family.parameter)).read
      (rows.output chosen)) := by
  obtain ⟨formed, over, rfl, exactName⟩ := represented
  let localRead := SignatureLexical.member change (code kan X) formed.name over
  let expectedMap := (change.thenMap family.parameter).thenMap (nameMap (rows.output chosen))
  let expected := name kan expectedMap
  have readName : observeMember localRead = change.thenMap (observeMember (family.member full kan)) :=
    (observe_lift change (code kan X) formed.name over).trans
      (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap (code kan X)).value) exactName)
  have chosenNames : change.thenMap (observeMember (family.member full kan)) = observeMember expected := by
    have actual := family.result_along full change inputs seen chosen rowAt
    let chart : Map (Carrier) Russell.decoded.total :=
      (SignatureInferredResultRealization.pack (Carrier)).thenMap
        (Russell.classifyTotal (SignatureInferredResultRealization.ambient (Carrier) kan)).value
    have exactChart : change.thenMap ((family.result full).thenMap chart) = expectedMap.thenMap chart :=
      Map.equal_of_apply_eq fun point =>
        congrArg chart.apply (congrArg (fun (map : Map Γ (Carrier)) => map.apply point) actual)
    exact (congrArg change.thenMap (observe_name kan (family.result full))).trans
      (exactChart.trans (observe_name kan expectedMap).symm)
  have codeAt : change.thenMap (code kan X) = code kan Γ :=
    (SignatureFormedNativeCallReplay.terminal_code_along (SignatureInferredResultRealization.ambient (Carrier) kan) change).symm
  have same := namedMember_equal localRead.term.name localRead.atParameter expected.term.name expected.atParameter codeAt
    (readName.trans chosenNames)
  exact congrArg some same

/-- The represented terminal member is named directly at the row
chosen over the actual tuple by fullness. -/
theorem RowFamily.terminal {Γ : Context.{m}} (change : Map Γ X) {native : Value Γ}
    (represented : (family.implementation full kan).At change native)
    (inputs : Inputs Y operation) (admissible : (domains.context operation).Valid rows inputs)
    (seen : ∀ {d} (point : Γ.At d), family.inputs (change.apply point) = inputs) :
    ∃ chosen : rows.Row operation,
      (∀ slot, rows.input chosen slot = inputs slot) ∧
      native.eraseCore = some ((SignatureInferredResultRealization.resultName kan
        (change.thenMap family.parameter)).read (rows.output chosen)) := by
  obtain ⟨chosen, reads⟩ := (domains.argument_fibres_iff_rows C rows full operation inputs).mp admissible
  exact ⟨chosen, reads, family.implementation_named full kan change represented inputs seen chosen reads⟩

end FullRowSections

end

end NatCubical.Glue.Sections.SignatureNativeBoundaryApplications
