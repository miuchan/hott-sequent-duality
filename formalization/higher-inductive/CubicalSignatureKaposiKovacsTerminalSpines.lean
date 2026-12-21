import CubicalSignatureKaposiKovacsTerminalHistory
import CubicalSignatureMemberConversionReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsTerminalSpines

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature RawTerm ExternalTheory)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix baseProjection)
open SignatureKaposiKovacsScopedConstructorNames (lexicalSlot)
open SignatureKaposiKovacsTerminalHistory (carry genericValue install)
open SignatureKaposiKovacsTerminalFields (Leaf universeFamily universeFamily_restrict equivalence
  equivalence_forward_restrict Realization realize leafAt readTerminal readTerminal_replays)
open SignatureKaposiKovacsExternalAtlas (ArgumentRead Branch Choices ReadsChoice branchChart branchNames terminalAt readChoice
  readChoice_exact)
open SignatureKaposiKovacsDisplayedCodePathField (eraseCore_weaken_path)
open SignatureBoundUniverseReplay (namedCodeProof universeCode)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureExternalProducts (Argument)
open SignatureLargeApplication (Over weakenTerm decodedArgument decodedArgument_at externalArgument externalArgument_at
  codePathLine)

universe u m

noncomputable section

variable {host : Host.{u}} {current original : Scope.{u}}

/-- A native section keeps the formation of the original declaration
    and the current actual dependent argument map. -/
structure Section (Γ : Context.{u}) {base : Context.{u}} (formed : TypeForm base) where
  parameter : Map Γ base
  term : Term Γ formed.formed.total
  over : Over formed.formed.projection parameter term

namespace Section

variable {Γ Δ base : Context.{u}} {formed : TypeForm base}

def value (fn : Section Γ formed) : Value Γ :=
  .bound ⟨base, formed, fn.parameter⟩ fn.term fn.over

def weaken (fn : Section Γ formed) (change : Map Δ Γ) : Section Δ formed :=
  ⟨change.thenMap fn.parameter, weakenTerm change fn.term, fun point => fn.over (change.apply point)⟩

theorem weaken_value (fn : Section Γ formed) (change : Map Δ Γ) : (fn.weaken change).value = fn.value.weaken change := rfl

def fresh (formed : TypeForm original.total) : Section (original.bind formed).total formed :=
  let type := TypeAt.here formed
  ⟨type.atCurrent.projection.thenMap type.parameters, Value.boundTerm type, Value.boundTerm_over type⟩

theorem fresh_value (formed : TypeForm original.total) : (fresh formed).value = genericValue original formed := rfl

def carryAlong : ∀ {start : Scope.{u}} {written : RawSignature} (fields : Fields host start written),
    Section start.total formed → Section fields.finish.total formed
  | _, _, .empty _, sectionValue => sectionValue
  | _, _, .extend chosen _ tail, sectionValue => carryAlong tail (sectionValue.weaken (baseProjection chosen))

theorem carryAlong_value {start : Scope.{u}} {written : RawSignature} (fields : Fields host start written)
    (sectionValue : Section start.total formed) : (carryAlong fields sectionValue).value = carry fields sectionValue.value := by
  induction fields with
  | empty => rfl
  | extend formation checked tail ih => exact ih (sectionValue.weaken (baseProjection formation))

theorem carryAlong_parameter {start : Scope.{u}} {written : RawSignature} (fields : Fields host start written)
    (sectionValue : Section start.total formed) :
    (carryAlong fields sectionValue).parameter = (basePrefix fields).thenMap sectionValue.parameter := by
  induction fields with
  | empty => rfl
  | extend formation checked tail ih => exact ih (sectionValue.weaken (baseProjection formation))

end Section

/-- The cursor is the actual successful lexical reading of the
    written application built so far. -/
structure Cursor (host : Host.{u}) (current : Scope.{u}) {base : Context.{u}} (formed : TypeForm base) (source : RawTerm) where
  sectionValue : Section current.total formed
  read : RawTerm.elaborate host current source = some sectionValue.value

section HistoricalField

variable {written : RawSignature}

def installedSection : ∀ {original : Scope.{u}} {written : RawSignature} (fields : Fields host original written),
    (position : Fin written.length) → Section fields.finish.total (fields.locate position).formation
  | _, _, .empty _, position => Fin.elim0 position
  | _, _ :: _, .extend formed _ tail, position =>
    Fin.cases (Section.carryAlong tail (Section.fresh formed)) (fun next => installedSection tail next) position

theorem installedSection_value (fields : Fields host original written) (position : Fin written.length) :
    (installedSection fields position).value = (install fields position).value := by
  induction fields with
  | empty => exact Fin.elim0 position
  | extend formed checked tail ih =>
    cases position using Fin.cases with
    | zero => exact Section.carryAlong_value tail (Section.fresh formed)
    | succ next => exact ih next

theorem installedSection_parameter (fields : Fields host original written) (position : Fin written.length) :
    (installedSection fields position).parameter = (install fields position).projection.thenMap
      (baseProjection (fields.locate position).formation) := by
  induction fields with
  | empty => exact Fin.elim0 position
  | extend formed checked tail ih =>
    cases position using Fin.cases with
    | zero => exact Section.carryAlong_parameter tail (Section.fresh formed)
    | succ next => exact ih next

def installedCursor (fields : Fields host original written) (position : Fin written.length) :
    Cursor host fields.finish (fields.locate position).formation (.variable (lexicalSlot position)) :=
  ⟨installedSection fields position, ((install fields position).reads (host := host)).trans
    (congrArg some (installedSection_value fields position).symm)⟩

private def baseChart : ∀ {original : Scope.{u}} {written : RawSignature} (fields : Fields host original written),
    Map fields.finish.base original.base
  | _, _, .empty scope => Map.identityMap scope.base
  | _, _, .extend _ _ tail => baseChart tail

private theorem baseChart_parameter (fields : Fields host original written) :
    (basePrefix fields).thenMap original.parameters = fields.finish.parameters.thenMap (baseChart fields) := by
  induction fields with
  | empty => rfl
  | extend formed checked tail ih => exact ih

/-- Native declaration binding preserves the external zone. The
    apparent type change only tracks the original ordinal. -/
def installedExternalChart : ∀ {original : Scope.{u}} {written : RawSignature} (fields : Fields host original written)
    (position : Fin written.length), Map fields.finish.base (fields.locate position).scope.base
  | _, _, .empty _, position => Fin.elim0 position
  | _, _ :: _, .extend _ _ tail, position => Fin.cases (baseChart tail) (fun next => installedExternalChart tail next) position

theorem installedExternalChart_parameter (fields : Fields host original written) (position : Fin written.length) :
    (installedSection fields position).parameter.thenMap (fields.locate position).scope.parameters =
      fields.finish.parameters.thenMap (installedExternalChart fields position) := by
  induction fields with
  | empty => exact Fin.elim0 position
  | extend formed checked tail ih =>
    cases position using Fin.cases with
    | zero =>
      change (Section.carryAlong tail (Section.fresh formed)).parameter.thenMap _ = _
      rw [Section.carryAlong_parameter]
      exact baseChart_parameter tail
    | succ next => exact ih next

end HistoricalField

section Cuts

open SignatureLargeFormations (Formed)

private def applySection {Γ A : Context.{u}} {domain : Fibrant.{u + 1,u} A}
    (parameter : Map Γ A) (body : TypeForm domain.family.total)
    (fn : Term Γ (Formed.product domain body.formed).total) (over : Over (Formed.product domain body.formed).projection parameter fn)
    (argument : Term Γ domain.family.total) (atArgument : Over domain.family.projection parameter argument) : Section Γ body :=
  ⟨argument.name, SignatureLargeApplication.apply parameter body.formed fn over argument atArgument,
    SignatureLargeApplication.apply_at parameter body.formed fn over argument atArgument⟩

variable {A : Context.{u}} {head argument : RawTerm}

section Positive

variable {domain : Term A russellUniverse.{u}} {body : TypeForm (Russell.decodeFibrant domain.name).family.total}
  (cursor : Cursor host current (.inductiveProduct domain body) head)

set_option hygiene false in
local notation "Function" => cursor.sectionValue

/-- A positive cut preserves its actual native operand, its erased
    member and the exact independently checked domain conversion. -/
structure PositiveInput (argument : RawTerm) where
  value : Value current.total
  lexical : RawTerm.elaborate host current argument = some value
  code : Map current.total russellUniverse.{u}
  member : MemberAt code
  erased : value.eraseCore = some (.member code member)
  checked : MemberAt ((Function).parameter.thenMap domain.name)
  converted : host.identity.member member = some checked

namespace PositiveInput

variable {cursor} (input : PositiveInput cursor argument)

def argumentAt : Term current.total (Russell.decodeFibrant domain.name).family.total :=
  decodedArgument (Function).parameter domain input.checked

theorem argumentAt_over : Over (Russell.decodeFibrant domain.name).family.projection (Function).parameter input.argumentAt :=
  decodedArgument_at (Function).parameter domain input.checked

def result : Section current.total body :=
  applySection (Function).parameter body (Function).term (Function).over input.argumentAt input.argumentAt_over

def next : Cursor host current body (.positiveApply head argument) :=
  ⟨input.result, (RawTerm.positive_apply_iff host current head argument _).mpr
    ⟨(Function).value, input.value, cursor.read, input.lexical,
      (Value.positiveApply_product_iff host.identity (Function).parameter domain body (Function).term (Function).over _ _).mpr
        ⟨input.code, input.member, input.checked, input.erased, input.converted, rfl⟩⟩⟩

end PositiveInput

/-- Invert the original native evaluator, including the actual
    positive conversion and the result at the argument map. -/
theorem invert_positive {result : Value current.total}
    (accepted : RawTerm.elaborate host current (.positiveApply head argument) = some result) :
    ∃ input : PositiveInput cursor argument, input.next.sectionValue.value = result := by
  obtain ⟨fn, value, headRead, argumentRead, cut⟩ := (RawTerm.positive_apply_iff host current head argument _).mp accepted
  have exactFn := Option.some.inj (headRead.symm.trans cursor.read)
  subst fn
  obtain ⟨code, member, checked, erased, converted, output⟩ :=
    (Value.positiveApply_product_iff host.identity (Function).parameter domain body (Function).term (Function).over _ _).mp cut
  exact ⟨⟨value, argumentRead, code, member, erased, checked, converted⟩, output.symm⟩

end Positive

section External

variable {domain : Fibrant.{u + 1,u} A} {body : TypeForm domain.family.total}
  (cursor : Cursor host current (.externalProduct domain body) head) {token : Nat}

set_option hygiene false in
local notation "Function" => cursor.sectionValue

/-- An external cut keeps the actual token read in the external zone
    and the check at the pulled combined-context domain. -/
structure ExternalInput (token : Nat) where
  external : Fibrant.{u + 1,u} current.base
  argument : Argument external
  lexical : host.external.term current.base token = some ⟨external, argument⟩
  aligns : external.reindex current.parameters = domain.reindex (Function).parameter

namespace ExternalInput

variable {cursor} (input : ExternalInput cursor token)

def checked : Argument (domain.reindex (Function).parameter) :=
  input.aligns ▸ ExternalTheory.pullArgument current.parameters input.argument

def argumentAt : Term current.total domain.family.total :=
  externalArgument (Function).parameter domain input.checked

theorem argumentAt_over : Over domain.family.projection (Function).parameter input.argumentAt :=
  externalArgument_at (Function).parameter domain input.checked

def result : Section current.total body :=
  applySection (Function).parameter body (Function).term (Function).over input.argumentAt input.argumentAt_over

def next : Cursor host current body (.externalApply head token) :=
  ⟨input.result, Option.bind_eq_some_iff.mpr ⟨(Function).value, cursor.read,
    (host.largeApply_iff current (Function).parameter domain body (Function).term (Function).over token _).mpr
      ⟨input.external, input.argument, input.aligns, input.lexical, rfl⟩⟩⟩

end ExternalInput

theorem invert_external {result : Value current.total}
    (accepted : RawTerm.elaborate host current (.externalApply head token) = some result) :
    ∃ input : ExternalInput cursor token, input.next.sectionValue.value = result := by
  obtain ⟨fn, headRead, cut⟩ := Option.bind_eq_some_iff.mp accepted
  have exactFn := Option.some.inj (headRead.symm.trans cursor.read)
  subst fn
  obtain ⟨external, argument, aligns, lexical, output⟩ :=
    (host.largeApply_iff current (Function).parameter domain body (Function).term (Function).over _ _).mp cut
  exact ⟨⟨external, argument, lexical, aligns⟩, output.symm⟩

end External

end Cuts

section ExternalCharts

variable {frame : Scope.{u}} {domain : Fibrant.{u + 1,u} frame.base} {body : TypeForm (frame.underExternal domain).total}
  {head : RawTerm} {token : Nat}
  {cursor : Cursor host current (.externalProduct (domain.reindex frame.parameters) body) head}

private theorem argument_cast_payload {Γ : Context.{u}} {first next : Fibrant.{u + 1,u} Γ} (same : first = next)
    (argument : Argument first) {d : Nat} (point : Γ.At d) :
    HEq ((show Argument next from same ▸ argument).term.name.apply point).2 (argument.term.name.apply point).2 := by
  cases same
  rfl

private theorem payload_of_eq {X : Context.{u}} {domain : Fibrant.{u + 1,u} X} {d : Nat}
    {first next : domain.family.total.At d} (same : first = next) : HEq first.2 next.2 := by
  cases same
  rfl

private theorem argument_projects (chart : Map current.base frame.base)
    (square : cursor.sectionValue.parameter.thenMap frame.parameters = current.parameters.thenMap chart)
    (argument : Argument (domain.reindex chart))
    (same : (domain.reindex chart).reindex current.parameters =
      (domain.reindex frame.parameters).reindex cursor.sectionValue.parameter) :
    let checked := show Argument ((domain.reindex frame.parameters).reindex cursor.sectionValue.parameter) from
      same ▸ ExternalTheory.pullArgument current.parameters argument
    (externalArgument cursor.sectionValue.parameter (domain.reindex frame.parameters) checked).name.thenMap
        (frame.underExternal domain).parameters =
      current.parameters.thenMap (argument.term.name.thenMap (domain.family.reindexFamilyMap chart).value) := by
  intro checked
  let pulled := ExternalTheory.pullArgument current.parameters argument
  apply Map.equal_of_apply_eq
  intro d point
  have base : frame.parameters.apply (cursor.sectionValue.parameter.apply (checked.term.name.apply point).1) =
      chart.apply (argument.term.name.apply (current.parameters.apply point)).1 :=
    (congrArg (fun p => frame.parameters.apply (cursor.sectionValue.parameter.apply p)) (checked.over point)).trans
      ((congrArg (fun map => map.apply point) square).trans (congrArg chart.apply (argument.over (current.parameters.apply point))).symm)
  have payload := payload_of_eq (congrArg (fun map => map.apply point) (ExternalTheory.pulledArgument_over current.parameters argument))
  exact Sigma.ext base ((argument_cast_payload same pulled point).trans payload)

private theorem argument_from_common_read (chart : Map current.base frame.base) (input : ExternalInput cursor token)
    (argument : Argument (domain.reindex chart))
    (read : host.external.term current.base token = some ⟨domain.reindex chart, argument⟩)
    (square : cursor.sectionValue.parameter.thenMap frame.parameters = current.parameters.thenMap chart) :
    input.argumentAt.name.thenMap (frame.underExternal domain).parameters =
      current.parameters.thenMap (argument.term.name.thenMap (domain.family.reindexFamilyMap chart).value) := by
  rcases input with ⟨external, value, checked, aligns⟩
  have both := Option.some.inj (checked.symm.trans read)
  injection both with sameType sameValue
  subst external
  cases sameValue
  exact argument_projects (cursor := cursor) chart square argument aligns

/-- The actual argument of an accepted native external cut projects
    to the exact host-named branch whenever its base check agrees. -/
theorem ExternalInput.branch_parameter (chart : Map current.base frame.base) (input : ExternalInput cursor token)
    (square : cursor.sectionValue.parameter.thenMap frame.parameters = current.parameters.thenMap chart)
    (branch : Branch.{u,m} host chart domain)
    (named : (branchNames host chart domain).denotes token branch) :
    input.argumentAt.name.thenMap (frame.underExternal domain).parameters =
      current.parameters.thenMap (branchChart host chart domain branch) := by
  obtain ⟨argument, read, names⟩ := named
  have native : host.external.term current.base token = some ⟨domain.reindex chart, argument⟩ := by
    cases read with
    | checked candidate found fits =>
      cases fits
      exact found
  exact (argument_from_common_read chart input argument native square).trans
    (congrArg (fun name => current.parameters.thenMap (name.thenMap (domain.family.reindexFamilyMap chart).value)) names)

end ExternalCharts

section Spine

set_option genSizeOf false in
/-- The written arguments consume exactly the products of the checked
    original formation. Every sequence may interleave the two products. -/
inductive Spine (host : Host.{u}) : ∀ {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total},
    Recipe host frame written formed → Type (u + 2) where
  | sort {frame : Scope.{u}} : Spine host (.universeType frame)
  | member {frame source code} {read : RawTerm.code host frame source = some code} : Spine host (.decoded read)
  | identity {frame first last left right} {leftRead : RawTerm.code host frame first = some left}
      {rightRead : RawTerm.code host frame last = some right} : Spine host (.identity leftRead rightRead)
  | positive {frame source written code formed} {read : RawTerm.code host frame source = some code}
      {tail : Recipe host (frame.decoded code) written formed} (argument : RawTerm) (rest : Spine host tail) :
      Spine host (.positive read tail)
  | external {frame : Scope.{u}} {token written domain formed} {read : host.external.type frame.base token = some domain}
      {tail : Recipe host (frame.underExternal domain) written formed} (argument : Nat) (rest : Spine host tail) :
      Spine host (.external read tail)

structure Terminal (host : Host.{u}) where
  frame : Scope.{u}
  written : RawType
  formed : TypeForm frame.total
  kind : Leaf host frame written formed

namespace Spine

def apply : ∀ {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}
    {recipe : Recipe host frame written formed}, Spine host recipe → RawTerm → RawTerm
  | _, _, _, _, .sort, head => head
  | _, _, _, _, .member, head => head
  | _, _, _, _, .identity, head => head
  | _, _, _, _, .positive input rest, head => apply rest (.positiveApply head input)
  | _, _, _, _, .external input rest, head => apply rest (.externalApply head input)

def terminal : ∀ {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}
    {recipe : Recipe host frame written formed}, Spine host recipe → Terminal host
  | frame, _, _, _, .sort => ⟨frame, _, _, .sort⟩
  | frame, _, _, _, .member (read := checked) => ⟨frame, _, _, .member checked⟩
  | frame, _, _, _, .identity (leftRead := left) (rightRead := right) => ⟨frame, _, _, .codeIdentity left right⟩
  | _, _, _, _, .positive _ rest => terminal rest
  | _, _, _, _, .external _ rest => terminal rest

def externalTape : ∀ {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}
    {recipe : Recipe host frame written formed}, Spine host recipe → List Nat
  | _, _, _, _, .sort => []
  | _, _, _, _, .member => []
  | _, _, _, _, .identity => []
  | _, _, _, _, .positive _ rest => externalTape rest
  | _, _, _, _, .external token rest => token :: externalTape rest

variable {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}
  {recipe : Recipe host frame written formed} (spine : Spine host recipe) {B : Context.{u}}

/-- The checked terminal is independent of how the external chart is
    presented. A successful tape selects this same native leaf. -/
theorem terminal_choice (chart : Map B frame.base) (choice : Choices.{u,m} recipe chart) :
    spine.terminal =
      ⟨(terminalAt recipe chart choice).scope, (terminalAt recipe chart choice).written,
        (terminalAt recipe chart choice).type, leafAt recipe chart choice⟩ := by
  induction spine with
  | sort | member | identity => rfl
  | positive input rest ih => exact ih chart choice
  | external input rest ih =>
    obtain ⟨branch, chosen⟩ := choice
    exact ih (branchChart host chart _ branch) chosen

theorem terminal_tape (chart : Map B frame.base) {choice : Choices.{u,m} recipe chart}
    (read : readChoice.{u,m} recipe chart spine.externalTape = some choice) :
    let actual := terminalAt recipe chart choice
    readTerminal recipe chart spine.externalTape = some ⟨choice, read, leafAt recipe chart choice⟩ ∧
      spine.terminal = ⟨actual.scope, actual.written, actual.type, leafAt recipe chart choice⟩ :=
  ⟨readTerminal_replays recipe chart read, spine.terminal_choice chart choice⟩

/-- Successful lexical elaboration of a complete application entails
    an actual reading of the first function in that application. -/
theorem head_available {source : RawTerm}
    {result : Value current.total} (accepted : RawTerm.elaborate host current (spine.apply source) = some result) :
    ∃ head : Value current.total, RawTerm.elaborate host current source = some head := by
  induction spine generalizing source with
  | sort | member | identity => exact ⟨result, accepted⟩
  | positive input rest ih =>
    obtain ⟨value, read⟩ := ih accepted
    obtain ⟨head, _, native, _, _⟩ := (RawTerm.positive_apply_iff host current source input value).mp read
    exact ⟨head, native⟩
  | external input rest ih =>
    obtain ⟨value, read⟩ := ih accepted
    have native : (RawTerm.elaborate host current source).bind (fun fn => host.largeApply current fn input) = some value := read
    obtain ⟨head, found, _⟩ := Option.bind_eq_some_iff.mp native
    exact ⟨head, found⟩

end Spine

set_option genSizeOf false in
/-- The original accepted application produces a certificate for
    every actual cut, retaining its operand and selected conversion. -/
inductive Applied (host : Host.{u}) (current : Scope.{u}) :
    ∀ {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total} {recipe : Recipe host frame written formed},
      Spine host recipe → {source : RawTerm} → Cursor host current formed source → Type (u + 2) where
  | sort {frame : Scope.{u}} {source : RawTerm} (cursor : Cursor host current (.universeType (Γ := frame.total)) source) :
      Applied host current (.sort (frame := frame)) cursor
  | member {frame token code} {read : RawTerm.code host frame token = some code} {source}
      (cursor : Cursor host current (.decoded code) source) : Applied host current (.member (read := read)) cursor
  | identity {frame first last left right} {leftRead : RawTerm.code host frame first = some left}
      {rightRead : RawTerm.code host frame last = some right} {source}
      (cursor : Cursor host current (.codeIdentity left right) source) :
      Applied host current (.identity (leftRead := leftRead) (rightRead := rightRead)) cursor
  | positive {frame token written code formed} {read : RawTerm.code host frame token = some code}
      {tail : Recipe host (frame.decoded code) written formed} {rest : Spine host tail}
      {source argument} {cursor : Cursor host current (.inductiveProduct code formed) source}
      (input : PositiveInput cursor argument) (checked : Applied host current rest input.next) :
      Applied host current (.positive (read := read) argument rest) cursor
  | external {frame : Scope.{u}} {token written domain formed} {read : host.external.type frame.base token = some domain}
      {tail : Recipe host (frame.underExternal domain) written formed} {rest : Spine host tail}
      {source argument} {cursor : Cursor host current (.externalProduct (domain.reindex frame.parameters) formed) source}
      (input : ExternalInput cursor argument) (checked : Applied host current rest input.next) :
      Applied host current (.external (read := read) argument rest) cursor

namespace Applied

def finish : ∀ {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}
    {recipe : Recipe host frame written formed} {spine : Spine host recipe} {source : RawTerm}
    {cursor : Cursor host current formed source}, Applied host current spine cursor →
      Cursor host current spine.terminal.formed (spine.apply source)
  | _, _, _, _, _, _, _, .sort cursor => cursor
  | _, _, _, _, _, _, _, .member cursor => cursor
  | _, _, _, _, _, _, _, .identity cursor => cursor
  | _, _, _, _, _, _, _, .positive (rest := tail) _ next => @finish _ _ _ _ tail _ _ next
  | _, _, _, _, _, _, _, .external (rest := tail) _ next => @finish _ _ _ _ tail _ _ next

variable {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total} {recipe : Recipe host frame written formed}
  (spine : Spine host recipe) {source : RawTerm} (cursor : Cursor host current formed source)

/-- The typed application certificate is extracted from the actual
    checker result, without an independently supplied successful cut. -/
theorem of_accepted {result : Value current.total}
    (accepted : RawTerm.elaborate host current (spine.apply source) = some result) :
    ∃ certificate : Applied host current spine cursor, certificate.finish.sectionValue.value = result := by
  induction spine generalizing source with
  | sort => exact ⟨.sort cursor, Option.some.inj (cursor.read.symm.trans accepted)⟩
  | member => exact ⟨.member cursor, Option.some.inj (cursor.read.symm.trans accepted)⟩
  | identity => exact ⟨.identity cursor, Option.some.inj (cursor.read.symm.trans accepted)⟩
  | positive input rest ih =>
    obtain ⟨_, found⟩ := rest.head_available accepted
    obtain ⟨cut, _⟩ := invert_positive cursor found
    obtain ⟨tail, exactResult⟩ := ih cut.next accepted
    exact ⟨.positive cut tail, exactResult⟩
  | external input rest ih =>
    obtain ⟨_, found⟩ := rest.head_available accepted
    obtain ⟨cut, _⟩ := invert_external cursor found
    obtain ⟨tail, exactResult⟩ := ih cut.next accepted
    exact ⟨.external cut tail, exactResult⟩

theorem accepted_iff {result : Value current.total} :
    RawTerm.elaborate host current (spine.apply source) = some result ↔
      ∃ certificate : Applied host current spine cursor, certificate.finish.sectionValue.value = result :=
  ⟨of_accepted spine cursor, fun ⟨certificate, same⟩ => certificate.finish.read.trans (congrArg some same)⟩

/-- A compatible external tape carries the exact exterior map of the
    applied terminal, while positive cuts change only the internal
    signature parameters. The two terminal scopes agree by `terminal_choice`. -/
theorem terminal_parameter (certificate : Applied host current spine cursor)
    (chart : Map current.base frame.base)
    (square : cursor.sectionValue.parameter.thenMap frame.parameters = current.parameters.thenMap chart)
    {choice : Choices.{u,m} recipe chart} (named : ReadsChoice recipe chart spine.externalTape choice) :
    HEq (certificate.finish.sectionValue.parameter.thenMap spine.terminal.frame.parameters)
      (current.parameters.thenMap (terminalAt recipe chart choice).chart) := by
  induction certificate with
  | sort | member | identity => exact heq_of_eq square
  | @positive frame token written code formed read tail rest source argument cursor input checked ih =>
    have nextSquare : input.next.sectionValue.parameter.thenMap (frame.decoded code).parameters =
        current.parameters.thenMap chart := by
      apply Eq.trans _ square
      exact Map.equal_of_apply_eq fun point => congrArg frame.parameters.apply (input.argumentAt_over point)
    exact ih chart nextSquare named
  | @external frame token written domain formed read tail rest source argument cursor input checked ih =>
    obtain ⟨branch, chosen⟩ := choice
    have holds : (branchNames host chart domain).denotes argument branch ∧
        ReadsChoice tail (branchChart host chart domain branch) rest.externalTape chosen := named
    exact ih (branchChart host chart domain branch) (input.branch_parameter chart square branch holds.1) holds.2

theorem terminal_parameter_of_tape (certificate : Applied host current spine cursor)
    (chart : Map current.base frame.base)
    (square : cursor.sectionValue.parameter.thenMap frame.parameters = current.parameters.thenMap chart)
    {choice : Choices.{u,m} recipe chart} (selected : readChoice.{u,m} recipe chart spine.externalTape = some choice) :
    HEq (certificate.finish.sectionValue.parameter.thenMap spine.terminal.frame.parameters)
      (current.parameters.thenMap (terminalAt recipe chart choice).chart) :=
  terminal_parameter spine cursor certificate chart square ((readChoice_exact recipe chart _ _).mp selected)

end Applied

end Spine

section TerminalReadback

variable {Γ Δ A : Context.{u}} {head : RawTerm}

namespace Section

def codeLine (first last : Term A russellUniverse.{u}) (sectionValue : Section Γ (.codeIdentity first last)) :
    NamedLine Γ russellUniverse.{u} :=
  codePathLine sectionValue.parameter ⟨first.name, last.name⟩ sectionValue.term sectionValue.over

theorem codeLine_endpoint (first last : Term A russellUniverse.{u})
    (sectionValue : Section Γ (.codeIdentity first last)) (side : Bool) :
    (sectionValue.codeLine first last).endpoint side = sectionValue.parameter.thenMap (if side then last.name else first.name) := by
  cases side <;> rfl

/-- Weakening the actual terminal result retains a proof of the whole
    substituted line, including endpoints under arbitrary context maps. -/
theorem codeLine_weaken (first last : Term A russellUniverse.{u}) (sectionValue : Section Γ (.codeIdentity first last))
    (change : Map Δ Γ) :
    let moved := (sectionValue.codeLine first last).substitute change
    (sectionValue.value.weaken change).eraseCore = some (.codePath moved.codeIdentity (namedCodeProof moved)) :=
  eraseCore_weaken_path change sectionValue.value (sectionValue.codeLine first last) rfl

theorem codeLine_endpoint_conversion {target : SignatureSurface.Host.{u}}
    (converts : ConversionReplay host.identity target) (first last : Term A russellUniverse.{u})
    (sectionValue : Section Γ (.codeIdentity first last)) (change : Map Δ Γ) (side : Bool)
    {expected : Map Γ russellUniverse.{u}}
    (checked : host.identity.converts ((sectionValue.codeLine first last).endpoint side) expected) :
    target.converts (((sectionValue.codeLine first last).substitute change).endpoint side) (change.thenMap expected) :=
  converts change rfl rfl checked

theorem codeLine_transport (first last : Term A russellUniverse.{u}) (sectionValue : Section Γ (.codeIdentity first last))
    (change : Map Δ Γ) :
    let line := sectionValue.codeLine first last
    (equivalence (line.substitute change)).forward.value.thenMap (SignatureLexical.decodedMap change (line.endpoint true)).value =
      (SignatureLexical.decodedMap change (line.endpoint false)).value.thenMap (equivalence line).forward.value :=
  equivalence_forward_restrict (sectionValue.codeLine first last) change

end Section

namespace Cursor

theorem universe_reads (cursor : Cursor host current (.universeType (Γ := A)) head) :
    RawTerm.code host current head = some (universeCode cursor.sectionValue.term) :=
  Option.bind_eq_some_iff.mpr ⟨cursor.sectionValue.value, cursor.read, rfl⟩

theorem codeIdentity_reads (first last : Term A russellUniverse.{u})
    (cursor : Cursor host current (.codeIdentity first last) head) :
    let line := cursor.sectionValue.codeLine first last
    (RawTerm.elaborate host current head).bind Value.eraseCore = some (.codePath line.codeIdentity (namedCodeProof line)) :=
  Option.bind_eq_some_iff.mpr ⟨cursor.sectionValue.value, cursor.read, rfl⟩

end Cursor

variable {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}

def terminalCore (leaf : Leaf host frame written formed) (sectionValue : Section Γ formed) : Synthesized Γ :=
  match leaf with
  | .sort => .code (universeCode sectionValue.term)
  | .member (code := code) _ => .member (sectionValue.parameter.thenMap code.name)
      (SignatureLexical.member sectionValue.parameter code.name sectionValue.term.name sectionValue.over)
  | .codeIdentity (left := first) (right := last) _ _ =>
    let line := sectionValue.codeLine first last
    .codePath line.codeIdentity (namedCodeProof line)

theorem terminalCore_exact (leaf : Leaf host frame written formed) (sectionValue : Section Γ formed) :
    sectionValue.value.eraseCore = some (terminalCore leaf sectionValue) := by
  cases leaf <;> rfl

namespace Applied

variable {recipe : Recipe host frame written formed} {spine : Spine host recipe}
  {cursor : Cursor host current formed head} (accepted : Applied host current spine cursor)

abbrev core := terminalCore spine.terminal.kind accepted.finish.sectionValue

theorem core_reads : (RawTerm.elaborate host current (spine.apply head)).bind Value.eraseCore = some accepted.core :=
  Option.bind_eq_some_iff.mpr ⟨accepted.finish.sectionValue.value, accepted.finish.read,
    terminalCore_exact spine.terminal.kind accepted.finish.sectionValue⟩

def realization : Realization accepted.core := realize accepted.core

end Applied

end TerminalReadback

section AcceptedHistory

open SignatureKaposiKovacsDisplayedLocalCodes (Locals)
open SignatureKaposiKovacsDisplayedCompilationTrace (State)
open SignatureKaposiKovacsTerminalHistory (AcceptedSuffix)

variable {Δ : Context.{u}} {over : Map Δ original.total} {locals : Locals host over}
  {written : RawSignature}

/-- Run the actual final variable of an accepted native field history.
    The cursor still carries that field's original checked formation. -/
theorem installed_application (fields : Fields host original written) (position : Fin written.length)
    {recipe : Recipe host (fields.locate position).scope written[position.val] (fields.locate position).formation}
    (spine : Spine host recipe) {value : Value fields.finish.total}
    (checked : RawTerm.elaborate host fields.finish (spine.apply (.variable (lexicalSlot position))) = some value) :
    ∃ applied : Applied host fields.finish spine (installedCursor fields position),
      applied.finish.sectionValue.value = value ∧ value.eraseCore = some applied.core := by
  obtain ⟨applied, exactValue⟩ := Applied.of_accepted spine (installedCursor fields position) checked
  exact ⟨applied, exactValue, exactValue ▸ terminalCore_exact spine.terminal.kind applied.finish.sectionValue⟩

/-- The exact external chart starts at the historical field's suffix
    projection. There is no supplied alignment of initial parameters. -/
theorem installed_terminal_parameter (fields : Fields host original written) (position : Fin written.length)
    {recipe : Recipe host (fields.locate position).scope written[position.val] (fields.locate position).formation}
    (spine : Spine host recipe) (applied : Applied host fields.finish spine (installedCursor fields position))
    {chosen : Choices.{u,m} recipe (installedExternalChart fields position)}
    (read : readChoice.{u,m} recipe (installedExternalChart fields position) spine.externalTape = some chosen) :
    HEq (applied.finish.sectionValue.parameter.thenMap spine.terminal.frame.parameters)
      (fields.finish.parameters.thenMap (terminalAt recipe (installedExternalChart fields position) chosen).chart) :=
  Applied.terminal_parameter_of_tape spine (installedCursor fields position) applied (installedExternalChart fields position)
    (installedExternalChart_parameter fields position) read

def suffixCursor {start next : State locals} (suffix : AcceptedSuffix start next written) (position : Fin written.length) :
    Cursor host next.fields.finish (suffix.fields.locate position).formation (.variable (lexicalSlot position)) :=
  suffix.finish ▸ installedCursor suffix.fields position

/-- An accepted displayed suffix provides the actual native function
    inside its returned state. The complete written application has
    the semantic field determined by its checked terminal. -/
theorem suffix_application {start next : State locals} (suffix : AcceptedSuffix start next written)
    (position : Fin written.length)
    {recipe : Recipe host (suffix.fields.locate position).scope written[position.val] (suffix.fields.locate position).formation}
    (spine : Spine host recipe) {value : Value next.fields.finish.total}
    (checked : RawTerm.elaborate host next.fields.finish (spine.apply (.variable (lexicalSlot position))) = some value) :
    ∃ applied : Applied host next.fields.finish spine (suffixCursor suffix position),
      applied.finish.sectionValue.value = value ∧ value.eraseCore = some applied.core ∧ Nonempty (Realization applied.core) := by
  obtain ⟨applied, exactValue⟩ := Applied.of_accepted spine (suffixCursor suffix position) checked
  exact ⟨applied, exactValue, exactValue ▸ terminalCore_exact spine.terminal.kind applied.finish.sectionValue, ⟨applied.realization⟩⟩

end AcceptedHistory

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsTerminalSpines
