import CubicalSignatureSymbolicClosures
import CubicalSignatureKaposiKovacsDisplayedGeneralCodeMotive

namespace NatCubical.Glue.Sections.SignatureSymbolicProjectionApplications

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open SignatureLargeFormations (Formed)
open SignatureCompleteSignature (Locals fullHost)
open SignatureLargeApplication (Over)
open SignatureIntrinsicBoundaries (Symbolic Local Extension Compiles Realizes Related)
open SignatureLexicalBoundaryLowering (HeadNames Denotes)
open SignatureSymbolicClosures
  (Template Closure Assignment cut_variable Captures ExternalSection Dispatches Openings visible withClosures)
open SignatureConstructorApplications (UnarySection)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (member_universe_chart transported_member_read)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)
open DeclarativeRaw.Named (Names)
open HeadResolution

universe m u

noncomputable section

section Native

variable {X Γ : Context.{u}} (domain : Fibrant.{u+1,u} X)
  (codomain : Term domain.family.total russellUniverse.{u}) (body : MemberAt codomain.name) (parameter : Map Γ X)

private def abstractMember :
    Term Γ (Formed.product domain (TypeForm.decoded codomain).formed).total :=
  Term.named (parameter.thenMap (DependentProduct.abstract (a := domain.family.projection)
    (b := (Russell.decodeFibrant codomain.name).family.projection) body.term.name body.atParameter))

private theorem abstract_member_over :
    Over (Formed.product domain (TypeForm.decoded codomain).formed).projection parameter
      (abstractMember domain codomain body parameter) := fun _ => rfl

private theorem abstract_member_name
    (argument : Term Γ domain.family.total) (over : Over domain.family.projection parameter argument) :
    (SignatureLargeApplication.apply parameter (TypeForm.decoded codomain).formed
      (abstractMember domain codomain body parameter) (abstract_member_over domain codomain body parameter) argument over).name =
        argument.name.thenMap body.term.name := by
  apply Map.equal_of_apply_eq
  intro d entry
  rfl

private theorem abstract_member_erases
    (argument : Term Γ domain.family.total) (over : Over domain.family.projection parameter argument) :
    (Value.applyAt parameter (.decoded codomain) (abstractMember domain codomain body parameter)
      (abstract_member_over domain codomain body parameter) argument over).eraseCore =
      some (.member (argument.name.thenMap codomain.name)
        (SignatureLexical.member argument.name codomain.name (argument.name.thenMap body.term.name)
          (fun point => body.atParameter (argument.name.apply point)))) := by
  let function := abstractMember domain codomain body parameter
  let applied := SignatureLargeApplication.apply parameter (TypeForm.decoded codomain).formed function
    (abstract_member_over domain codomain body parameter) argument over
  let projected (name : Map Γ (Russell.decodeFibrant codomain.name).family.total)
      (fits : ∀ {d : Nat} (point : Γ.At d), (name.apply point).1 = argument.name.apply point) :=
    SignatureLexical.member argument.name codomain.name name fits
  have change (name first : Map Γ (Russell.decodeFibrant codomain.name).family.total) (same : name = first)
      (fits : ∀ {d : Nat} (point : Γ.At d), (name.apply point).1 = argument.name.apply point)
      (also : ∀ {d : Nat} (point : Γ.At d), (first.apply point).1 = argument.name.apply point) :
      projected name fits = projected first also := by
    subst first
    rfl
  have appliedAt : Over (TypeForm.decoded codomain).formed.projection argument.name applied :=
    fun point => SignatureLargeApplication.apply_at parameter (TypeForm.decoded codomain).formed function
      (abstract_member_over domain codomain body parameter) argument over point
  change some (Synthesized.member (argument.name.thenMap codomain.name) (projected applied.name appliedAt)) = _
  have name := abstract_member_name domain codomain body parameter argument over
  exact congrArg (fun val : MemberAt (argument.name.thenMap codomain.name) =>
    some (Synthesized.member (argument.name.thenMap codomain.name) val))
    (change applied.name (argument.name.thenMap body.term.name) name appliedAt
      (fun point => body.atParameter (argument.name.apply point)))

variable (code : Term X russellUniverse.{u})

private abbrev shiftedCode := Term.named (domain.family.projection.thenMap code.name)

private def diagonal : MemberAt (shiftedCode (Russell.decodeFibrant code.name) code).name :=
  SignatureLexical.member (Russell.decodeFibrant code.name).family.projection code.name
    (Map.identityMap _) (fun _ => rfl)

/-- A genuine native positive section returns the decoded argument. -/
def positiveSection : UnarySection Γ where
  base := X
  parameter := parameter
  domain := code
  body := .decoded (shiftedCode (Russell.decodeFibrant code.name) code)
  function := abstractMember (Russell.decodeFibrant code.name) _ (diagonal code) parameter
  over := abstract_member_over (Russell.decodeFibrant code.name) _ (diagonal code) parameter

private def constantBody (value : MemberAt code.name) : MemberAt (shiftedCode domain code).name :=
  SignatureLexical.member domain.family.projection code.name (domain.family.projection.thenMap value.term.name)
    (fun point => value.atParameter (domain.family.projection.apply point))

/-- A genuine native external section retains the same decoded member
    at every external argument. -/
def externalSection (value : MemberAt code.name) : ExternalSection Γ where
  base := X
  parameter := parameter
  domain := domain
  body := .decoded (shiftedCode domain code)
  function := abstractMember domain _ (constantBody domain code value) parameter
  over := abstract_member_over domain _ (constantBody domain code value) parameter

private abbrev originalRead {A : Context.{u}} (code : Map A russellUniverse.{u}) :=
  (Russell.decoded.reindexFamilyMap code).value

/-- Read an erased member in the common Russell chart. The exact
    lexical result and its entire natural coordinate map are retained. -/
def ErasesAt {Γ : Context.{u}} (value : Value Γ) (code : Map Γ russellUniverse.{u})
    (coordinate : Map Γ Russell.decoded.{u}.total) : Prop :=
  ∃ member : MemberAt code, value.eraseCore = some (.member code member) ∧
    member.term.name.thenMap (originalRead code) = coordinate

private theorem erase_at_change {Γ : Context.{u}} {result : Value Γ}
    {first next : Map Γ russellUniverse.{u}} {a b : Map Γ Russell.decoded.{u}.total}
    (found : ErasesAt result first a) (code : first = next) (coordinates : a = b) : ErasesAt result next b := by
  cases code
  cases coordinates
  exact found

private theorem abstract_member_chart
    (argument : Term Γ domain.family.total) (over : Over domain.family.projection parameter argument) :
    ErasesAt (Value.applyAt parameter (.decoded codomain) (abstractMember domain codomain body parameter)
        (abstract_member_over domain codomain body parameter) argument over)
      (argument.name.thenMap codomain.name) (argument.name.thenMap (body.term.name.thenMap (originalRead codomain.name))) :=
  ⟨_, abstract_member_erases domain codomain body parameter argument over,
    member_universe_chart argument.name codomain.name (argument.name.thenMap body.term.name)
      (fun point => body.atParameter (argument.name.apply point))⟩

theorem positiveSection_chart (argument : (positiveSection parameter code).CheckedArgument) :
    ErasesAt ((positiveSection parameter code).instantiate argument)
      (parameter.thenMap code.name) (argument.term.name.thenMap (originalRead (parameter.thenMap code.name))) := by
  let family := Russell.decodeFibrant code.name
  let selected := SignatureLargeApplication.decodedArgument parameter code argument
  have selectedAt : Over family.family.projection parameter selected :=
    fun point => SignatureLargeApplication.decodedArgument_at parameter code argument point
  have aligned : selected.name.thenMap family.family.projection = parameter := Map.equal_of_apply_eq selectedAt
  have named : selected.name.thenMap (shiftedCode family code).name = parameter.thenMap code.name :=
    congrArg (fun map : Map Γ X => map.thenMap code.name) aligned
  have bodyReads : (diagonal code).term.name.thenMap (originalRead (shiftedCode family code).name) =
      originalRead code.name :=
    member_universe_chart family.family.projection code.name (Map.identityMap _) (fun _ => rfl)
  have coordinates : selected.name.thenMap (originalRead code.name) =
      argument.term.name.thenMap (originalRead (parameter.thenMap code.name)) :=
    congrArg argument.term.name.thenMap (realizedMember_universal parameter code.name)
  exact erase_at_change (abstract_member_chart family _ (diagonal code) parameter selected selectedAt) named
    ((congrArg selected.name.thenMap bodyReads).trans coordinates)

theorem externalSection_chart (value : MemberAt code.name) (argument : (externalSection domain parameter code value).Argument) :
    ErasesAt ((externalSection domain parameter code value).instantiate argument) (parameter.thenMap code.name)
      (parameter.thenMap (value.term.name.thenMap (originalRead code.name))) := by
  let selected := SignatureLargeApplication.externalArgument parameter domain argument
  have selectedAt : Over domain.family.projection parameter selected :=
    fun point => SignatureLargeApplication.externalArgument_at parameter domain argument point
  have original : selected.name.thenMap domain.family.projection = parameter := Map.equal_of_apply_eq selectedAt
  have named : selected.name.thenMap (shiftedCode domain code).name = parameter.thenMap code.name :=
    congrArg (fun map => map.thenMap code.name) original
  have bodyReads : (constantBody domain code value).term.name.thenMap (originalRead (shiftedCode domain code).name) =
      domain.family.projection.thenMap (value.term.name.thenMap (originalRead code.name)) :=
    member_universe_chart domain.family.projection code.name (domain.family.projection.thenMap value.term.name)
      (fun point => value.atParameter (domain.family.projection.apply point))
  exact erase_at_change (abstract_member_chart domain _ (constantBody domain code value) parameter selected selectedAt) named
    ((congrArg selected.name.thenMap bodyReads).trans
      (congrArg (fun map => map.thenMap (value.term.name.thenMap (originalRead code.name))) original))

end Native

section Symbolic

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table) {source target : DemandScope.{m,m,m} J}
  (sourceNames : Names VarLabel source.Variable) (targetNames : Names VarLabel target.Variable)
  (entry : Assignment header targetNames source)

variable {i : J.Obj} {d : Nat}
  (opened : Names VarLabel (source.bindValue i d).Variable)
  (argName : VarLabel) (named : opened.denotes argName (Sum.inl PUnit.unit))

/-- The positive projection's symbolic body is generated by naming
    the freshly bound slot. -/
def positiveProjection : Closure header targetNames :=
  .capture (.positive i d opened (.ordinary (Symbolic.ofVariable (header := header) (variables := opened) (scope := source.bindValue i d) argName (Sum.inl PUnit.unit) named)) :
    Template header source sourceNames) entry

abbrev positiveOutput (argument : Symbolic header targetNames i d) : Closure header targetNames :=
  .capture (.ordinary (Symbolic.ofVariable (header := header) (variables := opened) (scope := source.bindValue i d) argName (Sum.inl PUnit.unit) named)) (entry.push argument)

theorem positiveProjection_steps (argument : Symbolic header targetNames i d) :
    Closure.Positive (positiveProjection header sourceNames targetNames entry opened argName named)
      ⟨i, d, argument⟩ (positiveOutput header targetNames entry opened argName named argument) :=
  .step _ _ _

theorem positiveProjection_reads (argument : Symbolic header targetNames i d) :
    (positiveOutput header targetNames entry opened argName named argument).readback = some ⟨i, d, argument⟩ := by
  change some (⟨i, d, SignatureSymbolicClosures.cut header opened targetNames (entry.push argument)
    (Symbolic.ofVariable (header := header) (variables := opened) (scope := source.bindValue i d) argName (Sum.inl PUnit.unit) named)⟩ : Local header targetNames) = _
  rw (config := { transparency := .default }) [cut_variable]
  rfl

section External

variable (available : Nat → Prop) (slot : source.Variable)
  (valueName : VarLabel) (valueRead : sourceNames.denotes valueName slot)

/-- The external constant's body is generated from a selected original
    captured slot. No external token changes the captured member. -/
def externalProjection : Closure header targetNames :=
  .capture (.external available (fun _ _ => .ordinary (Symbolic.ofVariable valueName slot valueRead))) entry

abbrev externalOutput : Closure header targetNames :=
  .capture (.ordinary (Symbolic.ofVariable valueName slot valueRead)) entry

theorem externalProjection_steps {token : Nat} (found : available token) :
    Closure.External (externalProjection header sourceNames targetNames entry available slot valueName valueRead) token
      (externalOutput header sourceNames targetNames entry slot valueName valueRead) :=
  .step entry found

theorem externalProjection_reads :
    (externalOutput header sourceNames targetNames entry slot valueName valueRead).readback =
      some ⟨source.sort slot, source.cube slot, entry slot⟩ := by
  change some (⟨source.sort slot, source.cube slot, SignatureSymbolicClosures.cut header sourceNames targetNames entry
    (Symbolic.ofVariable valueName slot valueRead)⟩ : Local header targetNames) = _
  rw (config := { transparency := .default }) [cut_variable]

end External
section Semantics

variable {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) {X Γ : Context.{u}} (parameter : Map Γ X)
  (code : Term X russellUniverse.{u}) {current : target.Env Y} (captured : source.Env Y)

/-- Reading an operand at a fixed sort and cube depends on its actual
    native member name in the common Russell chart. -/
def MemberChartCoherence : Prop :=
  ∀ {native : Map Γ russellUniverse.{u}} (first next : MemberAt native) {i : J.Obj} {d : Nat}
    {cube : (Y.carrier i).At d},
    first.term.name.thenMap (originalRead native) = next.term.name.thenMap (originalRead native) →
      (environment.host Γ).operand (.member native first) cube →
      (environment.host Γ).operand (.member native next) cube

private theorem realizes_erasure (coherent : MemberChartCoherence header environment (Γ := Γ))
    {native : Map Γ russellUniverse.{u}} (member : MemberAt native) {result : Value Γ}
    {i : J.Obj} {d : Nat} {cube : (Y.carrier i).At d}
    (found : ErasesAt result native (member.term.name.thenMap (originalRead native)))
    (denoted : (environment.host Γ).operand (.member native member) cube) :
    Denotes header environment result cube := by
  obtain ⟨actual, erased, name⟩ := found
  exact ⟨.member native actual, erased, coherent member actual name.symm denoted⟩

private theorem checked_operand
    {actual expected : Map Γ russellUniverse.{u}} (first : MemberAt actual) (next : MemberAt expected)
    (checked : environment.localCompiler.identity.member first = some next)
    {i : J.Obj} {d : Nat} {cube : (Y.carrier i).At d}
    (seen : (environment.host Γ).operand (.member actual first) cube) :
    (environment.host Γ).operand (.member expected next) cube := by
  obtain ⟨compatible, converted⟩ := (environment.localCompiler.identity.member_eq_some first next).mp checked
  have same := environment.localCompiler.identity.sound compatible
  subst expected
  cases converted
  exact seen

/-- Generate the interpretation of the fresh-variable template from
    the actual diagonal function, using its exact native application. -/
theorem positiveProjection_interprets (coherent : MemberChartCoherence header environment (Γ := Γ))
    (captures : Captures header targetNames entry rows captured current) :
    Closure.Interprets header targetNames environment external Γ current
      (positiveProjection header sourceNames targetNames entry opened argName named)
      (positiveSection parameter code).value := by
  refine ⟨captured, captures, positiveSection parameter code, rfl, ?_⟩
  intro actual member selected cube checked seen
  have operand := checked_operand header environment member selected checked seen
  exact ⟨cube, DemandTerm.Eval.var _, realizes_erasure header environment coherent selected
    (positiveSection_chart parameter code selected) operand⟩

/-- The native captured value in the current parameter context. -/
def capturedMember (value : MemberAt code.name) : MemberAt (parameter.thenMap code.name) :=
  SignatureLexical.member parameter code.name (parameter.thenMap value.term.name)
    (fun point => value.atParameter (parameter.apply point))

/-- The constant external section uses its original named capture, at
    the actual token accepted by the external reader. -/
theorem externalProjection_interprets (coherent : MemberChartCoherence header environment (Γ := Γ))
    (captures : Captures header targetNames entry rows captured current) (available : Nat → Prop)
    (slot : source.Variable) (valueName : VarLabel) (valueRead : sourceNames.denotes valueName slot)
    (domain : Fibrant.{u+1,u} X) (value : MemberAt code.name)
    (seen : (environment.host Γ).operand (.member (parameter.thenMap code.name) (capturedMember parameter code value))
      (captured slot)) :
    Closure.Interprets header targetNames environment external Γ current
      (externalProjection header sourceNames targetNames entry available slot valueName valueRead)
      (externalSection domain parameter code value).value := by
  refine ⟨captured, captures, externalSection domain parameter code value, rfl, ?_⟩
  intro token availableToken argument read
  have chart := member_universe_chart parameter code.name (parameter.thenMap value.term.name)
    (fun point => value.atParameter (parameter.apply point))
  have actual := externalSection_chart domain parameter code value argument
  have evaluated := erase_at_change actual rfl chart.symm
  exact ⟨captured slot, DemandTerm.Eval.var _, realizes_erasure header environment coherent
    (capturedMember parameter code value) evaluated seen⟩

end Semantics

section Applications

variable (registry : HeadResolution.Registry header.interleaved)
  (heads : HeadNames header registry) (base : Extension header targetNames registry)
  (openings : Openings header targetNames)

set_option hygiene false in
local notation "LexRaw" => SignatureCompleteTerms.Raw registry

set_option hygiene false in
local notation "Stack" => List (Option (Closure header targetNames))

set_option hygiene false in
local notation "Visible" => List (Option (Local header targetNames))

/-- Lower the original local positive application to the exact symbolic
    operand already read by the enclosing compiler. -/
theorem positiveLocal_compiles {entries : Stack} {locals : Visible}
    (openedAt : openings locals = some entries) (visibleAt : visible header targetNames entries = locals)
    {fn : Nat} (functionAt : entries[fn]? = some (some (positiveProjection header sourceNames targetNames entry opened argName named)))
    {written : LexRaw} {operand : Closure header targetNames} {argument : Symbolic header targetNames i d}
    (sourceRead : Dispatches header targetNames registry heads base entries written operand)
    (argumentRead : operand.readback = some ⟨i, d, argument⟩) :
    Compiles header targetNames registry heads (withClosures header targetNames registry heads base openings) locals
      (.positiveApply (.localVar fn) written) argument :=
  (Dispatches.positiveApply (.localVar functionAt) sourceRead argumentRead
    (positiveProjection_steps header sourceNames targetNames entry opened argName named argument)).compiles
      openedAt visibleAt (positiveProjection_reads header targetNames entry opened argName named argument) (by trivial)

/-- Lower the original local external application to the symbol for its
    own retained named capture. -/
theorem externalLocal_compiles {entries : Stack} {locals : Visible}
    (openedAt : openings locals = some entries) (visibleAt : visible header targetNames entries = locals)
    (available : Nat → Prop) (slot : source.Variable) (valueName : VarLabel) (valueRead : sourceNames.denotes valueName slot)
    {fn token : Nat}
    (functionAt : entries[fn]? = some (some (externalProjection header sourceNames targetNames entry available slot valueName valueRead)))
    (tokenAt : available token) :
    Compiles header targetNames registry heads (withClosures header targetNames registry heads base openings) locals
      (.externalLargeApply (.localVar fn) token) (entry slot) :=
  (Dispatches.externalLargeApply (.localVar functionAt)
    (externalProjection_steps header sourceNames targetNames entry available slot valueName valueRead tokenAt)).compiles
      openedAt visibleAt (externalProjection_reads header sourceNames targetNames entry slot valueName valueRead) (by trivial)

section Lexical

variable {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u})
  (full : LedgerIteration.FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  {X Γ : Context.{u}} (parameter : Map Γ X) (code : Term X russellUniverse.{u})
  (lexical : Locals Γ)

set_option hygiene false in
local notation "Check" => (fullHost registry environment external full supplier).term Γ

private theorem native_local {fn : Nat} {function : Value Γ} (found : lexical[fn]? = some function) :
    Check lexical (.localVar fn) = some function :=
  found

/-- The ordinary lexical checker executes the native positive
    projection rather than a separate synthetic redex. -/
theorem positiveLocal_checked {fn : Nat} (functionAt : lexical[fn]? = some (positiveSection parameter code).value)
    {written : LexRaw} {argument : Value Γ} (argumentAt : Check lexical written = some argument)
    {actual : Map Γ russellUniverse.{u}} (given : MemberAt actual)
    (erased : argument.eraseCore = some (.member actual given))
    (chosen : (positiveSection parameter code).CheckedArgument)
    (converted : environment.localCompiler.identity.member given = some chosen) :
    Check lexical (.positiveApply (.localVar fn) written) = some ((positiveSection parameter code).instantiate chosen) := by
  refine (SignatureCompleteTerms.positive_apply_iff registry environment external full supplier _ _ _ _).mpr
    ⟨(positiveSection parameter code).value, argument,
      native_local header registry environment external full supplier lexical functionAt, argumentAt, ?_⟩
  exact ((positiveSection parameter code).applies _ _ _).mpr ⟨actual, given, chosen, erased, converted, rfl⟩

/-- The ordinary lexical checker executes the constant external
    section at its actual external token. -/
theorem externalLocal_checked (domain : Fibrant.{u+1,u} X) (value : MemberAt code.name)
    {fn token : Nat} (functionAt : lexical[fn]? = some (externalSection domain parameter code value).value)
    (chosen : (externalSection domain parameter code value).Argument)
    (tokenAt : external.argument Γ (domain.reindex parameter) token = some chosen) :
    Check lexical (.externalLargeApply (.localVar fn) token) = some ((externalSection domain parameter code value).instantiate chosen) :=
  (SignatureCompleteTerms.external_large_apply_iff registry environment external full supplier _ _ _ _).mpr
    ⟨_, native_local header registry environment external full supplier lexical functionAt,
      ((externalSection domain parameter code value).applies _ _ _).mpr ⟨chosen, tokenAt, rfl⟩⟩

variable {current : target.Env Y} (captured : source.Env Y)
  (coherent : MemberChartCoherence header environment (Γ := Γ))
  (captures : Captures header targetNames entry rows captured current)

include sourceNames named coherent captures in
/-- The selected symbolic operand denotes the result of the actual
    lexical application in every model with the indicated chart law. -/
theorem positiveLocal_realizes {fn : Nat} (functionAt : lexical[fn]? = some (positiveSection parameter code).value)
    {written : LexRaw} {argument result : Value Γ}
    (argumentAt : Check lexical written = some argument)
    (checked : Check lexical (.positiveApply (.localVar fn) written) = some result)
    (term : Symbolic header targetNames i d)
    (argumentRead : Realizes header targetNames environment Γ current term argument) :
    Realizes header targetNames environment Γ current term result := by
  obtain ⟨actualFn, actualArg, fnAt, argAt, applied⟩ :=
    (SignatureCompleteTerms.positive_apply_iff registry environment external full supplier _ _ _ _).mp checked
  cases Option.some.inj ((native_local header registry environment external full supplier lexical functionAt).symm.trans fnAt)
  cases Option.some.inj (argumentAt.symm.trans argAt)
  have native := positiveProjection_interprets header sourceNames targetNames entry opened argName named
    environment external parameter code captured coherent captures
  have representation := (positiveProjection_steps header sourceNames targetNames entry opened argName named term).interprets
    native argumentRead applied
  exact Closure.readback_sound representation (positiveProjection_reads header targetNames entry opened argName named term)

include coherent captures in
/-- The selected captured term denotes the checked external result, with
    the token resolved by the original host. -/
theorem externalLocal_realizes (available : Nat → Prop) (slot : source.Variable) (valueName : VarLabel)
    (valueRead : sourceNames.denotes valueName slot) (domain : Fibrant.{u+1,u} X) (value : MemberAt code.name)
    {fn token : Nat} (functionAt : lexical[fn]? = some (externalSection domain parameter code value).value)
    (tokenAt : available token) {result : Value Γ}
    (checked : Check lexical (.externalLargeApply (.localVar fn) token) = some result)
    (captureRead : (environment.host Γ).operand (.member (parameter.thenMap code.name) (capturedMember parameter code value))
      (captured slot)) :
    Realizes header targetNames environment Γ current (entry slot) result := by
  obtain ⟨actualFn, fnAt, applied⟩ :=
    (SignatureCompleteTerms.external_large_apply_iff registry environment external full supplier _ _ _ _).mp checked
  cases Option.some.inj ((native_local header registry environment external full supplier lexical functionAt).symm.trans fnAt)
  have native := externalProjection_interprets header sourceNames targetNames entry environment external parameter code
    captured coherent captures available slot valueName valueRead domain value captureRead
  have representation := (externalProjection_steps header sourceNames targetNames entry available slot valueName valueRead tokenAt).interprets
    native applied
  exact Closure.readback_sound representation (externalProjection_reads header sourceNames targetNames entry slot valueName valueRead)

private theorem evaluation_at {i : J.Obj} {d : Nat} {term : Symbolic header targetNames i d} {value : Value Γ}
    {cube : (Y.carrier i).At d}
    (computed : Realizes header targetNames environment Γ current term value)
    (denoted : Denotes header environment value cube) : DemandTerm.Eval rows current (term.code.lower C) cube := by
  obtain ⟨observed, evaluation, actual, actualRead, actualAt⟩ := computed
  obtain ⟨expected, expectedRead, expectedAt⟩ := denoted
  cases Option.some.inj (expectedRead.symm.trans actualRead)
  have fromActual := ((environment.host Γ).read_exact _ _).mpr actualAt
  have fromExpected := ((environment.host Γ).read_exact _ _).mpr expectedAt
  cases Option.some.inj (fromActual.symm.trans fromExpected)
  exact evaluation

include coherent in
/-- An unrepresented external function cannot be lowered uniformly by
    looking only at the empty visible slot. Two actual sections that
    differ at that slot are both accepted by the lexical checker; a
    fixed symbolic body at the same valuation would have two outputs. -/
theorem opaqueExternal_no_uniform_body (functional : LedgerIteration.TargetEvaluation.Functional rows)
    (domain : Fibrant.{u+1,u} X) (first last : MemberAt code.name) {token : Nat}
    (chosen : SignatureExternalProducts.Argument (domain.reindex parameter))
    (tokenAt : external.argument Γ (domain.reindex parameter) token = some chosen)
    {i : J.Obj} {d : Nat} (firstCube lastCube : (Y.carrier i).At d) (distinct : firstCube ≠ lastCube)
    (firstAt : (environment.host Γ).operand
      (.member (parameter.thenMap code.name) (capturedMember parameter code first)) firstCube)
    (lastAt : (environment.host Γ).operand
      (.member (parameter.thenMap code.name) (capturedMember parameter code last)) lastCube)
    (term : Symbolic header targetNames i d)
    (uniform : ∀ (locals : Locals Γ) {result},
      Related header targetNames environment Γ current [none] locals →
      Check locals (.externalLargeApply (.localVar 0) token) = some result →
      Realizes header targetNames environment Γ current term result) : False := by
  have eval (value : MemberAt code.name) (cube : (Y.carrier i).At d)
      (seen : (environment.host Γ).operand
        (.member (parameter.thenMap code.name) (capturedMember parameter code value)) cube) :
      DemandTerm.Eval rows current (term.code.lower C) cube := by
    let sectionValue := externalSection domain parameter code value
    let locals : Locals Γ := [sectionValue.value]
    have related : Related header targetNames environment Γ current [none] locals := by
      intro index selected found
      cases index <;> cases found
    have checked := externalLocal_checked header registry environment external full supplier parameter code locals domain value
      (fn := 0) (show locals[0]? = some sectionValue.value from rfl) chosen tokenAt
    have chart := member_universe_chart parameter code.name (parameter.thenMap value.term.name)
      (fun point => value.atParameter (parameter.apply point))
    have native := erase_at_change (externalSection_chart domain parameter code value chosen) rfl chart.symm
    exact evaluation_at header targetNames environment (uniform locals related checked)
      (realizes_erasure header environment coherent (capturedMember parameter code value) native seen)
  exact distinct (LedgerIteration.TargetEvaluation.unique rows current functional (term.code.lower C)
    (eval first firstCube firstAt) (eval last lastCube lastAt))

end Lexical
end Applications

end Symbolic

end
end NatCubical.Glue.Sections.SignatureSymbolicProjectionApplications
