import CubicalSignatureConstructorObservation
import CubicalSignatureFormedValueReplay
import CubicalSignatureNativeRootSections

namespace NatCubical.Glue.Sections.SignatureObservableRowNames

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Host MemberAt Synthesized Term)
open SignatureConstructorObservation (Chart)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureFormedValueReplay (CoreChart)

universe m

noncomputable section

variable {Γ : Context.{m}} {A : Presheaf.{m}} {rank : Nat}
  (chart : Chart A) (identity : Host.{m}) (parameter : Map Γ (representable rank))

/-- The complete observation of a named native value at the selected row cube, in every degree. -/
def WholeName (native : Synthesized Γ) (output : A.At rank) : Prop :=
  ∀ {d : Nat} (entry : Γ.At d), chart.read identity entry native = some ((parameter.thenMap (nameMap output)).apply entry)

def ConstantOnFibres (native : Synthesized Γ) : Prop :=
  ∀ {d : Nat} (first next : Γ.At d), parameter.apply first = parameter.apply next →
    chart.read identity first native = chart.read identity next native

variable {chart identity parameter} {native : Synthesized Γ} {output : A.At rank}

/-- A generic incoming sample names the whole row if every fibre of the actual parameter map
    has constant observations. All restrictions of that sample are checked by the same host. -/
theorem wholeName_iff_sample (sample : Γ.At rank) (generic : parameter.apply sample = genericCube rank) :
    WholeName chart identity parameter native output ↔
      chart.read identity sample native = some output ∧ ConstantOnFibres chart identity parameter native := by
  constructor
  · intro whole
    refine ⟨?_, ?_⟩
    · have point := whole sample
      change chart.read identity sample native = some ((nameMap output).apply (parameter.apply sample)) at point
      rwa [generic, nameMap_generic] at point
    · intro d first next same
      exact (whole first).trans ((congrArg (fun point => some ((nameMap output).apply point)) same).trans (whole next).symm)
  · rintro ⟨atSample, constant⟩ d entry
    obtain ⟨sub, names⟩ : ∃ sub : CubeSub rank d, (representable rank).restrict (genericCube rank) sub = parameter.apply entry := by
      induction parameter.apply entry using Quot.ind with
      | mk raw => exact ⟨raw, congrArg (Quot.mk _) (cube_left_identity raw)⟩
    have alignment : parameter.apply (Γ.restrict sample sub) = parameter.apply entry :=
      (parameter.natural sample sub).symm.trans ((congrArg (fun value => (representable rank).restrict value sub) generic).trans names)
    have expected : (parameter.thenMap (nameMap output)).apply (Γ.restrict sample sub) = A.restrict output sub :=
      ((parameter.thenMap (nameMap output)).natural sample sub).symm.trans
        (congrArg (fun value => A.restrict value sub) ((congrArg (nameMap output).apply generic).trans (nameMap_generic output)))
    exact (constant entry (Γ.restrict sample sub) alignment.symm).trans
      ((chart.read_restrict identity sample native output atSample sub).trans
        (congrArg some (expected.symm.trans (congrArg (nameMap output).apply alignment))))

theorem canonical_reading (reflexive : ∀ code : Map Γ russellUniverse.{m}, identity.converts code code) :
    WholeName chart identity parameter ((chart.resultName parameter).read output) output :=
  fun entry => chart.read_result identity reflexive parameter entry output

theorem wholeName_same_reads (whole : WholeName chart identity parameter native output)
    (reflexive : ∀ code : Map Γ russellUniverse.{m}, identity.converts code code) {d : Nat} (entry : Γ.At d) :
    chart.read identity entry native = chart.read identity entry ((chart.resultName parameter).read output) :=
  (whole entry).trans ((canonical_reading (chart := chart) (parameter := parameter) (output := output) reflexive) entry).symm

/-- A generic host read forces the code or member shape, and fibrewise agreement fixes the whole
    native name, including its decoded family and all cubical restrictions. -/
theorem wholeName_core (sample : Γ.At rank) (whole : WholeName chart identity parameter native output) :
    CoreChart (Map.identityMap Γ) ((chart.resultName parameter).read output) native := by
  cases chart with
  | code encode faithful =>
    cases native with
    | member _ _ | codePath _ _ => cases whole sample
    | code named =>
      apply CoreChart.code
      apply Map.equal_of_apply_eq
      intro d entry
      exact ((Chart.read_exact (.code encode faithful) identity entry (.code named)
        ((parameter.thenMap (nameMap output)).apply entry)).mp (whole entry)).symm
  | member kan =>
    let code := SignatureInferredResultRealization.code kan Γ
    let canonical := SignatureInferredResultRealization.name kan (parameter.thenMap (nameMap output))
    have selected := (Chart.read_exact (.member kan) identity sample native
      ((parameter.thenMap (nameMap output)).apply sample)).mp (whole sample)
    cases native with
    | code _ | codePath _ _ => cases selected
    | member actual named =>
      obtain ⟨converts, _⟩ := selected
      have same : actual = code := identity.sound converts
      cases same
      have projected : SignatureInferredResultRealization.forget kan named = parameter.thenMap (nameMap output) := by
        apply Map.equal_of_apply_eq
        intro d entry
        obtain ⟨_, observed⟩ := (Chart.read_exact (.member kan) identity entry _ _).mp (whole entry)
        exact observed
      have exactName : named.term.name = canonical.term.name :=
        (SignatureInferredResultRealization.name_forget kan named).symm.trans
          (congrArg (fun read : Map Γ A => (SignatureInferredResultRealization.name kan read).term.name) projected)
      change CoreChart (Map.identityMap Γ) (.member code canonical) (.member code named)
      exact .member ⟨Map.equal_of_apply_eq (fun _ => rfl),
        (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap code).value) exactName).trans
          (Map.equal_of_apply_eq fun _ => rfl)⟩

/-- The observational name is complete for the same contextual code or member. No equality
    of the two term expressions enters this direction. -/
theorem wholeName_of_core (reflexive : ∀ code : Map Γ russellUniverse.{m}, identity.converts code code)
    (same : CoreChart (Map.identityMap Γ) ((chart.resultName parameter).read output) native) :
    WholeName chart identity parameter native output := by
  intro d entry
  cases chart with
  | code encode faithful =>
    change CoreChart (Map.identityMap Γ) (.code (.named ((parameter.thenMap (nameMap output)).thenMap encode))) native at same
    cases same with
    | code codes =>
      apply (Chart.read_exact (.code encode faithful) identity entry _ _).mpr
      exact (congrArg (fun map : Map Γ russellUniverse.{m} => map.apply entry) codes).symm
  | member kan =>
    rw [Chart.resultName, SignatureInferredResultRealization.resultName_exact] at same
    cases same with
    | @member oldCode newCode first next members =>
      have exactCode : newCode = SignatureInferredResultRealization.code kan Γ :=
        members.code_exact.trans (Map.equal_of_apply_eq fun _ => rfl)
      cases exactCode
      let canonical := SignatureInferredResultRealization.name kan (parameter.thenMap (nameMap output))
      have observed : observeMember next = observeMember canonical :=
        members.observed.trans (Map.equal_of_apply_eq fun _ => rfl)
      have termName := SignatureLexicalChartReindex.member_name_of_observe next canonical observed
      apply (Chart.read_exact (.member kan) identity entry _ _).mpr
      refine ⟨reflexive _, ?_⟩
      change ((SignatureInferredResultRealization.projection kan Γ).apply (next.term.name.apply entry)) = _
      rw [show next.term.name.apply entry = canonical.term.name.apply entry from congrArg (fun map => map.apply entry) termName]
      exact congrArg (fun map : Map Γ A => map.apply entry)
        (SignatureInferredResultRealization.forget_name kan (parameter.thenMap (nameMap output)))

theorem wholeName_iff_core (sample : Γ.At rank) (reflexive : ∀ code : Map Γ russellUniverse.{m}, identity.converts code code) :
    WholeName chart identity parameter native output ↔ CoreChart (Map.identityMap Γ) ((chart.resultName parameter).read output) native :=
  ⟨wholeName_core sample, wholeName_of_core reflexive⟩

section SelectedRow

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNestedInfinitary (Attempts NodeCertificate)
open SignatureNativeBoundaryApplications (Binding Located Naming Modeled NativeInputs)
open SignatureNativeBoundaryApplications (RowFamily RowMeaning)
open InfinitaryOperands (Inputs)
open SignatureKaposiKovacsDeclarativeProvenance (Derives)
open SignatureConstructorObservation (Configuration environment)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Root RootLabel : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel (ULift.{m,0} Nat) Root RootLabel} {header : Table.Checked sorts table}
  {printRoot : Nat → RootLabel} {bindings : Nat → Option (Binding (table := table) printRoot)}
  {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (config : Configuration header.interleaved Y) (localCompiler : SignatureUnifiedSurface.LocalCompiler.{m})
  (full : FullTarget rows (domains.templates C))
  (host : SignatureKaposiKovacsSyntax.Host.{m}) (scope : Scope.{m}) {source : RawTerm} (selected : Located bindings source)

set_option hygiene false in
local notation "Operation" => (selected.checkedCall (header := header)).selected.val
set_option hygiene false in
local notation "Sort" => (header.signature.head (Operation)).sort
set_option hygiene false in
local notation "Rank" => (header.signature.head (Operation)).cube
set_option hygiene false in
local notation "NativeEnvironment" => environment rows config localCompiler full
set_option hygiene false in
local notation "ResultChart" => config.chart (Sort)
set_option hygiene false in
local notation "Parameter" => config.parameters scope.total (Operation)

/-- Use the original model row's observable name as the leaf relation of the curried constructor.
    The native value can retain its bound spelling. -/
def naming : Naming (header := header) (Y := Y) scope selected :=
  fun _ cube native => ∃ core, native.eraseCore = some core ∧ WholeName (ResultChart) localCompiler.identity (Parameter) core cube

variable {X : Context.{m}}

/-- A stable row family supplies the actual terminal naming law of the constructor model.
    Chosen composition and the result parameter are those of the configured ordinary chart. -/
theorem row_family_names (family : RowFamily (domains := domains) (rows := rows) (Operation) (X := X))
    (kan : Kan Cofibrations.original (SignatureInferredResultRealization.terminal (Y.carrier (Sort))))
    (change : Map scope.total X) {native : Value scope.total}
    (represented : (family.implementation full kan).At change native)
    (inputs : Inputs Y (Operation)) (admissible : (domains.context (Operation)).Valid rows inputs)
    (seen : ∀ {d} (point : scope.total.At d), family.inputs (change.apply point) = inputs)
    (chart : (ResultChart) = .member kan) (parameter : (Parameter) = change.thenMap family.parameter)
    (reflexive : ∀ code : Map scope.total russellUniverse.{m}, localCompiler.identity.converts code code) :
    RowMeaning (rows := rows) scope selected (naming config localCompiler scope selected) inputs native := by
  obtain ⟨row, tuple, terminal⟩ := family.terminal full kan change represented inputs admissible seen
  refine ⟨row, tuple, ((ResultChart).resultName (Parameter)).read (rows.output row), ?_, canonical_reading reflexive⟩
  have returns : ((ResultChart).resultName (Parameter)).read (rows.output row) =
      (SignatureInferredResultRealization.resultName kan (change.thenMap family.parameter)).read (rows.output row) := by
    rw [chart, parameter]
    rfl
  exact terminal.trans (congrArg some returns.symm)

variable {attempts : Attempts scope.total (Operation)} (cert : NodeCertificate (NativeEnvironment) attempts)

/-- A model of the original root and the actual slot observations give whole native readback of
    the runtime-selected row. This compares the native result with the default row name, even
    when their term syntax differs. -/
theorem selected_whole {native : Value scope.total}
    (modeled : Modeled (NativeEnvironment) host scope selected (naming config localCompiler scope selected))
    (accepted : Derives host scope source native)
    (operands : NativeInputs (NativeEnvironment) host scope selected cert.inputs) :
    ∃ core, native.eraseCore = some core ∧
      WholeName (ResultChart) localCompiler.identity (Parameter) core (rows.output (cert.row full).val) :=
  Modeled.replays_certificate (NativeEnvironment) full host scope selected (naming config localCompiler scope selected)
    cert modeled accepted operands

theorem selected_core {native : Value scope.total} (sample : scope.total.At (Rank))
    (modeled : Modeled (NativeEnvironment) host scope selected (naming config localCompiler scope selected))
    (accepted : Derives host scope source native)
    (operands : NativeInputs (NativeEnvironment) host scope selected cert.inputs) :
    ∃ core, native.eraseCore = some core ∧ CoreChart (Map.identityMap scope.total) (cert.result full) core := by
  obtain ⟨core, erased, whole⟩ := selected_whole config localCompiler full host scope selected cert modeled accepted operands
  exact ⟨core, erased, wholeName_core sample whole⟩

end SelectedRow

end
end NatCubical.Glue.Sections.SignatureObservableRowNames
