import CubicalSignatureSymbolicProjectionApplications
import CubicalSignatureConstructorObservation

namespace NatCubical.Glue.Sections.SignatureSmallExternalClosureSemantics

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term SectionAt MemberAt Synthesized Host)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Argument Product ProductHead)
open SignatureSymbolicProjectionApplications (ErasesAt MemberChartCoherence)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (member_universe_chart)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureConstructorObservation (Chart Configuration)
open SignatureIntrinsicBoundaries (Symbolic Realizes)
open SignatureLexicalBoundaryLowering (Denotes)
open SignatureSymbolicClosures (SmallExternalSection Closure Template Assignment Captures cut cut_evaluates)

universe m u

noncomputable section

abbrev universeRead {Γ : Context.{u}} (code : Map Γ russellUniverse.{u}) :=
  (Russell.decoded.reindexFamilyMap code).value

/-- The actual small abstraction at its checked Russell product code. -/
def abstractMember {Γ : Context.{u}} (product : Product Γ) (body : MemberAt product.body.name) :
    MemberAt product.form.name :=
  let abstracted : SectionAt (SmallDisplayedProducts.fibrant product.domain product.codomain) :=
    ⟨Term.named (SmallDisplayedProducts.abstract product.domain.family product.codomain.family body.term.name body.atParameter),
      SmallDisplayedProducts.abstract_at product.domain.family product.codomain.family body.term.name body.atParameter⟩
  cast (congrArg SectionAt product.form_decodes.symm) abstracted

theorem open_abstract {Γ : Context.{u}} (product : Product Γ) (body : MemberAt product.body.name) :
    product.openBody (abstractMember product body) = body.term.name := by
  let abstracted : SectionAt (SmallDisplayedProducts.fibrant product.domain product.codomain) :=
    ⟨Term.named (SmallDisplayedProducts.abstract product.domain.family product.codomain.family body.term.name body.atParameter),
      SmallDisplayedProducts.abstract_at product.domain.family product.codomain.family body.term.name body.atParameter⟩
  let actual := cast (congrArg SectionAt product.form_decodes) (abstractMember product body)
  have cancels : actual = abstracted := by
    dsimp only [actual, abstractMember]
    rw [cast_cast]
    rfl
  change SmallDisplayedProducts.openBody product.domain.family product.codomain.family actual.term.name actual.atParameter = _
  rw [cancels]
  exact SmallDisplayedProducts.beta product.domain.family product.codomain.family body.term.name body.atParameter

section Application

variable {Γ : Context.{u}} {code : Map Γ russellUniverse.{u}} (head : ProductHead code)
  (function : MemberAt code) (argument : Argument head.product.domain)

abbrev resultCode := argument.term.name.thenMap head.product.body.name

abbrev resultMember : MemberAt (resultCode head argument) :=
  head.product.apply (head.formed.symm ▸ function) argument

abbrev resultCoordinate : Map Γ Russell.decoded.{u}.total :=
  argument.term.name.thenMap ((head.product.openBody (head.formed.symm ▸ function)).thenMap (universeRead head.product.body.name))

/-- The native application result is read by substituting the actual
    dependent argument into the actual decoded body of the selected head. -/
theorem application_chart : ErasesAt (.core (head.apply function argument)) (resultCode head argument)
    (resultCoordinate head function argument) := by
  let product := head.product
  let member : MemberAt product.form.name := head.formed.symm ▸ function
  refine ⟨resultMember head function argument, rfl, ?_⟩
  exact (member_universe_chart argument.term.name product.body.name (product.cut member argument).compile.code.execute
    (product.cut_at member argument)).trans
    (congrArg (fun cut => cut.thenMap (universeRead product.body.name)) (product.cut_executes member argument))

end Application

section Constant

variable {Γ : Context.{u}} (domain : Fibrant.{u+1,u} Γ) (code : Term Γ russellUniverse.{u})

/-- The ordinary member is captured in the real external binder by
    weakening its native code and value through the domain projection. -/
def constantProduct : Product Γ :=
  ⟨domain, ⟨domain.family.projection.thenMap code.name, .substitute code.expr (.named domain.family.projection)⟩⟩

variable (value : MemberAt code.name)

def constantBody : MemberAt (constantProduct domain code).body.name :=
  SignatureLexical.member domain.family.projection code.name (domain.family.projection.thenMap value.term.name)
    (fun point => value.atParameter (domain.family.projection.apply point))

def constantFunction : MemberAt (constantProduct domain code).form.name :=
  abstractMember (constantProduct domain code) (constantBody domain code value)

def constantHead : ProductHead (constantProduct domain code).form.name := ⟨constantProduct domain code, rfl⟩

private theorem change_erasure {A : Context.{u}} {term : Value A}
    {first next : Map A russellUniverse.{u}} {before after : Map A Russell.decoded.{u}.total}
    (found : ErasesAt term first before) (eqCode : first = next) (eqValue : before = after) : ErasesAt term next after := by
  cases eqCode
  cases eqValue
  exact found

/-- For the real constant abstraction, every checked external argument
    returns the captured member in the same native chart. -/
theorem constantApplication_chart (argument : Argument domain) :
    ErasesAt (.core ((constantHead domain code).apply (constantFunction domain code value) argument)) code.name
      (value.term.name.thenMap (universeRead code.name)) := by
  let product := constantProduct domain code
  have base : argument.term.name.thenMap domain.family.projection = Map.identityMap Γ :=
    Map.equal_of_apply_eq fun point => argument.over point
  have codeExact : resultCode (constantHead domain code) argument = code.name :=
    congrArg (fun over : Map Γ Γ => over.thenMap code.name) base
  have openExact := open_abstract product (constantBody domain code value)
  have bodyExact := member_universe_chart domain.family.projection code.name
    (domain.family.projection.thenMap value.term.name)
    (fun point => value.atParameter (domain.family.projection.apply point))
  have coordinates : resultCoordinate (constantHead domain code) (constantFunction domain code value) argument =
      value.term.name.thenMap (universeRead code.name) := by
    change (argument.term.name.thenMap ((product.openBody (abstractMember product (constantBody domain code value))).thenMap
      (universeRead product.body.name))) = _
    rw [openExact]
    exact (congrArg argument.term.name.thenMap bodyExact).trans
      (congrArg (fun over : Map Γ Γ => over.thenMap (value.term.name.thenMap (universeRead code.name))) base)
  exact change_erasure (application_chart (constantHead domain code) (constantFunction domain code value) argument)
    codeExact coordinates

end Constant

section Observations

/-- A member over a fixed code is determined as a map by its Russell
    coordinate and its parameter projection. -/
theorem member_name_eq {Γ : Context.{u}} {code : Map Γ russellUniverse.{u}} (first next : MemberAt code)
    (coordinate : first.term.name.thenMap (universeRead code) = next.term.name.thenMap (universeRead code)) :
    first.term.name = next.term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (Russell.decoded.reindexLift code).ext
    ((first.atParameter point).trans (next.atParameter point).symm)
    (congrArg (fun map : Map Γ Russell.decoded.{u}.total => map.apply point) coordinate)

private theorem name_transport {Γ : Context.{u}} {first next : Map Γ russellUniverse.{u}}
    (same : first = next) {left right : MemberAt first} (named : left.term.name = right.term.name) :
    (show MemberAt next from same ▸ left).term.name = (show MemberAt next from same ▸ right).term.name := by
  cases same
  exact named

/-- Native chart observation is invariant under equal Russell member
    coordinates, including observation at a converted code. -/
theorem chart_observes_congr {Γ : Context.{m}} {A : Presheaf.{m}} (chart : Chart A) (identity : Host.{m})
    {code : Map Γ russellUniverse.{m}} (first next : MemberAt code)
    (coordinate : first.term.name.thenMap (universeRead code) = next.term.name.thenMap (universeRead code))
    (point : Γ.At d) {cube : A.At d}
    (observed : chart.Observes identity point (.member code first) cube) :
    chart.Observes identity point (.member code next) cube := by
  cases chart with
  | code => exact False.elim observed
  | member kan =>
    obtain ⟨converted, equation⟩ := observed
    refine ⟨converted, ?_⟩
    have names := name_transport (identity.sound converted) (member_name_eq first next coordinate)
    exact (congrArg (fun map => (SignatureInferredResultRealization.projection kan Γ).apply (map.apply point)) names).symm.trans equation

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
  {sorts : Names SortLabel J.Obj} (header : Table.Checked sorts table)
  {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y)
  (config : Configuration header.interleaved Y)
  (localCompiler : SignatureUnifiedSurface.LocalCompiler.{m}) (full : FullTarget rows (domains.templates C))

theorem configured_member_coherence {Γ : Context.{m}} :
    MemberChartCoherence header (SignatureConstructorObservation.environment rows config localCompiler full) (Γ := Γ) := by
  intro code first next i d cube same observed
  obtain ⟨point, found, reading⟩ := observed
  exact ⟨point, found, chart_observes_congr (config.chart i) localCompiler.identity first next same point reading⟩

end Observations

section Replay

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {Γ : Context.{u}} {lexical : SignatureCompleteSignature.Locals Γ}

set_option hygiene false in
local notation "Check" => SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output Γ lexical

/-- Once exact function reading supplies the small section, the source
    checker substitutes precisely the argument returned by the host. -/
theorem source_apply_iff (sectionValue : SmallExternalSection external Γ)
    {function : SignatureCompleteTerms.Raw registry} {token : Nat} {result : Value Γ}
    (found : Check function = some sectionValue.native) :
    Check (.externalApply function token) = some result ↔
      ∃ argument : sectionValue.Argument,
        external.argument Γ sectionValue.head.product.domain token = some argument ∧ result = sectionValue.instantiate argument := by
  rw [SignatureCompleteTerms.elaborateWithOutput, found]
  change SignatureSymbolicClosures.nativeSmallApply external sectionValue.native token = some result ↔ _
  exact sectionValue.applies token result

theorem source_application_chart (sectionValue : SmallExternalSection external Γ)
    {function : SignatureCompleteTerms.Raw registry} {token : Nat} {result : Value Γ}
    (found : Check function = some sectionValue.native) (applied : Check (.externalApply function token) = some result) :
    ∃ argument : sectionValue.Argument, external.argument Γ sectionValue.head.product.domain token = some argument ∧
      ErasesAt result (resultCode sectionValue.head argument) (resultCoordinate sectionValue.head sectionValue.function argument) := by
  obtain ⟨argument, selected, rfl⟩ := (source_apply_iff sectionValue found).mp applied
  exact ⟨argument, selected, application_chart sectionValue.head sectionValue.function argument⟩

end Replay

section Captures

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
  {sorts : Names SortLabel J.Obj} (header : Table.Checked sorts table)
  {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  {Γ : Context.{u}} (external : SignatureExternalProducts.Host.{u})
  {source target : DemandScope.{m,m,m} J} (sourceNames : Names VarLabel source.Variable)
  (targetNames : Names VarLabel target.Variable) (entry : Assignment header targetNames source)
  {captured : source.Env Y} {current : target.Env Y}

/-- Typed symbolic substitution and the exact native instantiation
    retain the same observation in their respective scopes. -/
theorem cut_realizes_application {code : Map Γ russellUniverse.{u}} (head : ProductHead code)
    (function : MemberAt code) (argument : Argument head.product.domain)
    {i d} {cube : (Y.carrier i).At d} (body : Symbolic header sourceNames i d)
    (capture : Captures header targetNames entry rows captured current)
    (evaluates : DemandTerm.Eval rows captured (body.code.lower C) cube)
    (observed : (environment.host Γ).operand (head.apply function argument) cube) :
    Realizes header targetNames environment Γ current (cut header sourceNames targetNames entry body)
      (.core (head.apply function argument)) :=
  ⟨cube, cut_evaluates header sourceNames targetNames entry rows captured current body capture evaluates,
    head.apply function argument, rfl, observed⟩

variable (domain : Fibrant.{u+1,u} Γ) (code : Term Γ russellUniverse.{u}) (value : MemberAt code.name)

theorem constantApplication_denotes (coherent : MemberChartCoherence header environment (Γ := Γ))
    (argument : Argument domain) {i d} {cube : (Y.carrier i).At d}
    (observed : (environment.host Γ).operand (.member code.name value) cube) :
    Denotes header environment (.core ((constantHead domain code).apply (constantFunction domain code value) argument)) cube := by
  obtain ⟨result, erase, same⟩ := constantApplication_chart domain code value argument
  exact ⟨.member code.name result, erase, coherent value result same.symm observed⟩

/-- A constant small product is a closure over the original retained
    assignment, with the same body for every token its host accepts. -/
def constantSection (resolves : external.product Γ (constantProduct domain code).form.name = some (constantHead domain code)) :
    SmallExternalSection external Γ where
  code := (constantProduct domain code).form.name
  function := constantFunction domain code value
  native := .core (.member (constantProduct domain code).form.name (constantFunction domain code value))
  erased := rfl
  head := constantHead domain code
  resolves := resolves

variable (available : Nat → Prop) (slot : source.Variable) (token : VarLabel) (named : sourceNames.denotes token slot)

def constantProjection : Closure header targetNames :=
  .capture (Template.externalSmall available (fun _ _ => .ordinary (Symbolic.ofVariable token slot named))) entry

theorem constantProjection_steps {index : Nat} (chosen : available index) :
    Closure.ExternalSmall (constantProjection header sourceNames targetNames entry available slot token named) index
      (.capture (.ordinary (Symbolic.ofVariable token slot named)) entry) :=
  .step entry chosen

theorem constantProjection_readback :
    (Closure.capture (.ordinary (Symbolic.ofVariable token slot named)) entry).readback =
      some ⟨source.sort slot, source.cube slot, entry slot⟩ := by
  change some (⟨source.sort slot, source.cube slot, cut header sourceNames targetNames entry
    (Symbolic.ofVariable token slot named)⟩ : SignatureIntrinsicBoundaries.Local header targetNames) = _
  rw [SignatureSymbolicClosures.cut_variable]

theorem constantProjection_interprets (coherent : MemberChartCoherence header environment (Γ := Γ))
    (capture : Captures header targetNames entry rows captured current)
    (resolves : external.product Γ (constantProduct domain code).form.name = some (constantHead domain code))
    (observed : (environment.host Γ).operand (.member code.name value) (captured slot)) :
    Closure.Interprets header targetNames environment external Γ current
      (constantProjection header sourceNames targetNames entry available slot token named)
      (constantSection external domain code value resolves).native := by
  refine ⟨captured, capture, constantSection external domain code value resolves, rfl, ?_⟩
  intro _ _ argument _
  exact ⟨captured slot, .var slot, constantApplication_denotes header environment domain code value coherent argument observed⟩

end Captures

end

end NatCubical.Glue.Sections.SignatureSmallExternalClosureSemantics
