import CubicalSignatureOutputDeclarationAppend

namespace NatCubical.Glue.Sections.SignatureNestedBasedMethod

open SignatureComputationScopes (State followWithOutput)
open SignatureGeneratedComputations
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationScope (locate locateComputation)
open SignatureGeneratedDeclarationProgram (DeclarationAddress)
open SignatureLexicalTypeClosure (Value)
open SignatureBasedJReplay (CheckedBetaWithOutput)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureLexicalBoundaryLowering (callArguments call_argument)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

noncomputable section

section Address

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (parent : Location current (registry := registry) written)
  {point motive : SignatureCompleteTerms.Raw registry} (child : Occurrence registry)
  (source : parent.source = .jBeta point motive child.raw)

/-- The direct method child inherits the declaration address and adds
    exactly the lexical beta-method edge. The child may be J or beta. -/
def methodLocation : Location current (registry := registry) written where
  root := parent.root
  declaration := parent.declaration
  source := child
  position := .descend (congrArg Occurrence.raw source ▸ parent.position) .betaMethod

end Address

section Lexical

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option hygiene false in
local notation "Locate" => locate registry environment external full supplier output

variable {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  {root point motive method : SignatureCompleteTerms.Raw registry} (initial : State.{u} Value)
  (declaration : DeclarationAddress written root)
  (parent : Position root (.jBeta point motive method))

/-- Entering the direct beta-method child leaves the actual lexical
    state found for the parent intact. -/
theorem locate_method_scope : Locate initial declaration (.descend parent .betaMethod) = Locate initial declaration parent := by
  unfold locate
  apply congrArg (Option.bind _)
  funext active
  rw [followWithOutput]
  cases followWithOutput registry environment external full supplier Adapter output active parent <;> rfl

variable {child : Occurrence registry}
  (parent' : Position root (.jBeta point motive child.raw)) (scope : State.{u} Value) {result : Value scope.context}
  (beta : CheckedBetaWithOutput registry environment external full supplier Adapter output scope.locals point motive child.raw result)

/-- Every successful parent computation supplies the actual method
    reading at the typed child path, with its original erased core. -/
theorem direct_method_checked
    (parentLocated : locateComputation registry environment external full supplier output
      (occurrence := .jBeta point motive child.raw) initial declaration parent' =
      some ⟨scope, ReadingWithOutput.computation beta⟩) :
    ∃ reading : ReadingWithOutput environment external full supplier Adapter output scope.locals child,
      locateComputation registry environment external full supplier output (occurrence := child)
        initial declaration (.descend parent' .betaMethod) = some ⟨scope, reading⟩ ∧
      reading.lexicalValue.eraseCore = some beta.inputs.methodValue := by
  obtain ⟨active, followed, native⟩ := Option.bind_eq_some_iff.mp parentLocated
  obtain ⟨_, _, exactParent⟩ := Option.map_eq_some_iff.mp native
  have sameScope : active = scope := congrArg Sigma.fst exactParent
  subst active
  have methodAt := beta.inputs.methodRead
  obtain ⟨value, valueAt, erased⟩ := Option.bind_eq_some_iff.mp methodAt
  have reading := readWithOutput_exact environment external full supplier Adapter output scope.locals child
  rw [valueAt] at reading
  obtain ⟨found, read, exactValue⟩ := Option.map_eq_some_iff.mp reading
  have atChild := (locate_method_scope registry environment external full supplier output initial declaration parent').trans followed
  exact ⟨found, Option.bind_eq_some_iff.mpr ⟨scope, atChild, by rw [read]; rfl⟩, by rw [exactValue]; exact erased⟩

/-- A separately selected child of this exact address reads the same
    core as the native parent method. -/
theorem direct_method_selected
    (parentLocated : locateComputation registry environment external full supplier output
      (occurrence := .jBeta point motive child.raw) initial declaration parent' =
      some ⟨scope, ReadingWithOutput.computation beta⟩)
    (selected : (state : State.{u} Value) × ReadingWithOutput environment external full supplier Adapter output state.locals child)
    (childLocated : locateComputation registry environment external full supplier output (occurrence := child)
      initial declaration (.descend parent' .betaMethod) = some selected) :
    ∃ childRead : ReadingWithOutput environment external full supplier Adapter output scope.locals child,
      selected = ⟨scope, childRead⟩ ∧ childRead.lexicalValue.eraseCore = some beta.inputs.methodValue := by
  obtain ⟨found, read, erased⟩ := direct_method_checked registry environment external full supplier output
    initial declaration parent' scope beta parentLocated
  exact ⟨found, Option.some.inj (childLocated.symm.trans read), erased⟩

end Lexical

section SelectedLocation

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows)
  (external : SignatureExternalProducts.Host.{u})
  (full : FullTarget current.rows (current.stage.written.domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (initial : State.{u} Value)
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (parent : Location current (registry := registry) written)
  {point motive : SignatureCompleteTerms.Raw registry} (child : Occurrence registry)
  (source : parent.source = .jBeta point motive child.raw)

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable (scope : State.{u} Value) {result : Value scope.context}
  (beta : CheckedBetaWithOutput registry environment external full supplier Adapter output scope.locals point motive child.raw result)

set_option hygiene false in
local notation "ChildLocation" => methodLocation current parent child source

/-- In the declaration API, the original and the extended `Location`
    replay in the very same lexical context, with the exact method core. -/
theorem methodLocation_checked
    (parentLocated : locateComputation registry environment external full supplier output
      initial parent.declaration parent.position =
      some ⟨scope, source.symm ▸ ReadingWithOutput.computation beta⟩) :
    ∃ reading : ReadingWithOutput environment external full supplier Adapter output scope.locals child,
      locateComputation registry environment external full supplier output initial
        (ChildLocation).declaration (ChildLocation).position = some ⟨scope, reading⟩ ∧
      reading.lexicalValue.eraseCore = some beta.inputs.methodValue := by
  rcases parent with ⟨root, declaration, original, position⟩
  cases source
  exact direct_method_checked registry environment external full supplier output initial declaration position scope beta parentLocated

theorem methodLocation_selected
    (parentLocated : locateComputation registry environment external full supplier output
      initial parent.declaration parent.position =
      some ⟨scope, source.symm ▸ ReadingWithOutput.computation beta⟩)
    (selected : (state : State.{u} Value) × ReadingWithOutput environment external full supplier Adapter output state.locals child)
    (childLocated : locateComputation registry environment external full supplier output initial
      (ChildLocation).declaration (ChildLocation).position = some selected) :
    ∃ reading : ReadingWithOutput environment external full supplier Adapter output scope.locals child,
      selected = ⟨scope, reading⟩ ∧ reading.lexicalValue.eraseCore = some beta.inputs.methodValue := by
  obtain ⟨reading, replay, erased⟩ := methodLocation_checked current environment external full supplier output
    initial parent child source scope beta parentLocated
  exact ⟨reading, Option.some.inj (childLocated.symm.trans replay), erased⟩

end SelectedLocation

section Generated

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} (header : Table.Checked sorts table)
  {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
  {name : Table.HeadName (RootLabel := Label) (Token := Token)} (reference : header.names.Reference name)

abbrev Operands := ∀ slot : (header.signature.head reference.val).inputs.scope.Variable,
  Symbolic header names ((header.signature.head reference.val).inputs.scope.sort slot)
    ((header.signature.head reference.val).inputs.scope.cube slot)

variable (operands : Operands (names := names) header reference)

/-- A generated call uses the checked header reference before any
    appended guard or row has been admitted. -/
def callAt : Symbolic header names (header.signature.head reference.val).sort (header.signature.head reference.val).cube where
  term := .call name (callArguments header reference fun slot => (operands slot).term)
  code := .apply reference.val fun slot => (operands slot).code
  read := .call reference fun slot => by
    change DeclarativeRaw.Named.Reads names
      ((callArguments header reference (fun slot => (operands slot).term) _ _).lower header) (operands slot).code
    rw [call_argument]
    exact (operands slot).read

end Generated

section ChildCall

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label Index : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} (before : Table.Checked sorts table)
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry) (child : Index)
  {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}

set_option hygiene false in
local notation "Expanded" => withCompanions sites

set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded before

set_option hygiene false in
local notation "Reference" => Allocated.appended_reference (Token := Token) Expanded before (.inl child)

variable (operands : Operands (names := names) (Joined) (Reference))

def generatedCall : Symbolic (Joined) names (sites child).resultSort (sites child).degree :=
  cast (congrArg (fun head : Head J => Symbolic (Joined) names head.sort head.cube)
    (Allocated.appended_head_exact (Token := Token) Expanded before (.inl child)))
    (callAt (Joined) (Reference) operands)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (domains : Signature.Domains (Joined).signature)
  (available : DemandTest ((Joined).signature.profile C) scope → Prop)

private theorem cast_head_licensed {first next : Head J} (same : first = next)
    (term : Symbolic (Joined) names first.sort first.cube) :
    (cast (congrArg (fun head : Head J => Symbolic (Joined) names head.sort head.cube) same) term).code.Licensed
      domains C available ↔ term.code.Licensed domains C available := by
  cases same
  rfl

/-- Result-grade transport preserves the exact guard obligation of the
    generated call at its pre-admission header address. -/
theorem generatedCall_licensed_iff :
    (generatedCall (Token := Token) before sites child operands).code.Licensed domains C available ↔
      (Signature.Code.apply (Reference).val fun slot => (operands slot).code).Licensed domains C available :=
  cast_head_licensed before sites domains available
    (Allocated.appended_head_exact (Token := Token) Expanded before (.inl child))
    (callAt (Joined) (Reference) operands)

end ChildCall

end

end NatCubical.Glue.Sections.SignatureNestedBasedMethod
