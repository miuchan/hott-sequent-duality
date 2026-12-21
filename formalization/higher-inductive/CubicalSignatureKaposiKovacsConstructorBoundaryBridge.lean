import CubicalSignatureGeneratedProfiles
import CubicalSignatureLexicalGuardSemantics
import CubicalSignatureKaposiKovacsDeclarativeTelescope
import CubicalSignatureKaposiKovacsDisplayedProductRecursion

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsConstructorBoundaryBridge

open SignatureSurface (MemberAt Term)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host RawTerm Scope)
open SignatureKaposiKovacsDeclarativeFormations (CodeView ChecksMember member_read_exact)
open SignatureKaposiKovacsDeclarativeProvenance (Derives elaborate_iff)
open SignatureKaposiKovacsDeclarativeTelescope (TypeDerives code_iff)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.GeneratedProfiles (CodeRef CellType)

universe u m

variable {SortLabel VarLabel : Type m} {host : Host.{u}} {scope : Scope.{u}}

/-- A symbolic result follows the written small identity nesting. The code
    reference of a lexical variable comes from its declared sort or argument
    classification, and each boundary is the original written term. -/
def resultSource (classify : Nat → Option (CodeRef SortLabel VarLabel)) :
    RawTerm → Option (CellType SortLabel VarLabel RawTerm)
  | .variable slot => (classify slot).map .decode
  | .memberIdentity domain first next => (resultSource classify domain).map fun base => .identity base first next
  | _ => none

def annotationAt : RawTerm → Nat → Option RawTerm
  | .memberIdentity domain _ _, 0 => some domain
  | .memberIdentity domain _ _, index + 1 => annotationAt domain index
  | _, _ => none

/-- The endpoint is the full native member at the original written
    code, after the host's actual conversion. -/
structure Endpoint (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm)
    (domain : Term scope.total russellUniverse.{u}) where
  value : Value scope.total
  member : MemberAt domain.name
  derives : Derives host scope source value
  fits : ChecksMember host domain value member

theorem Endpoint.checked {source : RawTerm} {domain : Term scope.total russellUniverse.{u}}
    (endpoint : Endpoint host scope source domain) :
    (RawTerm.elaborate host scope source).bind (host.atMember domain) = some endpoint.member :=
  (member_read_exact host scope).mpr ⟨endpoint.value, elaborate_iff.mpr endpoint.derives, endpoint.fits⟩

theorem Endpoint.selected {source : RawTerm} {domain : Term scope.total russellUniverse.{u}}
    {member : MemberAt domain.name} (found : (RawTerm.elaborate host scope source).bind (host.atMember domain) = some member) :
    ∃ endpoint : Endpoint host scope source domain, endpoint.member = member := by
  obtain ⟨value, read, typed⟩ := (member_read_exact host scope).mp found
  exact ⟨⟨value, member, elaborate_iff.mp read, typed⟩, rfl⟩

/-- Result readback relates a symbolic cell to the actual independent
    native check. The original signed endpoints are separately typed in
    every visible identity layer. -/
inductive Result (host : Host.{u}) (scope : Scope.{u}) (classify : Nat → Option (CodeRef SortLabel VarLabel)) :
    RawTerm → Term scope.total russellUniverse.{u} → CellType SortLabel VarLabel RawTerm → Prop where
  | variableCode {slot : Nat} {ref : CodeRef SortLabel VarLabel} {value : Value scope.total}
      {code : Term scope.total russellUniverse.{u}} :
      classify slot = some ref → Derives host scope (.variable slot) value → CodeView value code →
      Result host scope classify (.variable slot) code (.decode ref)
  | identity {domain first next : RawTerm} {code : Term scope.total russellUniverse.{u}}
      {base : CellType SortLabel VarLabel RawTerm} :
      Result host scope classify domain code base →
      (lower : Endpoint host scope first code) → (upper : Endpoint host scope next code) →
      Result host scope classify (.memberIdentity domain first next)
        (Term.named (SignatureSurface.Binding.memberMeaning lower.member upper.member).code) (.identity base first next)

theorem Result.native {classify : Nat → Option (CodeRef SortLabel VarLabel)}
    {source : RawTerm} {code : Term scope.total russellUniverse.{u}} {symbolic : CellType SortLabel VarLabel RawTerm}
    (checked : Result host scope classify source code symbolic) : RawTerm.code host scope source = some code := by
  induction checked with
  | variableCode _ derives view => exact code_iff.mpr ⟨_, derives, view⟩
  | identity _ lower upper domain =>
    apply code_iff.mpr
    refine ⟨_, elaborate_iff.mp ?_, .core _⟩
    exact (RawTerm.member_identity_iff host scope _ _ _ _).mpr
      ⟨_, domain, lower.member, upper.member, lower.checked, upper.checked, rfl⟩

theorem Result.symbolic {classify : Nat → Option (CodeRef SortLabel VarLabel)}
    {source : RawTerm} {code : Term scope.total russellUniverse.{u}} {symbolic : CellType SortLabel VarLabel RawTerm}
    (checked : Result host scope classify source code symbolic) : resultSource classify source = some symbolic := by
  induction checked with
  | variableCode named _ _ => simp only [resultSource, named, Option.map_some]
  | identity _ _ _ root => simp only [resultSource, root, Option.map_some]

/-- These source results form the actual decoded constructor type. -/
theorem Result.formation {classify : Nat → Option (CodeRef SortLabel VarLabel)}
    {source : RawTerm} {code : Term scope.total russellUniverse.{u}} {symbolic : CellType SortLabel VarLabel RawTerm}
    (checked : Result host scope classify source code symbolic) :
    TypeDerives host scope (.decode source) (.decoded code) := by
  obtain ⟨_, derived, view⟩ := code_iff.mp checked.native
  exact .decoded derived view

theorem result_exact {classify : Nat → Option (CodeRef SortLabel VarLabel)}
    {source : RawTerm} {code : Term scope.total russellUniverse.{u}} {symbolic : CellType SortLabel VarLabel RawTerm} :
    Result host scope classify source code symbolic ↔
      RawTerm.code host scope source = some code ∧ resultSource classify source = some symbolic := by
  refine ⟨fun read => ⟨read.native, read.symbolic⟩, ?_⟩
  induction source generalizing code symbolic with
  | «variable» slot =>
    rintro ⟨native, found⟩
    obtain ⟨ref, named, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨value, typed, view⟩ := code_iff.mp native
    exact .variableCode named typed view
  | memberIdentity domain first next hypothesis _ _ =>
    rintro ⟨native, found⟩
    obtain ⟨base, symbol, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨actual, actualRead, view⟩ := code_iff.mp native
    obtain ⟨domainCode, domainRead, lower, upper, lowerRead, upperRead, rfl⟩ :=
      (RawTerm.member_identity_iff host scope domain first next actual).mp (elaborate_iff.mpr actualRead)
    have exactCode : Term.named (SignatureSurface.Binding.memberMeaning lower upper).code = code :=
      Option.some.inj (CodeView.exact.mp view)
    subst code
    obtain ⟨left, rfl⟩ := Endpoint.selected lowerRead
    obtain ⟨right, rfl⟩ := Endpoint.selected upperRead
    exact .identity (hypothesis ⟨domainRead, symbol⟩) left right
  | _ =>
    rintro ⟨_, impossible⟩
    cases impossible

/-- Every symbolic signed face returns the exact checked original
    member at that layer's original native annotation. -/
theorem Result.endpoint {classify : Nat → Option (CodeRef SortLabel VarLabel)}
    {source : RawTerm} {code : Term scope.total russellUniverse.{u}} {symbolic : CellType SortLabel VarLabel RawTerm}
    (checked : Result host scope classify source code symbolic) (layer : Fin symbolic.identityDepth) (side : Bool) :
    ∃ (annotation : RawTerm) (domain : Term scope.total russellUniverse.{u}),
      annotationAt source layer.val = some annotation ∧ RawTerm.code host scope annotation = some domain ∧
        Nonempty (Endpoint host scope (symbolic.endpointAt layer side) domain) := by
  induction checked with
  | variableCode => exact (Nat.not_lt_zero _ layer.isLt).elim
  | identity root lower upper ih =>
    obtain ⟨index, inRange⟩ := layer
    cases index with
    | zero =>
      rw [CellType.endpointAt_outer]
      cases side
      · exact ⟨_, _, rfl, root.native, ⟨lower⟩⟩
      · exact ⟨_, _, rfl, root.native, ⟨upper⟩⟩
    | succ index =>
      exact ih ⟨index, Nat.lt_of_succ_lt_succ inRange⟩

section CheckedProfile

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named (Names)
open PrincipalMatching.DecodedConstructors.ProfileCompiler (Prefix Table)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.GeneratedProfiles (ConstructorTable)

variable {J : SortCategory.{m,m}} {Token Root RootLabel : Type m} {sorts : Names SortLabel J.Obj}

/-- Link the original checked native result to the exact selected constructor
    instance, retaining its declared sort, actual retained input scope and
    dimension increment from the visible identity layers. -/
theorem Result.checked_profile
    (constructors : ConstructorTable SortLabel VarLabel Token Root RootLabel RawTerm)
    (header : Table.Checked sorts constructors.table) (operation : header.signature.Operation)
    {classify : Nat → Option (CodeRef SortLabel VarLabel)}
    {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (checked : Result host scope classify source code (constructors.resultAt (header.rawOperation operation))) :
    let symbolic := constructors.resultAt (header.rawOperation operation)
    let head := header.signature.head operation
    TypeDerives host scope (.decode source) (.decoded code) ∧
      ∃ (S : Type m) (names : Names VarLabel S) (site : Prefix J S),
        site.arity = head.inputs ∧ symbolic.Reads sorts names site (head.sort, head.cube) ∧
        ∃ baseDepth, (CellType.decode symbolic.code : CellType SortLabel VarLabel RawTerm).Reads sorts names site
          (head.sort, baseDepth) ∧ head.cube = baseDepth + symbolic.identityDepth := by
  dsimp only
  obtain ⟨S, names, site, fits, read⟩ := constructors.checked_result header operation
  exact ⟨checked.formation, S, names, site, fits, read, CellType.identity_grade _ _ _ read⟩

end CheckedProfile

section TypePresentation

open SignatureKaposiKovacsSyntax (RawType)
open SignatureCompleteSignature (TypeHost)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDeclarativeTelescope (type_elaborate_iff)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)

universe v

variable {TermSyntax : Type v}

/-- The guard compiler's lexical type uses the same binders and code
    occurrences as the checked two-zone type. -/
def lexicalType (translate : RawTerm → TermSyntax) : RawType → SignatureLargeFormations.Raw TermSyntax
  | .typeUniverse => .typeUniverse
  | .decode source => .decode (translate source)
  | .codeIdentity first next => .codeIdentity (translate first) (translate next)
  | .positiveProduct source body => .inductiveProduct (translate source) (lexicalType translate body)
  | .externalProduct token body => .externalProduct token (lexicalType translate body)

variable (lexical : TypeHost.{u,v} TermSyntax) (translate : RawTerm → TermSyntax)

/-- Only the primitive code reads and the pulled external queries
    need to agree, in the actual opened scopes of the recipe. -/
def TypeAgrees : ∀ {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total},
    Recipe host scope written formed → Prop
  | _, _, _, .universeType _ => True
  | scope, _, _, .decoded (token := source) (code := code) _ =>
    lexical.code scope.total scope.locals (translate source) = some code
  | scope, _, _, .identity (first := first) (next := next) (a := a) (b := b) _ _ =>
    lexical.code scope.total scope.locals (translate first) = some a ∧
      lexical.code scope.total scope.locals (translate next) = some b
  | scope, _, _, .positive (token := source) (code := code) _ tail =>
    lexical.code scope.total scope.locals (translate source) = some code ∧ TypeAgrees tail
  | scope, _, _, .external (token := token) (domain := domain) _ tail =>
    lexical.external scope.total token = some (domain.reindex scope.parameters) ∧ TypeAgrees tail

theorem typeAgrees_lexical {written : RawType} {formed : TypeForm scope.total}
    (recipe : Recipe host scope written formed) (agreement : TypeAgrees lexical translate recipe) :
    SignatureCompleteSignature.Types.Derives lexical scope.total scope.locals (lexicalType translate written) formed := by
  induction recipe with
  | universeType => exact .universeType _ _
  | decoded => exact .decode agreement
  | identity => exact .identity agreement.1 agreement.2
  | positive _ _ ih => exact .inductiveProduct agreement.1 (ih agreement.2)
  | external _ _ ih => exact .externalProduct agreement.1 (ih agreement.2)

noncomputable def checkedTypeRecipe {written : RawType} {formed : TypeForm scope.total}
    (checked : TypeDerives host scope written formed) : Recipe host scope written formed :=
  Recipe.ofDerives ((RawType.elaborate_iff host).mp (type_elaborate_iff.mpr checked))

theorem checkedType_lexical {written : RawType} {formed : TypeForm scope.total}
    (checked : TypeDerives host scope written formed)
    (agrees : TypeAgrees lexical translate (checkedTypeRecipe checked)) :
    SignatureCompleteSignature.Types.Derives lexical scope.total scope.locals (lexicalType translate written) formed :=
  typeAgrees_lexical lexical translate (checkedTypeRecipe checked) agrees

end TypePresentation

end NatCubical.Glue.Sections.SignatureKaposiKovacsConstructorBoundaryBridge

namespace NatCubical.Glue.Sections.SignatureIntrinsicBoundaries

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureIdentityCompiler (Context)
open SignatureCompleteSignature (Locals TypeHost)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLexicalGuardCertification (Declaration Checked)

universe u v m

noncomputable section

private theorem collect_available {I : Type m} {A : I → Type (m+1)} (attempt : (index : I) → Option (A index))
    (each : ∀ index, (attempt index).isSome) :
    (DeclarativeRaw.Named.Assembly.collect Assembly.classical attempt).isSome := by
  let selected (index : I) := (attempt index).get (each index)
  exact Option.isSome_of_eq_some (DeclarativeRaw.Named.Assembly.collect_of_exact Assembly.classical
    Assembly.classical_complete selected fun index => (Option.some_get (each index)).symm)

section Local

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  {header : Table.Checked sorts table} {registry : HeadResolution.Registry header.interleaved}
  (heads : HeadNames header registry)

/-- An independently typed boundary clause agrees with the indicated
    structural sort and cube dimension. -/
abbrev ClauseReady {scope : DemandScope.{m,m,m} J} {variables : Names VarLabel scope.Variable}
    (clause : Clause header variables registry) (sort : J.Obj) (dimension : Nat) : Prop :=
  Nonempty (SignatureIntrinsicBoundaries.Checked header variables registry heads
    clause.extension clause.locals clause.source sort dimension)

abbrev DomainReady {prior : Arity J} {names : Names VarLabel prior.scope.Variable}
    (field : DomainClause header registry prior names) : Prop :=
  ClauseReady heads field.expected field.parent field.dimension

theorem domainReady_iff {prior : Arity J} {names : Names VarLabel prior.scope.Variable}
    (field : DomainClause header registry prior names) :
    DomainReady heads field ↔ (field.lower heads).isSome := by
  unfold DomainClause.lower
  rw [Option.isSome_map]
  exact (field.expected.check_iff heads _ _).symm

/-- Each constrained slot is typed over the preceding named slots.
    An unconstrained input adds no symbolic premise. -/
def DomainsReady : ∀ {layout arity} {fit : Layout.Fits J layout arity}, Domains header registry fit → Prop
  | _, _, _, .empty => True
  | _, _, _, .extend earlier _ fields =>
    DomainsReady earlier ∧ ∀ index field, fields index = some field → DomainReady heads field

theorem domainsReady_iff {layout arity} {fit : Layout.Fits J layout arity}
    (domains : Domains header registry fit) :
    DomainsReady heads domains ↔ (domains.lower heads).isSome := by
  induction domains with
  | empty => simp only [DomainsReady, Domains.lower, Option.isSome_some]
  | extend earlier names fields ih =>
    constructor
    · rintro ⟨prior, each⟩
      obtain ⟨earlierRead, seenEarlier⟩ := Option.isSome_iff_exists.mp (ih.mp prior)
      have fieldReads (index) : (match fields index with
          | none => some none
          | some field => (field.lower heads).map some).isSome := by
        cases chosen : fields index with
        | none => rfl
        | some field => simpa using (domainReady_iff heads field).mp (each index field chosen)
      obtain ⟨selected, seen⟩ := Option.isSome_iff_exists.mp (collect_available _ fieldReads)
      exact Option.isSome_of_eq_some (show Domains.lower heads (.extend earlier names fields) =
          some (.extend earlierRead names selected) by
        exact Option.bind_eq_some_iff.mpr ⟨earlierRead, seenEarlier,
          Option.bind_eq_some_iff.mpr ⟨selected, seen, rfl⟩⟩)
    · intro read
      obtain ⟨actual, selected⟩ := Option.isSome_iff_exists.mp read
      obtain ⟨prior, next, _, earlierAt, each⟩ := Domains.lower_exact heads earlier names fields selected
      refine ⟨ih.mpr (Option.isSome_of_eq_some earlierAt), ?_⟩
      intro index field found
      have lowered := each index
      rw [found] at lowered
      change (field.lower heads).map some = some (next index) at lowered
      exact (domainReady_iff heads field).mpr (by
        rw [← Option.isSome_map (f := some), lowered]
        rfl)

/-- The index clause is read at the actual named constructor. -/
def EquationReady {sort : J.Obj} {dimension : Nat} (equation : Equation header registry sort dimension) : Prop :=
  ∃ reference, header.names.read equation.subject = some reference ∧
    ClauseReady heads (equation.rhs reference) sort dimension

theorem equationReady_iff {sort : J.Obj} {dimension : Nat} (equation : Equation header registry sort dimension) :
    EquationReady heads equation ↔ (equation.lower heads).isSome := by
  unfold EquationReady Equation.lower
  cases reached : header.names.read equation.subject with
  | none => simp
  | some reference =>
    constructor
    · rintro ⟨other, eq, typed⟩
      cases Option.some.inj eq
      simpa only [Option.isSome_map] using ((equation.rhs reference).check_iff heads sort dimension).mpr typed
    · intro lowered
      simp only [Option.isSome_map] at lowered
      exact ⟨reference, rfl, ((equation.rhs reference).check_iff heads sort dimension).mp lowered⟩

/-- Both written signs must be supported in the actual resolved input scope. -/
def CellReady (cell : Cell header registry) : Prop :=
  ∃ reference, header.names.read cell.subject = some reference ∧
    ∀ side, ClauseReady heads (cell.endpoint reference side) (header.signature.head reference.val).sort cell.dimension

theorem cellReady_iff (cell : Cell header registry) :
    CellReady heads cell ↔ (cell.lower heads).isSome := by
  constructor
  · rintro ⟨reference, found, sides⟩
    unfold Cell.lower Cell.checkEndpoints
    rw [found, Option.isSome_map]
    apply collect_available
    intro side
    exact ((cell.endpoint reference side.down).check_iff heads _ _).mpr (sides side.down)
  · intro read
    obtain ⟨selected, found⟩ := Option.isSome_iff_exists.mp read
    obtain ⟨reference, refAt, checked, _, _, each⟩ := cell.lower_exact heads found
    exact ⟨reference, refAt, fun side =>
      ((cell.endpoint reference side).check_iff heads _ _).mp (Option.isSome_of_eq_some (each side))⟩

/-- A declared index term retains its actual independently checked native
    member. The interpretation of its spelling as a named clause is an
    explicit local representation, rather than a root compiler condition. -/
theorem domainReady_from_native {nativeHost : SignatureKaposiKovacsSyntax.Host.{u}}
    {nativeScope : SignatureKaposiKovacsSyntax.Scope.{u}} {prior : Arity J}
    {names : Names VarLabel prior.scope.Variable} (field : DomainClause header registry prior names)
    {written : SignatureKaposiKovacsSyntax.RawTerm}
    {domain : SignatureSurface.Term nativeScope.total russellUniverse.{u}}
    (endpoint : SignatureKaposiKovacsConstructorBoundaryBridge.Endpoint nativeHost nativeScope written domain)
    (translate : SignatureKaposiKovacsSyntax.RawTerm → SignatureCompleteTerms.Raw registry)
    (spelling : field.expected.source = translate written)
    (represent : SignatureKaposiKovacsConstructorBoundaryBridge.Endpoint nativeHost nativeScope written domain →
      Nonempty (SignatureIntrinsicBoundaries.Checked header names registry heads field.expected.extension field.expected.locals
        (translate written) field.parent field.dimension)) :
    DomainReady heads field := by
  change ClauseReady heads field.expected field.parent field.dimension
  unfold ClauseReady
  rw [spelling]
  exact represent endpoint

/-- The observation and named subject of a result index come from the
    checked structural frame; the original written RHS comes from its
    native declaration. -/
theorem equationReady_from_native {nativeHost : SignatureKaposiKovacsSyntax.Host.{u}}
    {nativeScope : SignatureKaposiKovacsSyntax.Scope.{u}} {sort : J.Obj} {dimension : Nat}
    (equation : Equation header registry sort dimension) (reference : header.names.Reference equation.subject)
    (selected : header.names.read equation.subject = some reference)
    {written : SignatureKaposiKovacsSyntax.RawTerm}
    {domain : SignatureSurface.Term nativeScope.total russellUniverse.{u}}
    (endpoint : SignatureKaposiKovacsConstructorBoundaryBridge.Endpoint nativeHost nativeScope written domain)
    (translate : SignatureKaposiKovacsSyntax.RawTerm → SignatureCompleteTerms.Raw registry)
    (spelling : (equation.rhs reference).source = translate written)
    (represent : SignatureKaposiKovacsConstructorBoundaryBridge.Endpoint nativeHost nativeScope written domain →
      Nonempty (SignatureIntrinsicBoundaries.Checked header
        ((header.inputFit reference.val).bindings (equation.names (header.rawReference reference))) registry heads
        (equation.rhs reference).extension (equation.rhs reference).locals (translate written) sort dimension)) :
    EquationReady heads equation := by
  refine ⟨reference, selected, ?_⟩
  unfold ClauseReady
  rw [spelling]
  exact represent endpoint

open SignatureKaposiKovacsConstructorBoundaryBridge (Result Endpoint annotationAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.GeneratedProfiles (CodeRef CellType)

/-- Both signed clauses of a selected identity layer receive the real native
    endpoint judgment obtained from the checked constructor result. -/
theorem cellReady_from_result {nativeHost : SignatureKaposiKovacsSyntax.Host.{u}}
    {nativeScope : SignatureKaposiKovacsSyntax.Scope.{u}}
    {classify : Nat → Option (CodeRef SortLabel VarLabel)}
    {written : SignatureKaposiKovacsSyntax.RawTerm}
    {code : SignatureSurface.Term nativeScope.total russellUniverse.{u}}
    {symbolic : CellType SortLabel VarLabel SignatureKaposiKovacsSyntax.RawTerm}
    (checked : Result nativeHost nativeScope classify written code symbolic) (layer : Fin symbolic.identityDepth)
    (cell : Cell header registry) (reference : header.names.Reference cell.subject)
    (selected : header.names.read cell.subject = some reference)
    (translate : SignatureKaposiKovacsSyntax.RawTerm → SignatureCompleteTerms.Raw registry)
    (spelling : ∀ side, (cell.endpoint reference side).source = translate (symbolic.endpointAt layer side))
    (represent : ∀ side (annotation : SignatureKaposiKovacsSyntax.RawTerm)
      (domain : SignatureSurface.Term nativeScope.total russellUniverse.{u}),
      annotationAt written layer.val = some annotation →
      SignatureKaposiKovacsSyntax.RawTerm.code nativeHost nativeScope annotation = some domain →
      Endpoint nativeHost nativeScope (symbolic.endpointAt layer side) domain →
      Nonempty (SignatureIntrinsicBoundaries.Checked header
        ((header.inputFit reference.val).bindings (cell.names (header.rawReference reference))) registry heads
        (cell.endpoint reference side).extension (cell.endpoint reference side).locals
        (translate (symbolic.endpointAt layer side)) (header.signature.head reference.val).sort cell.dimension)) :
    CellReady heads cell := by
  refine ⟨reference, selected, ?_⟩
  intro side
  obtain ⟨annotation, domain, origin, native, ⟨endpoint⟩⟩ := checked.endpoint layer side
  unfold ClauseReady
  rw [spelling side]
  exact represent side annotation domain origin native endpoint

end Local

section Append

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (source : AppendSource earlier)

/-- Admission before the raw guard pass consists of independent typed
    input clauses, index clauses and both signed endpoints. -/
structure PointwiseReady : Prop where
  arguments : ∀ op, DomainsReady source.heads (source.arguments op)
  index : ∀ law : source.IndexKey, EquationReady source.heads (source.index law.2.2)
  identity : ∀ cell, CellReady source.heads (source.identity cell)

def PointwiseReady.selected (read : PointwiseReady source) : source.Accepted :=
  let argsAt := fun op => (domainsReady_iff source.heads (source.arguments op)).mp (read.arguments op)
  let indexAt := fun law : source.IndexKey => (equationReady_iff source.heads (source.index law.2.2)).mp (read.index law)
  let cellAt := fun cell => (cellReady_iff source.heads (source.identity cell)).mp (read.identity cell)
  ⟨fun op => ((source.arguments op).lower source.heads).get (argsAt op),
    fun law => ((source.index law.2.2).lower source.heads).get (indexAt law),
    fun cell => ((source.identity cell).lower source.heads).get (cellAt cell),
    fun op => (Option.some_get (argsAt op)).symm, fun law => (Option.some_get (indexAt law)).symm,
    fun cell => (Option.some_get (cellAt cell)).symm⟩

theorem PointwiseReady.replay (read : PointwiseReady source) :
    source.lower = some (read.selected source).request :=
  source.lower_exact.mpr ⟨_, rfl⟩

theorem pointwiseReady_iff :
    PointwiseReady source ↔ source.check.isSome := by
  constructor
  · intro read
    exact Option.isSome_of_eq_some (read.selected source).replay
  · intro read
    let selected := source.check.get read
    exact ⟨fun op => (domainsReady_iff source.heads _).mpr (Option.isSome_of_eq_some (selected.argumentsExact op)),
      fun law => (equationReady_iff source.heads _).mpr (Option.isSome_of_eq_some (selected.indexExact law)),
      fun cell => (cellReady_iff source.heads _).mpr (Option.isSome_of_eq_some (selected.identityExact cell))⟩

/-- The local symbolic evidence and the new, independent guard
    checks produce an actual one-step extension. -/
def PointwiseReady.appendStep (read : PointwiseReady source)
    (guards : (read.selected source).request.Evidence) : AdaptiveSequential.Step earlier :=
  ⟨(read.selected source).request, guards⟩

theorem PointwiseReady.admits (read : PointwiseReady source)
    (guards : (read.selected source).request.Evidence) :
    source.lower = some (read.selected source).request ∧
      (read.selected source).request.admit = some guards :=
  ⟨read.replay source, (read.selected source).request.admit_replay guards⟩

variable {TermSyntax : Type v} (host : TypeHost.{u,v} TermSyntax)
  {Γ : Context.{u}} {locals : Locals Γ}

set_option hygiene false in
local notation "Written" => Declaration TermSyntax
  (BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token))

/-- At an actual checked declaration, pointwise symbolic reads and
    independently checked added guards build the exact accepted trace. -/
def acceptedSingleton (decl : Written) {formed : TypeForm Γ}
    (native : SignatureCompleteSignature.Types.Derives host Γ locals decl.type formed)
    (selected : decl.binder Γ locals formed earlier = some source) (read : PointwiseReady source)
    (guards : (read.selected source).request.Evidence) :
    SignatureLexicalGuardCertification.Checked host lowerer Γ locals earlier [decl] :=
  let request := (read.selected source).request
  let lowered : lowerer Γ locals decl formed earlier = some request :=
    lowerer_exact.mpr ⟨source, selected, read.selected source, rfl⟩
  ⟨request.next guards, _, .extend formed native request lowered guards .empty⟩

theorem singleton_compiles (decl : Written) {formed : TypeForm Γ}
    (native : SignatureCompleteSignature.Types.Derives host Γ locals decl.type formed)
    (selected : decl.binder Γ locals formed earlier = some source) (read : PointwiseReady source)
    (guards : (read.selected source).request.Evidence) {X : Diagram.{m,m,m} J} (seed : earlier.Rows X) :
    let checked := acceptedSingleton source host decl native selected read guards
    compileWithIntrinsicBodies host Γ locals earlier [decl] seed = some ⟨checked, checked.freeModel seed⟩ :=
  SignatureLexicalGuardCertification.compileFree_iff seed _ _ |>.mpr rfl

/-- The generated model is strictly initial among full, separated
    targets under the original assigned seed rows. -/
theorem singleton_initial (decl : Written) {formed : TypeForm Γ}
    (native : SignatureCompleteSignature.Types.Derives host Γ locals decl.type formed)
    (selected : decl.binder Γ locals formed earlier = some source) (read : PointwiseReady source)
    (guards : (read.selected source).request.Evidence) {X Y : Diagram.{m,m,m} J} (seed : earlier.Rows X)
    (target : (acceptedSingleton source host decl native selected read guards).terminal.Rows Y)
    (full : (acceptedSingleton source host decl native selected read guards).terminal.Full target)
    (separated : RowImage.Separated target)
    (given : RowImage.Strict seed ((acceptedSingleton source host decl native selected read guards).chain.reduct target)) :
    let checked := acceptedSingleton source host decl native selected read guards
    ∃ extension : RowImage.Strict (checked.freeModel seed).rows target,
      (checked.freeUnit seed).thenMap (checked.chain.restrictStrict extension) = given ∧
        ∀ other : RowImage.Strict (checked.freeModel seed).rows target,
          (checked.freeUnit seed).thenMap (checked.chain.restrictStrict other) = given → other = extension :=
  (acceptedSingleton source host decl native selected read guards).free_model_initial seed target full separated given

section NativeDeclaration

open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDeclarativeTelescope (TypeDerives)
open SignatureKaposiKovacsConstructorBoundaryBridge (lexicalType checkedTypeRecipe TypeAgrees checkedType_lexical)

variable {nativeHost : Host.{u}} {scope : Scope.{u}}
  (translate : RawTerm → TermSyntax) (binder : BinderSource.{m,u} (C := C) (sorts := sorts)
    (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token))

/-- Install a checked Kaposi–Kovács declaration in the actual lexical
    and adaptive trace after its local lexical and symbolic inputs agree. -/
def nativeSingleton {written : RawType} {formed : TypeForm scope.total}
    (native : TypeDerives nativeHost scope written formed)
    (agreement : TypeAgrees host translate (checkedTypeRecipe native))
    (selected : binder scope.total scope.locals formed earlier = some source)
    (read : PointwiseReady source) (guards : (read.selected source).request.Evidence) :
    SignatureLexicalGuardCertification.Checked host lowerer scope.total scope.locals earlier
      [⟨binder, lexicalType translate written⟩] :=
  acceptedSingleton source host ⟨binder, lexicalType translate written⟩
    (checkedType_lexical host translate native agreement) selected read guards

theorem nativeSingleton_compiles {written : RawType} {formed : TypeForm scope.total}
    (native : TypeDerives nativeHost scope written formed)
    (agreement : TypeAgrees host translate (checkedTypeRecipe native))
    (selected : binder scope.total scope.locals formed earlier = some source)
    (read : PointwiseReady source) (guards : (read.selected source).request.Evidence)
    {X : Diagram.{m,m,m} J} (seed : earlier.Rows X) :
    let checked := nativeSingleton source host translate binder native agreement selected read guards
    compileWithIntrinsicBodies host scope.total scope.locals earlier [⟨binder, lexicalType translate written⟩] seed =
      some ⟨checked, checked.freeModel seed⟩ :=
  singleton_compiles source host _ (checkedType_lexical host translate native agreement) selected read guards seed

end NativeDeclaration

end Append

end

end NatCubical.Glue.Sections.SignatureIntrinsicBoundaries
