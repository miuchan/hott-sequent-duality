import CubicalSignatureNativePrefixCodeIdentitySource
import CubicalSignatureNativePrefixCodeLineLimits
import CubicalSignatureKaposiKovacsTerminalFields

namespace NatCubical.Glue.Sections.SignatureNativePrefixComputedCodeIdentitySource

open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeIdentitySource (Header bindLine)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLineLimits (PathReady extendedCarrier pathDiagram)
open SignatureNativeCodeLineGeometry (Realized changeIdentity)
open SignatureKaposiKovacsLargeGuardedFields (MatchingLine Graph codeIdentityLine codeIdentityLine_graph)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureKaposiKovacsTerminalFields (genericCodeLine generic_codeIdentity_reads)
open SignatureBoundUniverseReplay (namedCodeProof)
open ConstructorIdentityIntegration (NamedLine)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

section Checker

variable (host : Host.{u}) (scope : Scope.{u}) (first last : RawTerm)

/-- The two object names come from the actual raw term reader. -/
def readHeader : Option (Header host scope first last) :=
  match lower : RawTerm.code host scope first with
  | none => none
  | some code =>
    match upper : RawTerm.code host scope last with
    | none => none
    | some next => some ⟨code, next, lower, upper⟩

theorem readHeader_replays (header : Header host scope first last) : readHeader host scope first last = some header := by
  rcases header with ⟨firstCode, lastCode, lower, upper⟩
  unfold readHeader
  split
  · rename_i missing
    rw [lower] at missing
    cases missing
  · rename_i picked firstRead
    have equal := Option.some.inj (firstRead.symm.trans lower)
    subst picked
    split
    · rename_i missing
      rw [upper] at missing
      cases missing
    · rename_i picked lastRead
      have equal := Option.some.inj (lastRead.symm.trans upper)
      subst picked
      rfl

/-- Reading a header and forgetting its two readback proofs is exactly the
    original formation checker, including rejection of either operand. -/
theorem readHeader_checks :
    (readHeader host scope first last).map Header.type = RawType.elaborate host scope (.codeIdentity first last) := by
  unfold readHeader
  rw [RawType.elaborate]
  split
  · rename_i missing
    rw [missing]
    rfl
  · rename_i code lower
    conv => rhs; rw [lower]
    split
    · rename_i missing
      conv => rhs; simp only [Option.bind_eq_bind, Option.bind_some, missing, Option.bind_none]
      rfl
    · rename_i next upper
      conv => rhs; simp only [Option.bind_eq_bind, Option.bind_some, upper]
      rfl

variable {host scope} in
/-- A real code result of a positive cut can retain a checked code-identity
    eliminator at its written argument position. -/
theorem code_of_j_argument {fn point motive method endpoint proof : RawTerm}
    {chosen argument result : Value scope.total} {code : Term scope.total russellUniverse.{u}}
    (functionRead : RawTerm.elaborate host scope fn = some chosen)
    (argumentRead : RawTerm.elaborate host scope (.codeJ point motive method endpoint proof) = some argument)
    (applied : Value.positiveApply host.identity chosen argument = some result)
    (resultRead : Host.asCode result = some code) :
    RawTerm.code host scope (.positiveApply fn (.codeJ point motive method endpoint proof)) = some code := by
  have native := (RawTerm.positive_apply_iff host scope fn (.codeJ point motive method endpoint proof) result).mpr
    ⟨chosen, argument, functionRead, argumentRead, applied⟩
  change (RawTerm.elaborate host scope (.positiveApply fn (.codeJ point motive method endpoint proof))).bind Host.asCode = _
  rw [native]
  exact resultRead

end Checker

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} {host : Host.{u}} {first last : RawTerm} (site : Site P scope)

/-- Object-level interpretation is forced by the independently checked code
    and the original lexical chart, including the decoded Kan operations. -/
abbrev familyAt (code : Term scope.total russellUniverse.{u}) (X : C.Obj) :=
  Russell.decodeFibrant ((site.chart X).thenMap code.name)

/-- Interpreting old arrows requires fibre maps; their source and target
    families are supplied once. -/
structure FibreAction (shape : Shape P) (family : ∀ X, Fibrant.{u+1,u} (shape.space X)) where
  change : ∀ {X Y} (f : C.Hom X Y),
    FamilyMap (family X).family.projection (family Y).family.projection (shape.change f)
  map_id : ∀ X, (change (C.id X)).value = Map.identityMap (family X).family.total
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    (change (C.thenDo f g)).value = (change f).value.thenMap (change g).value

def FibreAction.endpoint {shape : Shape P} {family : ∀ X, Fibrant.{u+1,u} (shape.space X)}
    (action : FibreAction shape family) : Endpoint shape where
  family := family
  change := action.change
  map_id := action.map_id
  map_comp := action.map_comp

private def FibreAction.fromEndpoint {shape : Shape P} (entry : Endpoint shape) : FibreAction shape entry.family :=
  ⟨entry.change, entry.map_id, entry.map_comp⟩

private theorem FibreAction.endpoint_transport {shape : Shape P} (entry : Endpoint shape)
    {family : ∀ X, Fibrant.{u+1,u} (shape.space X)} (same : entry.family = family) :
    (same ▸ fromEndpoint entry : FibreAction shape family).endpoint = entry := by
  cases same
  cases entry
  rfl

/-- A source action supplies maps only over the computed lexical families. -/
abbrev Action (code : Term scope.total russellUniverse.{u}) := FibreAction site.input (familyAt site code)

variable {site} in
abbrev Action.endpoint {code : Term scope.total russellUniverse.{u}} (action : Action site code) :=
  FibreAction.endpoint action

private theorem family_eq {code : Term scope.total russellUniverse.{u}} (entry : Endpoint site.input)
    (names : ∀ X, (entry.family X).classify = (site.chart X).thenMap code.name) :
    entry.family = familyAt site code :=
  funext fun X => (Russell.decodeFibrant_classify (entry.family X)).symm.trans
    (congrArg Russell.decodeFibrant (names X))

/-- An existing interpreted action can be read at the lexical code. Its
    arrow data are transported along equality of the actual classifiers. -/
def Action.ofEndpoint {code : Term scope.total russellUniverse.{u}} (entry : Endpoint site.input)
    (names : ∀ X, (entry.family X).classify = (site.chart X).thenMap code.name) : Action site code :=
  Eq.ndrec (motive := FibreAction site.input) (FibreAction.fromEndpoint entry) (family_eq site entry names)

theorem Action.ofEndpoint_exact {code : Term scope.total russellUniverse.{u}} (entry : Endpoint site.input)
    (names : ∀ X, (entry.family X).classify = (site.chart X).thenMap code.name) :
    (Action.ofEndpoint site entry names).endpoint = entry :=
  FibreAction.endpoint_transport entry (family_eq site entry names)

variable (header : Header host scope first last)
  (lower : Action site header.lower) (upper : Action site header.upper)

def endpoints : Bool → Endpoint site.input
  | false => lower.endpoint
  | true => upper.endpoint

/-- A pair already interpreted at the actual source classifiers is the
    literal pair of diagrams produced by the checked declaration. -/
theorem endpoints_ofEndpoint_exact (original : Bool → Endpoint site.input)
    (lowerNames : ∀ X, ((original false).family X).classify = (site.chart X).thenMap header.lower.name)
    (upperNames : ∀ X, ((original true).family X).classify = (site.chart X).thenMap header.upper.name) :
    endpoints site header (Action.ofEndpoint site (original false) lowerNames)
      (Action.ofEndpoint site (original true) upperNames) = original := by
  funext side
  cases side
  · exact Action.ofEndpoint_exact site (original false) lowerNames
  · exact Action.ofEndpoint_exact site (original true) upperNames

theorem endpoints_family (X : C.Obj) (side : Bool) :
    ((endpoints site header lower upper side).family X) =
      Russell.decodeFibrant (SignatureNativeCodeLineGeometry.signed
        (changeIdentity header.identity (site.chart X)) side) := by
  cases side <;> rfl

theorem endpoints_name (X : C.Obj) (side : Bool) :
    ((endpoints site header lower upper side).family X).classify =
      (site.chart X).thenMap (if side then header.upper.name else header.lower.name) := by
  cases side <;> exact Russell.classify_decodeFibrant _

/-- A constrained native model has exactly the source-prescribed signed
    families. Its whole display is the original model data. -/
def realized (model : Model (endpoints site header lower upper)) :
    Realized (changeIdentity header.identity (site.chart model.old)) where
  family := model.family
  atEnd side := (model.atEnd side).trans (endpoints_family site header lower upper model.old side)

def install (X : C.Obj) (reading : Realized (changeIdentity header.identity (site.chart X))) :
    Model (endpoints site header lower upper) where
  native := ⟨X, reading.family⟩
  atEnd side := (reading.atEnd side).trans (endpoints_family site header lower upper X side).symm

theorem install_realized (model : Model (endpoints site header lower upper)) :
    install site header lower upper model.old (realized site header lower upper model) = model := by
  cases model
  rfl

theorem realized_install (X : C.Obj) (reading : Realized (changeIdentity header.identity (site.chart X))) :
    realized site header lower upper (install site header lower upper X reading) = reading := by
  cases reading
  rfl

section Binding

variable (ready : ∀ {X Y : Model (endpoints site header lower upper)} (f : Arrow X Y), PathReady f)

abbrev installedPaths : Paths (extendedCarrier (endpoints site header lower upper)) :=
  fun {_ _} f => pathDiagram f (ready f)

/-- The old arity is evaluated on the remembered old model and old arrow. -/
def weaken (term : Shape P) : Shape (installedPaths site header lower upper ready) where
  space X := term.space X.old
  change f := term.change f.native.old
  change_id X := term.change_id X.old
  change_comp f g := term.change_comp f.native.old g.native.old
  motion f := term.motion f.native.old
  motion_lower f := term.motion_lower f.native.old
  motion_upper f := term.motion_upper f.native.old
  motion_graph f := term.motion_graph f.native.old

def weakenMap {A D : Shape P} (term : Morphism A D) :
    Morphism (weaken site header lower upper ready A) (weaken site header lower upper ready D) where
  map X := term.map X.old
  natural f := term.natural f.native.old
  preserves f := term.preserves f.native.old

/-- Keep the old evaluated shape derivation through the actual code-line
    extension. Its motion is still the one on the original prefix. -/
def weakenGenerated : {term : Shape P} → Generated P term →
    Generated (installedPaths site header lower upper ready) (weaken site header lower upper ready term)
  | _, .index => .index
  | _, .total => .total
  | _, .fixed K => .fixed K
  | _, .paths body => .paths (weakenGenerated body)
  | _, .products part entries => .products (fun slot => weaken site header lower upper ready (part slot))
      (fun slot => weakenGenerated (entries slot))
  | _, .compatible l r left right common =>
      .compatible (weakenMap site header lower upper ready l) (weakenMap site header lower upper ready r)
        (weakenGenerated left) (weakenGenerated right) (weakenGenerated common)
  | _, .table q coordinate body =>
      .table q (weakenMap site header lower upper ready coordinate) (weakenGenerated body)
  | _, .guard parameter face body =>
      .guard (weakenMap site header lower upper ready parameter) face (weakenGenerated body)

def oldSite : Site (installedPaths site header lower upper ready) scope where
  input := weaken site header lower upper ready site.input
  generated := weakenGenerated site header lower upper ready site.generated
  parameter := weakenMap site header lower upper ready site.parameter
  chart X := site.chart X.old
  over X := site.over X.old

/-- A single lexical bind interprets the actual constrained prefix. The
    model supplies one cylinder family, and that family names the new slot. -/
def bind : Site (installedPaths site header lower upper ready) (scope.bind header.type) :=
  bindLine (oldSite site header lower upper ready) header (realized site header lower upper)

theorem bind_old (X : Model (endpoints site header lower upper)) :
    ((bind site header lower upper ready).chart X).thenMap (baseProjection (scope := scope) header.type) = site.chart X.old :=
  SignatureNativePrefixCodeIdentitySource.reads_old (oldSite site header lower upper ready) header
    (realized site header lower upper) X

end Binding

section Readback

private theorem namedLine_ext {T : Context.{u}} {a b : NamedLine T russellUniverse.{u}}
    (whole : ∀ {d} (point : T.At d), a.value point = b.value point)
    (ends : a.endpoint = b.endpoint) : a = b := by
  have values : @a.value = @b.value := funext fun _ => funext whole
  cases a
  cases b
  cases values
  cases ends
  rfl

/-- The checker reads the actual fresh large identity slot. -/
theorem fresh_checked :
    (RawTerm.elaborate host (scope.bind header.type) (.variable 0)).bind Value.eraseCore =
      some (.codePath (genericCodeLine scope header.lower header.upper).codeIdentity
        (namedCodeProof (genericCodeLine scope header.lower header.upper))) :=
  generic_codeIdentity_reads scope header.lower header.upper

private theorem genericSubstitution {T : Context.{u}} {chart : Map T scope.total}
    (graph : Graph header.type chart) :
    (genericCodeLine scope header.lower header.upper).substitute graph.lift =
      (codeIdentityLine header.lower header.upper graph).line := by
  apply namedLine_ext
  · intro d point
    exact congrArg (fun value : header.identity.family.total.At d => value.2.value.2)
      (congrArg (fun map => map.apply point) graph.lift_value)
  · funext side
    cases side
    · exact congrArg (fun map => map.thenMap header.lower.name) graph.lift_over
    · exact congrArg (fun map => map.thenMap header.upper.name) graph.lift_over

variable (ready : ∀ {X Y : Model (endpoints site header lower upper)} (f : Arrow X Y), PathReady f)
  (X : Model (endpoints site header lower upper))

/-- The whole line of the actual checked variable is the original native
    cylinder classifier read at the generic clock, with both signs. -/
theorem bind_reads : (genericCodeLine scope header.lower header.upper).substitute
    ((bind site header lower upper ready).chart X) = (realized site header lower upper X).line := by
  let line := SignatureNativePrefixCodeIdentitySource.matching (oldSite site header lower upper ready) header
    (realized site header lower upper) X
  exact (genericSubstitution header line.graph).trans
    (congrArg MatchingLine.line (codeIdentityLine_graph header.lower header.upper line))

theorem bind_end (side : Bool) : ((genericCodeLine scope header.lower header.upper).substitute
    ((bind site header lower upper ready).chart X)).endpoint side =
      (site.chart X.old).thenMap (if side then header.upper.name else header.lower.name) := by
  rw [bind_reads]
  cases side <;> exact (realized site header lower upper X).line_signed _

end Readback

end
end NatCubical.Glue.Sections.SignatureNativePrefixComputedCodeIdentitySource
