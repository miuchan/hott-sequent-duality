import CubicalSignatureNativeSignedGuardedHeadCompiler
import CubicalSignatureNativeRawMemberSectionTransport
import CubicalSignatureNativeMixedHeadInstallation
import CubicalSignatureNativeOpenedTerminalQueries

namespace NatCubical.Glue.Sections.SignatureNativeOpenedSignedConstructor

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm RawSignature)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices totals projection)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (liftValue liftValue_over liftValue_reads lifted_name includeTotal includeTotal_over)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead cover)
open SignatureNativePrefixResolutionDescent (enter)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativeRawMemberSectionTransport (retagRead retagRead_lexical)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeRawGuardedBoundaryFrontend (boundary_reads)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedRecipeCompiler (Opening Lowered Leaf Decoded Checked Queries)
open SignatureNativeRawTapeCompiler (Resolver Head readHead compile)
open SignatureNativeOpenedTerminalQueries (withDecoded decoded_reads PositiveReads lower_of_opening)
open SignatureSurface (MemberAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section
set_option maxHeartbeats 1300000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {terminal : Site P.paths scope} {code : RawTerm} (read : CodeRead host terminal code)

private abbrev display (P : Prefix B) := native P.paths

private abbrev familyAt := reindex (display P).endpoint read.index

private theorem code_names (X : P.models.Obj) :
    ((familyAt read).family X).classify = (terminal.chart X).thenMap read.code.name :=
  (SignatureNativeCodeLineGeometry.classify_reindex ((display P).endpoint.family X) (read.index.map X)).trans
    (read.agrees X).symm

/-- Read the actual terminal code in the pullback of the native carrier
    at its checked index, preserving the old family and its motion. -/
def meaning : Meaning host terminal code :=
  ⟨read.code, read.checked, Action.ofEndpoint terminal (familyAt read) (code_names read)⟩

private theorem endpoint_exact : (meaning read).endpoint = familyAt read :=
  Action.ofEndpoint_exact terminal (familyAt read) (code_names read)

abbrev movedMotion : Motions (meaning read).endpoint :=
  (endpoint_exact read).symm ▸ reindexMotions (display P).endpoint read.index (display P).motions

abbrev source : Read host terminal code := Read.known (meaning read) (movedMotion read)

variable {written : RawTerm} (value : ValueRead (display P).motions host terminal written)
  (index : value.index = read.index)

include index in
private theorem fits :
    value.native.thenMap (SignatureNativePrefixEndpointTotals.projection (display P).endpoint (display P).motions) =
      (Morphism.id terminal.input).thenMap read.index :=
  index.trans (Morphism.ext (funext fun _ => rfl))

private abbrev lifted :=
  liftValue (display P).endpoint (display P).motions read.index (Morphism.id terminal.input)
    value.native (fits read value index)

private def reindexed : ValueRead (reindexMotions (display P).endpoint read.index (display P).motions) host terminal written where
  lexical := value.lexical
  checked := value.checked
  code := value.code
  member := value.member
  erased := value.erased
  native := lifted read value index
  observes X := (value.observes X).trans
    (lifted_name (display P).endpoint (display P).motions read.index
      (Morphism.id terminal.input) value.native (fits read value index) X).symm

/-- The terminal member query retains the lexical value, while its
    whole payload is pulled into the precise declared result fibre. -/
def sectionRead : SectionRead (meaning read) (movedMotion read) written :=
  let native := retagRead (endpoint_exact read).symm (reindexed read value index)
    (liftValue_over (display P).endpoint (display P).motions read.index (Morphism.id terminal.input)
      value.native (fits read value index))
  ⟨native.val, native.property⟩

theorem section_lexical : (sectionRead read value index).value.lexical = value.lexical :=
  retagRead_lexical _ _ _

private def intoCarrier {E : Endpoint terminal.input} (same : familyAt read = E) :
    Morphism (total E (same ▸ reindexMotions (display P).endpoint read.index (display P).motions))
      (total (display P).endpoint (display P).motions) := by
  cases same
  exact includeTotal (display P).endpoint (display P).motions read.index

private theorem intoCarrier_over {E : Endpoint terminal.input} (same : familyAt read = E) :
    (intoCarrier read same).thenMap
        (SignatureNativePrefixEndpointTotals.projection (display P).endpoint (display P).motions) =
      (SignatureNativePrefixEndpointTotals.projection E
        (same ▸ reindexMotions (display P).endpoint read.index (display P).motions)).thenMap read.index := by
  cases same
  exact includeTotal_over (display P).endpoint (display P).motions read.index

private abbrev intoTotals :=
  (intoCarrier read (endpoint_exact read).symm).thenMap (display P).unpack

private theorem intoTotals_over :
    (intoTotals read).thenMap (projection P.paths) =
      (SignatureNativePrefixEndpointTotals.projection (meaning read).endpoint (movedMotion read)).thenMap read.index := by
  calc
    _ = (intoCarrier read (endpoint_exact read).symm).thenMap ((display P).unpack.thenMap (projection P.paths)) :=
      Morphism.ext (funext fun _ => rfl)
    _ = _ := ((congrArg ((intoCarrier read (endpoint_exact read).symm).thenMap) (display P).unpack_projection)).trans
      (intoCarrier_over read (endpoint_exact read).symm)

private theorem intoCarrier_reads {E : Endpoint terminal.input} (same : familyAt read = E) :
    ((retagRead same (reindexed read value index)
      (liftValue_over (display P).endpoint (display P).motions read.index
        (Morphism.id terminal.input) value.native (fits read value index))).val.native).thenMap
      (intoCarrier read same) = value.native := by
  cases same
  exact liftValue_reads (display P).endpoint (display P).motions read.index
    (Morphism.id terminal.input) value.native (fits read value index)

theorem section_reads :
    (sectionRead read value index).value.native.thenMap (intoTotals read) =
      value.native.thenMap (display P).unpack := by
  calc
    _ = ((sectionRead read value index).value.native.thenMap
        (intoCarrier read (endpoint_exact read).symm)).thenMap (display P).unpack :=
      Morphism.ext (funext fun _ => rfl)
    _ = _ := congrArg (fun map => map.thenMap (display P).unpack)
      (intoCarrier_reads read value index (endpoint_exact read).symm)

section Signed

open SignatureNativeSignedGuardedHeadCompiler (face compiled)
open SignatureNativeRawGuardedBoundaryFrontend renaming boundary → boundaryFromFaces

variable (clock : Map scope.base Clock.{u}) {first last : RawTerm}
  (lower : ValueRead (display P).motions host terminal first)
  (upper : ValueRead (display P).motions host terminal last)
  (lowerAt : lower.index = read.index) (upperAt : upper.index = read.index)
  {a b : MemberAt read.code.name}
  (lowerAccepted : host.atMember read.code lower.lexical = some a)
  (upperAccepted : host.atMember read.code upper.lexical = some b)

include lowerAccepted in
private theorem lower_selected :
    host.atMember (meaning read).code (sectionRead read lower lowerAt).value.lexical = some a := by
  rw [section_lexical]
  exact lowerAccepted

include upperAccepted in
private theorem upper_selected :
    host.atMember (meaning read).code (sectionRead read upper upperAt).value.lexical = some b := by
  rw [section_lexical]
  exact upperAccepted

abbrev signed :=
  compiled (source read) clock (sectionRead read lower lowerAt) (sectionRead read upper upperAt)
    (lower_selected read lower lowerAt lowerAccepted) (upper_selected read upper upperAt upperAccepted)

abbrev writtenBoundary :=
  boundaryFromFaces (meaning read) (movedMotion read) (signed read clock lower upper lowerAt upperAt lowerAccepted upperAccepted)

/-- Lower the actual signed terminal boundary into native totals. The
    decoded leaf reuses the existing carrier's family; the signed
    compiler supplies both native face reads and the corner proof. -/
def decoded : Decoded read where
  face := (writtenBoundary read clock lower upper lowerAt upperAt lowerAccepted upperAccepted).face
  boundary := (writtenBoundary read clock lower upper lowerAt upperAt lowerAccepted upperAccepted).value.thenMap
    (intoTotals read)
  over X := by
    let build := writtenBoundary read clock lower upper lowerAt upperAt lowerAccepted upperAccepted
    have over :
        (build.value.thenMap (intoTotals read)).thenMap (projection P.paths) =
          (guardInclusion terminal.input terminal.parameter build.face).thenMap read.index := by
      calc
        _ = build.value.thenMap ((intoTotals read).thenMap (projection P.paths)) :=
          Morphism.ext (funext fun _ => rfl)
        _ = build.value.thenMap
            ((SignatureNativePrefixEndpointTotals.projection (meaning read).endpoint (movedMotion read)).thenMap read.index) :=
          congrArg build.value.thenMap (intoTotals_over read)
        _ = (build.value.thenMap (SignatureNativePrefixEndpointTotals.projection
            (meaning read).endpoint (movedMotion read))).thenMap read.index :=
          Morphism.ext (funext fun _ => rfl)
        _ = _ := congrArg (fun map => map.thenMap read.index) build.over
    exact congrArg (fun map => map.map X) over

private theorem face_reads {originalFace : SignatureNativePrefixResolutionDescent.Guard scope.base}
    (into : Morphism (SignatureNativePrefixRuleCompilation.guardShape terminal.input terminal.parameter originalFace)
      (SignatureNativePrefixRuleCompilation.guardShape terminal.input terminal.parameter
        (writtenBoundary read clock lower upper lowerAt upperAt lowerAccepted upperAccepted).face))
    {operand : RawTerm} (readValue : ValueRead (display P).motions host terminal operand)
    (atResult : readValue.index = read.index)
    (writtenRead :
      into.thenMap (writtenBoundary read clock lower upper lowerAt upperAt lowerAccepted upperAccepted).value =
        (guardInclusion terminal.input terminal.parameter originalFace).thenMap (sectionRead read readValue atResult).value.native) :
    into.thenMap (decoded read clock lower upper lowerAt upperAt lowerAccepted upperAccepted).boundary =
      (guardInclusion terminal.input terminal.parameter originalFace).thenMap
        (readValue.native.thenMap (display P).unpack) := by
  calc
    _ = (into.thenMap (writtenBoundary read clock lower upper lowerAt upperAt lowerAccepted upperAccepted).value).thenMap
        (intoTotals read) := Morphism.ext (funext fun _ => rfl)
    _ = ((guardInclusion terminal.input terminal.parameter originalFace).thenMap
          (sectionRead read readValue atResult).value.native).thenMap (intoTotals read) :=
      congrArg (fun map => map.thenMap (intoTotals read)) writtenRead
    _ = (guardInclusion terminal.input terminal.parameter originalFace).thenMap
          ((sectionRead read readValue atResult).value.native.thenMap (intoTotals read)) :=
      Morphism.ext (funext fun _ => rfl)
    _ = _ := congrArg (guardInclusion terminal.input terminal.parameter originalFace).thenMap
      (section_reads read readValue atResult)

private abbrev firstFace := SignatureNativeSignedGuardedHeadCompiler.firstIndex (source read) clock
  (sectionRead read lower lowerAt) (sectionRead read upper upperAt)
  (lower_selected read lower lowerAt lowerAccepted) (upper_selected read upper upperAt upperAccepted)

private abbrev lastFace := SignatureNativeSignedGuardedHeadCompiler.lastIndex (source read) clock
  (sectionRead read lower lowerAt) (sectionRead read upper upperAt)
  (lower_selected read lower lowerAt lowerAccepted) (upper_selected read upper upperAt upperAccepted)

/-- The lower guard reads the exact original terminal operand in the
    original carrier total. -/
theorem first_boundary :
    (enter terminal.parameter (cover (signed read clock lower upper lowerAt upperAt lowerAccepted upperAccepted).checked)
        (firstFace read clock lower upper lowerAt upperAt lowerAccepted upperAccepted)).thenMap
      (decoded read clock lower upper lowerAt upperAt lowerAccepted upperAccepted).boundary =
    (guardInclusion terminal.input terminal.parameter (face clock false)).thenMap
      (lower.native.thenMap (display P).unpack) :=
  face_reads read clock lower upper lowerAt upperAt lowerAccepted upperAccepted _ lower lowerAt
    ((boundary_reads (meaning read) (movedMotion read) (signed read clock lower upper lowerAt upperAt lowerAccepted upperAccepted)
      (firstFace read clock lower upper lowerAt upperAt lowerAccepted upperAccepted)).trans
      (SignatureNativeSignedGuardedHeadCompiler.first_boundary_map (source read) clock
        (sectionRead read lower lowerAt) (sectionRead read upper upperAt)
        (lower_selected read lower lowerAt lowerAccepted) (upper_selected read upper upperAt upperAccepted)))

/-- The upper guard reads its own original terminal operand. -/
theorem last_boundary :
    (enter terminal.parameter (cover (signed read clock lower upper lowerAt upperAt lowerAccepted upperAccepted).checked)
        (lastFace read clock lower upper lowerAt upperAt lowerAccepted upperAccepted)).thenMap
      (decoded read clock lower upper lowerAt upperAt lowerAccepted upperAccepted).boundary =
    (guardInclusion terminal.input terminal.parameter (face clock true)).thenMap
      (upper.native.thenMap (display P).unpack) :=
  face_reads read clock lower upper lowerAt upperAt lowerAccepted upperAccepted _ upper upperAt
    ((boundary_reads (meaning read) (movedMotion read) (signed read clock lower upper lowerAt upperAt lowerAccepted upperAccepted)
      (lastFace read clock lower upper lowerAt upperAt lowerAccepted upperAccepted)).trans
      (SignatureNativeSignedGuardedHeadCompiler.last_boundary_map (source read) clock
        (sectionRead read lower lowerAt) (sectionRead read upper upperAt)
        (lower_selected read lower lowerAt lowerAccepted) (upper_selected read upper upperAt upperAccepted)))

local notation "Faces" => signed read clock lower upper lowerAt upperAt lowerAccepted upperAccepted
local notation "LeafData" => decoded read clock lower upper lowerAt upperAt lowerAccepted upperAccepted

/-- A model in the actual installed prefix uses the lower written value
    at every active lower-face probe of the terminal argument. -/
theorem installed_first (X : (LeafData).guard.next.models.Obj) {d : Nat}
    (point : (terminal.input.space X.old).At d)
    (active : (face clock false).Holds ((terminal.parameter.map X.old).apply point)) :
    X.value.apply point = ((lower.native.map X.old).thenMap ((display P).unpack.map X.old)).apply point := by
  let seen := (enter terminal.parameter (cover (Faces).checked)
    (firstFace read clock lower upper lowerAt upperAt lowerAccepted upperAccepted)).map X.old |>.apply ⟨point, active⟩
  exact (congrArg (fun map => map.apply seen) X.onBoundary).trans
    (congrArg (fun map => (map.map X.old).apply ⟨point, active⟩)
      (first_boundary read clock lower upper lowerAt upperAt lowerAccepted upperAccepted))

/-- A model in the installed prefix uses the independently selected
    upper written value at every active upper-face probe. -/
theorem installed_last (X : (LeafData).guard.next.models.Obj) {d : Nat}
    (point : (terminal.input.space X.old).At d)
    (active : (face clock true).Holds ((terminal.parameter.map X.old).apply point)) :
    X.value.apply point = ((upper.native.map X.old).thenMap ((display P).unpack.map X.old)).apply point := by
  let seen := (enter terminal.parameter (cover (Faces).checked)
    (lastFace read clock lower upper lowerAt upperAt lowerAccepted upperAccepted)).map X.old |>.apply ⟨point, active⟩
  exact (congrArg (fun map => map.apply seen) X.onBoundary).trans
    (congrArg (fun map => (map.map X.old).apply ⟨point, active⟩)
      (last_boundary read clock lower upper lowerAt upperAt lowerAccepted upperAccepted))

variable {initialScope : Scope.{u}} {initial : Site P.paths initialScope}
  {raw : RawType} {formed : TypeForm initialScope.total} {recipe : Recipe host initialScope raw formed}
  (opening : Opening host P recipe initial (.decoded read.checked) terminal)

/-- Wrap the checked signed leaf in the original opened telescope.
    Nothing is moved away from the lexical site chosen by the binders. -/
def lowered : Lowered recipe initial :=
  ⟨scope, .decode code, .decoded read.code, .decoded read.checked, terminal, opening,
    .decoded read (decoded read clock lower upper lowerAt upperAt lowerAccepted upperAccepted)⟩

def head : Head host initial raw :=
  .lowered ⟨formed, recipe, lowered read clock lower upper lowerAt upperAt lowerAccepted upperAccepted opening⟩

variable (ordinary : Queries host P)

abbrev queries := withDecoded read (decoded read clock lower upper lowerAt upperAt lowerAccepted upperAccepted) ordinary

/-- The actual raw dependent-product compiler returns the lifted
    signed leaf and the actual opened telescope. Only lookups for the
    reached positive domains are needed beyond the given operands. -/
theorem compiles (ready : PositiveReads ordinary opening) :
    SignatureNativeMixedRecipeCompiler.compile (queries read clock lower upper lowerAt upperAt lowerAccepted upperAccepted ordinary)
        initial raw =
      some (⟨formed, recipe, lowered read clock lower upper lowerAt upperAt lowerAccepted upperAccepted opening⟩ :
        Checked (host := host) initial raw) := by
  apply SignatureNativeMixedRecipeCompiler.compile_replays _ recipe
  apply lower_of_opening _ (Leaf.decoded read (decoded read clock lower upper lowerAt upperAt lowerAccepted upperAccepted)) opening
  · exact ready
  · simp only [SignatureNativeMixedRecipeCompiler.lower, queries, decoded_reads, Option.map_some]
    rfl

theorem raw_reads (resolver : Resolver B host) (state : resolver.State initial)
    (requests : resolver.queries state = queries read clock lower upper lowerAt upperAt lowerAccepted upperAccepted ordinary)
    (product : 0 < Opening.binderCount raw) (ready : PositiveReads ordinary opening) :
    readHead resolver state raw =
      some (head read clock lower upper lowerAt upperAt lowerAccepted upperAccepted opening) := by
  have compiled := compiles read clock lower upper lowerAt upperAt lowerAccepted upperAccepted opening ordinary ready
  cases raw with
  | positiveProduct | externalProduct =>
    simp only [readHead, requests, compiled, Option.map_some, Option.orElse_some, head]
  | typeUniverse | decode | codeIdentity => cases product

local notation "Installed" => head read clock lower upper lowerAt upperAt lowerAccepted upperAccepted opening

/-- The ordinary raw tape installs the checked dependent constructor
    and continues the original suffix at the freshly curried site. -/
theorem raw_compiles_cons (resolver : Resolver B host) (state : resolver.State initial)
    (requests : resolver.queries state = queries read clock lower upper lowerAt upperAt lowerAccepted upperAccepted ordinary)
    (product : 0 < Opening.binderCount raw) (ready : PositiveReads ordinary opening)
    (rest : RawSignature) :
    compile resolver initial state (raw :: rest) =
      (compile resolver (Installed).bound (resolver.advance state Installed) rest).map
        (fun result => ⟨result.finalPrefix, result.finalScope, result.finalSite,
          .cons Installed result.tape, result.state⟩) := by
  have selected := raw_reads read clock lower upper lowerAt upperAt lowerAccepted upperAccepted
    opening ordinary resolver state requests product ready
  simp only [compile, selected, Option.bind_eq_bind, Option.bind_some]
  cases compile resolver (Installed).bound (resolver.advance state Installed) rest <;> rfl

end Signed
end
end NatCubical.Glue.Sections.SignatureNativeOpenedSignedConstructor
