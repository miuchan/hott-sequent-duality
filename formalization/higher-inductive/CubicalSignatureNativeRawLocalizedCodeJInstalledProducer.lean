import CubicalSignatureNativeRawLocalizedCodeJDependentBody
import CubicalSignatureNativeInstalledUniverseSpineReplay
import CubicalSignatureNativeCommonArgumentSpine
import CubicalSignatureNativeCodeJArgumentSpine

namespace NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJInstalledProducer

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsLargeGuardedFields (universeName)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism indices totals projection)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint binder prior)
open SignatureNativePrefixPositiveCodeProducers (Producer)
open SignatureNativePrefixNativePullbackDisplays (actual endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixDecodedMemberSites (includeTotal)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite freshUniverse_endpoint)
open SignatureNativeMixedHeadInstallation (freshGraph)
open SignatureNativePrefixProductSpineSections (applyGraph)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeRawCodeFrontend (Read readProducer readProducer_replays)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint)
open SignatureNativeRawLocalizedCodeJPositive
  (Backend ownCode resultDisplay resultBase resultTotal resultProjection resultSupported decodedRead operandMap Body Application
    occurrenceSupported roof selection selection_base selected_reads)
open SignatureNativeRawLocalizedCodeJDependentBody (result_classifies)
open SignatureNativeRawLocalizedCodeJPoint (resolved)
open SignatureNativePrefixRawCodeElimination (jMember)
open SignatureNativeInstalledUniverseSpines (Program Entry Functions Cursor Operands Operand apply parse reachedRestriction)
open SignatureNativeCodeJArgumentSpine (Occurrence)
open SignatureNativeInstalledUniverseSpineReplay (initialCursor Replay universeCode)
open SignatureNativeMixedRecipeCompiler (Opening Positive)
open SignatureNativeFreshPositiveUniverseTape (Route restrictedLift)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeCodeLineGeometry (classify_reindex)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section
set_option maxHeartbeats 2300000

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {start motive method reached proof : RawTerm} (found : Elimination host scope start motive method reached proof)
  (backend : Backend (site := site) found)

private abbrev MapArrows {source target : Shape P.paths} (value : ∀ X, Map (source.space X) (target.space X)) :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    ((value X).thenMap (target.change f)) = (source.change f).thenMap (value Y)

private abbrev MapMotion {source target : Shape P.paths} (value : ∀ X, Map (source.space X) (target.space X)) :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (value (P.paths f).apex).thenMap (target.motion f) = (source.motion f).thenMap (applyPaths (value Y))

private def checkMorphism {source target : Shape P.paths} (value : ∀ X, Map (source.space X) (target.space X)) :
    Option (Morphism source target) := by
  classical
  exact if preserved : MapArrows value ∧ MapMotion value then some ⟨value, preserved.1, preserved.2⟩ else none

section LastArgument

variable (index : Morphism site.input (indices P.paths))

abbrev AtIndex := ∀ X : P.models.Obj, (site.chart X).thenMap (ownCode found).name =
  (index.map X).thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X))

variable (names : AtIndex found index)

include names in
private theorem family_at (X : P.models.Obj) :
    (resultDisplay found backend).family X = (endpoint (P := P) index).family X := by
  have named : ((resultDisplay found backend).family X).classify = ((endpoint (P := P) index).family X).classify :=
    (result_classifies found backend X).trans ((names X).trans (classify_reindex _ _).symm)
  exact (Russell.decodeFibrant_classify _).symm.trans ((congrArg Russell.decodeFibrant named).trans
    (Russell.decodeFibrant_classify _))

private def nativeValue (X : P.models.Obj) : Map ((resultTotal found backend).space X) ((totals P.paths).space X) :=
  let exactFamily := congrArg (fun (family : Fibrant.{u+1,u} (site.input.space X)) => family.family.total)
    (family_at found backend index names X)
  (show Map ((resultTotal found backend).space X) ((endpoint (P := P) index).family X).family.total from
    exactFamily ▸ Map.identityMap _).thenMap (((actual (P := P) index).read).map X)

private def readNativeValue : Option (Morphism (resultTotal found backend) (totals P.paths)) :=
  checkMorphism (nativeValue found backend index names)

end LastArgument

section Opening

variable (restriction : Restriction Q P) (coordinates : restriction.Coordinates) (operands : Operands host site)

private def finalPositive {earlier : Scope.{u}} {location : Site Q.paths earlier} {source : RawTerm}
    (cursor : Cursor restriction location site) (domain : CodeRead host location source) :
    Option (Morphism (resultTotal found backend)
      (restriction.shape (location.positiveBinder domain.code domain.index domain.agrees).input)) := by
  classical
  let index : Morphism site.input (indices P.paths) :=
    cursor.arity.thenMap (coordinates.index ▸ restriction.morphism domain.index)
  let old := (resultProjection found backend).thenMap cursor.arity
  exact if named : AtIndex found index then
    (readNativeValue found backend index named).bind fun member =>
      let value : Morphism (resultTotal found backend) (restriction.shape (totals Q.paths)) := coordinates.total.symm ▸ member
      let pr := projection Q.paths
      if fits : ∀ X, (old.map X).thenMap ((restriction.morphism domain.index).map X) =
          (value.map X).thenMap ((restriction.morphism pr).map X) then
        some (restrictedLift restriction domain.index pr old value fits)
      else none
  else none

/-- A relative final domain uses the whole interpreted path family in
    its original relative arity. Its model-motion comparison is made
    on the complete result total of the localized J. -/
private def finalRelative {earlier : Scope.{u}} {location : Site Q.paths earlier} {source first last : RawTerm}
    (cursor : Cursor restriction location site) (domain : CodeRead host location source)
    (lower : Endpoint domain first) (upper : Endpoint domain last) :
    Option (Morphism (resultTotal found backend) (restriction.shape (binder domain lower upper).input)) := by
  classical
  let carried := SignatureNativeCommonArgumentSpine.relativeDisplay restriction domain lower upper
  let endpoint := reindex carried.endpoint cursor.arity
  let motion := reindexMotions carried.endpoint cursor.arity carried.motions
  exact if family : ∀ X, (resultDisplay found backend).family X = endpoint.family X then
    (checkMorphism (source := resultTotal found backend) (target := total endpoint motion) fun X =>
      let identity : Map ((resultDisplay found backend).family X).family.total (endpoint.family X).family.total :=
        (congrArg (fun (entry : Fibrant.{u+1,u} (site.input.space X)) => entry.family.total) (family X)) ▸ Map.identityMap _
      identity).map fun member =>
      (member.thenMap (includeTotal carried.endpoint carried.motions cursor.arity)).thenMap carried.unpack
  else none

variable {earlier : Scope.{u}} {location : Site Q.paths earlier} {written : RawType} {formed : TypeForm earlier.total}
  {recipe : Recipe host earlier written formed} {lastScope : Scope.{u}} {lastSite : Site Q.paths lastScope}
  {terminal : RawType} {lastForm : TypeForm lastScope.total} {lastRecipe : Recipe host lastScope terminal lastForm}
  (steps : Opening host Q recipe location lastRecipe lastSite)

/-- Follow every already supplied cut in the historical installed
    function. The final positive cut reads the entire localized result total. -/
def specialize : Cursor restriction location site → List Operand →
    Option (Morphism (resultTotal found backend) (restriction.shape lastSite.input)) := by
  induction steps with
  | done => exact fun _ _ => none
  | positive _ _ selected inner next =>
    exact fun cursor arguments => match selected, arguments with
      | .fibre domain, [] => by
        cases inner with
        | done => exact finalPositive found backend restriction coordinates cursor domain
        | positive | external => exact none
      | .relative domain lower upper, [] => by
        cases inner with
        | done => exact finalRelative found backend restriction cursor domain lower upper
        | positive | external => exact none
      | .fibre domain, .positive source :: tail => (operands source).bind fun member =>
          (cursor.positiveStep restriction coordinates domain member).bind fun entered => next entered tail
      | .relative domain lower upper, .positive source :: tail => (operands source).bind fun member =>
          (cursor.relativeStep restriction domain member lower upper).bind fun entered => next entered tail
      | _, _ => none
  | external _ _ _ _ next =>
    exact fun cursor arguments => match arguments with
      | .external token :: tail =>
        (cursor.externalStep (host := host) restriction _ token).bind fun entered => next entered tail
      | _ => none

end Opening

section OrderedOpening

open SignatureNativeCommonArgumentSpine (Payload Cut)

variable (restriction : Restriction Q P) (coordinates : restriction.Coordinates) (operands : Operands host site)

/-- The historical cursor on the original, single localized J result. -/
abbrev ResolvedCursor {earlier : Scope.{u}} (location : Site Q.paths earlier) :=
  SignatureNativeCommonArgumentSpine.ResolvedCursor (scope := scope) restriction (resultTotal found backend) location

private def localizedArgument : Payload (resultProjection found backend) :=
  ⟨resultDisplay found backend,
    reindexMotions backend.motiveRead.endpoint (resultBase found backend) backend.motion, Morphism.id _, Morphism.ext rfl⟩

private def orderedCuts (before after : List Operand) : List (Cut (resultProjection found backend)) :=
  before.map .ordinary ++ .localized (.codeJ start motive method reached proof) (localizedArgument found backend) :: after.map .ordinary

variable {earlier : Scope.{u}} {location : Site Q.paths earlier} {written : RawType} {formed : TypeForm earlier.total}
  {recipe : Recipe host earlier written formed} {lastScope : Scope.{u}} {lastSite : Site Q.paths lastScope}
  {terminal : RawType} {lastForm : TypeForm lastScope.total} {lastRecipe : Recipe host lastScope terminal lastForm}
  (steps : Opening host Q recipe location lastRecipe lastSite)

/-- Consume the entire checked opening in the original argument order,
    using the whole localized J result at the distinguished positive cut. -/
def specializeOrdered (cursor : Cursor restriction location site) (before after : List Operand) :
    Option (Morphism (resultTotal found backend) (restriction.shape lastSite.input)) :=
  SignatureNativeCommonArgumentSpine.specialize (resultProjection found backend) restriction coordinates operands steps cursor
    (orderedCuts found backend before after)

theorem specializeOrdered_consumes (cursor : Cursor restriction location site) {before after : List Operand}
    {arity : Morphism (resultTotal found backend) (restriction.shape lastSite.input)}
    (accepted : specializeOrdered found backend restriction coordinates operands steps cursor before after = some arity) :
    before.length + (after.length + 1) = steps.depth := by
  have depth := SignatureNativeCommonArgumentSpine.specialize_consumes (resultProjection found backend) restriction coordinates
    operands steps cursor accepted
  simpa only [orderedCuts, List.length_append, List.length_cons, List.length_map] using depth

end OrderedOpening

section Body

variable {originScope : Scope.{u}} {origin : Site Q.paths originScope} {written : RawType}
  (program : Program host origin written) (route : Route program.head.bound site)

private def splitRestriction (input : Shape Q.paths) :
    Morphism ((reachedRestriction program route).shape input) (route.restriction.shape (program.restriction.shape input)) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves f := ((Restriction.composeShape program.restriction route.restriction input).preserves f).symm

private def terminalNormalization : Morphism (program.restriction.shape program.terminal.input)
    (weaken program.terminal.input program.terminal.input) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves f := by
    let input := program.terminal.input
    let centre := (Q.paths f.old).apex
    change input.motion f.old =
      (input.change (Q.models.thenDo (Q.models.id centre) (Q.models.id centre))).thenMap (input.motion f.old)
    rw [Q.models.id_then, input.change_id]
    rfl

private abbrev terminalArity {A : Shape P.paths}
    (entered : Morphism A ((reachedRestriction program route).shape program.terminal.input)) :=
  (entered.thenMap (splitRestriction program route program.terminal.input)).thenMap
  (route.restriction.morphism (terminalNormalization program))

private abbrev originalRead : Read (P := program.head.next) host (freshSite program.terminal) (.variable 0) :=
  ⟨.fresh _, PUnit.unit⟩

open SignatureNativeRetainedWrittenBoundaries (endpoint motions)

private abbrev genericEndpoint := endpoint route.restriction (originalRead program).tree.evaluate.endpoint
private abbrev genericMotions := motions route.restriction ((originalRead program).tree.motions (originalRead program).leaves)

private abbrev terminalEndpoint {A : Shape P.paths}
    (entered : Morphism A ((reachedRestriction program route).shape program.terminal.input)) :=
  reindex (genericEndpoint program route) (terminalArity program route entered)

private abbrev terminalMotion {A : Shape P.paths}
    (entered : Morphism A ((reachedRestriction program route).shape program.terminal.input)) :=
  reindexMotions (genericEndpoint program route) (terminalArity program route entered) (genericMotions program route)

/-- The complete installed family and its certificate on the identified
    terminal arity, keeping the whole originally selected model motion. -/
structure TerminalRead (A : Shape P.paths) where
  endpoint : SignatureNativePrefixCodeLineModels.Endpoint A
  motion : Motions endpoint
  certificate : FibreCertificate (P := P) endpoint motion

/-- Pull the original universe leaf and its certificate to any arity
    on which the full checked argument opening has been evaluated. -/
def terminalRead {A : Shape P.paths} (entered : Morphism A ((reachedRestriction program route).shape program.terminal.input))
    (supported : P.Supported A) : TerminalRead A :=
  let retained := route.keeps (SignatureNativePrefixDecodedDeclarationCertificates.fresh host program.terminal)
  ⟨terminalEndpoint program route entered, terminalMotion program route entered,
    FibreCertificate.ofUnit (retained.reindex (terminalArity program route entered) supported
      (P.generated_supported (SignatureNativeRetainedWrittenBoundaries.site route.restriction route.coordinates
        (freshSite program.terminal)).generated))⟩

theorem terminalRead_generic {A : Shape P.paths} (entered : Morphism A ((reachedRestriction program route).shape program.terminal.input))
    (supported : P.Supported A) (X : P.models.Obj) :
    (((terminalRead program route entered supported).endpoint).family X).classify =
      ((terminalArity program route entered).map X).thenMap
        (universeName (applyGraph program.steps (route.restriction.functor.obj X).old
          (freshGraph program.lowered (route.restriction.functor.obj X)))) := by
  let historical := route.restriction.functor.obj X
  have selected : (originalRead program).tree.evaluate.endpoint.family historical = historical.family :=
    congrArg (fun (entry : SignatureNativePrefixCodeLineModels.Endpoint (weaken program.terminal.input program.terminal.input)) =>
      entry.family historical) (freshUniverse_endpoint host program.terminal)
  exact (classify_reindex _ _).trans
    (congrArg ((terminalArity program route entered).map X).thenMap
      ((congrArg Fibrant.classify selected).trans (program.generic_application historical).symm))

variable (entered : Morphism (resultTotal found backend) ((reachedRestriction program route).shape program.terminal.input))

private abbrev finalArity := terminalArity program route entered

private abbrev bodyEndpoint := terminalEndpoint program route entered

private abbrev bodyMotion :=
  terminalMotion program route entered

private def terminalCertificate (matching : EndpointSupport P backend.motiveRead.endpoint) :
    FibreCertificate (P := P) (bodyEndpoint found backend program route entered) (bodyMotion found backend program route entered) :=
  (terminalRead program route entered (resultSupported found backend matching)).certificate

theorem body_reads_generic (X : P.models.Obj) :
    ((bodyEndpoint found backend program route entered).family X).classify =
      ((finalArity found backend program route entered).map X).thenMap
        (universeName (applyGraph program.steps (route.restriction.functor.obj X).old
          (freshGraph program.lowered (route.restriction.functor.obj X)))) := by
  let historical := route.restriction.functor.obj X
  have selected : (originalRead program).tree.evaluate.endpoint.family historical = historical.family :=
    congrArg (fun (entry : SignatureNativePrefixCodeLineModels.Endpoint (weaken program.terminal.input program.terminal.input)) =>
      entry.family historical) (freshUniverse_endpoint host program.terminal)
  exact (classify_reindex _ _).trans
    (congrArg ((finalArity found backend program route entered).map X).thenMap
      ((congrArg Fibrant.classify selected).trans (program.generic_application historical).symm))

variable {function : RawTerm} (producer : Producer host scope function)
  (fits : producer.change.thenMap producer.domain.name = (ownCode found).name)

abbrev GenericName := ∀ X,
  ((bodyEndpoint found backend program route entered).family X).classify =
    (SignatureNativeRawLocalizedCodeJDependentBody.resultChart found backend X).thenMap
      (producer.genericCode (ownCode found) fits).name

/-- The final generic code is determined by the individual checked cuts
    on the full result total, before choosing a filler. -/
theorem genericName_of_cuts {source : RawTerm} {arguments : List Operand}
    {first : Section (scope.decoded (ownCode found)).total program.form}
    {last : Section (scope.decoded (ownCode found)).total (TypeForm.universeType (Γ := program.terminalScope.total))}
    (generic : (universeCode last).name = (producer.genericCode (ownCode found) fits).name)
    (initial : ∀ X : P.models.Obj, Map ((resultTotal found backend).space X)
      (origin.input.space (route.restriction.functor.obj X).old))
    (initialName : ∀ X, (SignatureNativeRawLocalizedCodeJDependentBody.resultChart found backend X).thenMap first.term.name =
      (initial X).thenMap (freshGraph program.lowered (route.restriction.functor.obj X)).value)
    (cuts : ∀ X, Replay host (scope.decoded (ownCode found))
      (SignatureNativeRawLocalizedCodeJDependentBody.resultChart found backend X) (route.restriction.functor.obj X).old
      program.steps source arguments (initial X) (entered.map X) first last) :
    GenericName found backend program route entered producer fits := by
  intro X
  exact (body_reads_generic found backend program route entered X).trans
    (((cuts X).universe_observes _ (initialName X)).symm.trans
      (congrArg (SignatureNativeRawLocalizedCodeJDependentBody.resultChart found backend X).thenMap generic))

variable (named : GenericName found backend program route entered producer fits)

private def body : Body found backend producer fits where
  endpoint := bodyEndpoint found backend program route entered
  motion := bodyMotion found backend program route entered
  reads X := (classify_reindex _ _).trans
    ((congrArg ((operandMap found backend).map X).thenMap (named X)).trans
      (congrArg (fun map => map.thenMap (producer.genericCode (ownCode found) fits).name)
        (SignatureNativeRawLocalizedCodeJDependentBody.resultChart_reads found backend X)))

private def bodyCertificate (matching : EndpointSupport P backend.motiveRead.endpoint) :
    FibreCertificate (P := P) (body found backend program route entered producer fits named).endpoint
      (body found backend program route entered producer fits named).motion :=
  terminalCertificate found backend program route entered matching

end Body

section Reader

variable (functions : Functions host site) (operands : Operands host site) (matching : EndpointSupport P backend.motiveRead.endpoint)

/-- Recover the actual dependent family of a universe-valued producer
    from its installed head. The entire localized argument is supplied
    as the last positive cut, and the chosen native family retains its
    original certificate. -/
def read (function : RawTerm) : Option (ResolvedEndpoint host site (.positiveApply function (.codeJ start motive method reached proof))) := by
  classical
  exact (parse function).bind fun (address, arguments) =>
    (functions.atAddress address).bind fun entry =>
      (readProducer host scope function).bind fun producer =>
        if fits : producer.change.thenMap producer.domain.name = (ownCode found).name then
          (host.identity.member (jMember found)).attach.bind fun chosen =>
            let r := reachedRestriction entry.program entry.route
            let coordinates := entry.program.coordinates.thenDo entry.route.coordinates
            (specialize found backend r coordinates operands entry.program.steps (initialCursor entry.program entry.route entry.base)
              arguments).bind fun entered =>
              if named : GenericName found backend entry.program entry.route entered producer fits then
                let compiledBody := body found backend entry.program entry.route entered producer fits named
                let application : Application found backend function := ⟨producer, fits, chosen.val, chosen.property, compiledBody⟩
                some (resolved application matching
                  (bodyCertificate found backend entry.program entry.route entered producer fits named matching))
              else none
        else none

theorem read_present {function : RawTerm} {address : Nat} {arguments : List Operand}
    (parsed : parse function = some (address, arguments)) {entry : Entry host site}
    (stored : functions.atAddress address = some entry)
    (producer : Producer host scope function) (fits : producer.change.thenMap producer.domain.name = (ownCode found).name)
    {chosen : MemberAt (ownCode found).name} (converted : host.identity.member (jMember found) = some chosen)
    {entered : Morphism (resultTotal found backend)
      ((reachedRestriction entry.program entry.route).shape entry.program.terminal.input)}
    (selected : specialize found backend (reachedRestriction entry.program entry.route)
      (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps
        (initialCursor entry.program entry.route entry.base) arguments = some entered)
    (named : GenericName found backend entry.program entry.route entered producer fits) :
    (read found backend functions operands matching function).isSome := by
  classical
  simp only [read, parsed, Option.bind_some]
  rw [stored, Option.bind_some, readProducer_replays producer, Option.bind_some, dite_eq_left fits,
    Option.attach_eq_some _ ⟨chosen, converted⟩, Option.bind_some, selected, Option.bind_some, dite_eq_left named]
  rfl

end Reader

section OrderedReader

variable {source : RawTerm} (occurrence : Occurrence source)

/-- Open the original J decoder as a new local, replace only the selected
    argument by its fresh variable, and keep the remaining cuts in order. -/
def genericSource : RawTerm :=
  apply (.positiveApply (term (· + 1) occurrence.prefix) (.variable 0))
    (occurrence.suffix.map (Operand.rename (· + 1)))

variable {originScope : Scope.{u}} {origin : Site Q.paths originScope} {written : RawType}
  (program : Program host origin written) (route : Route program.head.bound site)
  (entered : Morphism (resultTotal found backend) ((reachedRestriction program route).shape program.terminal.input))
  (generic : Term (scope.decoded (ownCode found)).total russellUniverse.{u})

abbrev WholeName := ∀ X,
  ((bodyEndpoint found backend program route entered).family X).classify =
    (SignatureNativeRawLocalizedCodeJDependentBody.resultChart found backend X).thenMap generic.name

variable {code : Term scope.total russellUniverse.{u}}

abbrev SelectedName (location : Site P.paths scope) := ∀ X : P.models.Obj,
  (location.chart X).thenMap ((jMember found).term.name.thenMap generic.name) = (location.chart X).thenMap code.name

private abbrev occurrenceEndpoint := reindex (bodyEndpoint found backend program route entered) (operandMap found backend)

private abbrev occurrenceMotion := reindexMotions (bodyEndpoint found backend program route entered)
  (operandMap found backend) (bodyMotion found backend program route entered)

variable (genericNamed : WholeName found backend program route entered generic)
  (selected : SelectedName found generic (code := code) site)

include genericNamed selected in
private theorem occurrence_decodes (X : P.models.Obj) :
    (((occurrenceEndpoint found backend program route entered).family X).reindex (selection found backend X)) =
      Russell.decodeFibrant ((site.chart X).thenMap code.name) := by
  let base := (selection found backend X).thenMap ((operandMap found backend).map X)
  let chart := SignatureNativeRawLocalizedCodeJDependentBody.resultChart found backend X
  have reads : base.thenMap chart = (site.chart X).thenMap (jMember found).term.name :=
    (congrArg (selection found backend X).thenMap
      (SignatureNativeRawLocalizedCodeJDependentBody.resultChart_reads found backend X)).trans (selected_reads found backend X)
  have named : (((occurrenceEndpoint found backend program route entered).family X).reindex (selection found backend X)).classify =
      (site.chart X).thenMap code.name :=
    (classify_reindex _ _).trans
      ((congrArg (selection found backend X).thenMap ((classify_reindex _ _).trans
        (congrArg ((operandMap found backend).map X).thenMap (genericNamed X)))).trans
        ((congrArg (fun (map : Map (site.input.space X) (scope.decoded (ownCode found)).total) =>
          map.thenMap generic.name) reads).trans (selected X)))
  exact (Russell.decodeFibrant_classify _).symm.trans (congrArg Russell.decodeFibrant named)

private def resolveOrdered (checked : RawTerm.code host scope source = some code)
    (matching : EndpointSupport P backend.motiveRead.endpoint) : ResolvedEndpoint host site source :=
  let checkedPoint : SignatureNativeLocalizedDecodedPoint.Checked host site source := {
    resolution := (roof found backend).resolution
    endpoint := occurrenceEndpoint found backend program route entered
    motion := occurrenceMotion found backend program route entered
    support := occurrenceSupported found backend matching
    certificate := (terminalCertificate found backend program route entered matching).reindex (operandMap found backend)
      (occurrenceSupported found backend matching) (resultSupported found backend matching)
    code := code
    checked := checked
    select := selection found backend
    selects := selection_base found backend
    decodes := occurrence_decodes found backend program route entered generic genericNamed selected }
  SignatureNativeLocalizedDecodedPoint.resolved checkedPoint

end OrderedReader

section Located

variable {source : RawTerm} (occurrence : Occurrence source)
  (found : Elimination host scope occurrence.start occurrence.motive occurrence.method occurrence.endpoint occurrence.proof)
  (backend : Backend (site := site) found) (functions : Functions host site) (operands : Operands host site)
  (matching : EndpointSupport P backend.motiveRead.endpoint)

/-- Interpret the original J at its literal positive argument position.
    Keep the complete chosen body and all later cuts over the full filler
    resolution, then certify the original ordinary output code. -/
def readLocated : Option (ResolvedEndpoint host site source) := by
  classical
  exact (parse occurrence.prefix).bind fun (address, before) =>
    (functions.atAddress address).bind fun entry =>
      let r := reachedRestriction entry.program entry.route
      let coordinates := entry.program.coordinates.thenDo entry.route.coordinates
      (specializeOrdered found backend r coordinates operands entry.program.steps (initialCursor entry.program entry.route entry.base)
        before occurrence.suffix).bind fun entered =>
        (RawTerm.code host (scope.decoded (ownCode found)) (genericSource occurrence)).bind fun generic =>
          if named : WholeName found backend entry.program entry.route entered generic then
            (RawTerm.code host scope source).attach.bind fun checked =>
              if selected : SelectedName found generic (code := checked.val) site then
                some (resolveOrdered found backend entry.program entry.route entered generic named selected checked.property matching)
              else none
          else none

theorem readLocated_replays {address : Nat} {before : List Operand}
    (parsed : parse occurrence.prefix = some (address, before)) {entry : Entry host site}
    (stored : functions.atAddress address = some entry)
    {entered : Morphism (resultTotal found backend)
      ((reachedRestriction entry.program entry.route).shape entry.program.terminal.input)}
    (specialized : specializeOrdered found backend (reachedRestriction entry.program entry.route)
      (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps
      (initialCursor entry.program entry.route entry.base) before occurrence.suffix = some entered)
    {generic : Term (scope.decoded (ownCode found)).total russellUniverse.{u}}
    (genericChecked : RawTerm.code host (scope.decoded (ownCode found)) (genericSource occurrence) = some generic)
    (named : WholeName found backend entry.program entry.route entered generic)
    {code : Term scope.total russellUniverse.{u}} (checked : RawTerm.code host scope source = some code)
    (selected : SelectedName found generic (code := code) site) :
    readLocated occurrence found backend functions operands matching =
      some (resolveOrdered found backend entry.program entry.route entered generic named selected checked matching) := by
  classical
  simp only [readLocated, parsed, Option.bind_some]
  rw [stored, Option.bind_some, specialized, Option.bind_some, genericChecked, Option.bind_some, dite_eq_left named,
    Option.attach_eq_some _ ⟨code, checked⟩, Option.bind_some, dite_eq_left selected]

end Located
end
end NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJInstalledProducer
