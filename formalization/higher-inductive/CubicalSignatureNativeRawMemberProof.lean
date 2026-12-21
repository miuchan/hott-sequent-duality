import CubicalSignatureNativePrefixMemberIdentityPathNames
import CubicalSignatureNativePrefixCheckedEndpointBoundaries
import CubicalSignatureKaposiKovacsDisplayedConstantMotiveBetaChart
import CubicalSignatureNativeRawMemberElimination
import CubicalSignatureMemberIdentityProofSubstitution

namespace NatCubical.Glue.Sections.SignatureNativeRawMemberProof

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices totals)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixEvaluatedFibreLifts (lift lift_parameter lift_payload)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixArityLimits (pathShape pathMorphism endpointMorphism constantMorphism)
open SignatureNativePrefixMemberIdentitySemantics
  (SelectedMember evaluated evaluatedIdentity evaluatedIdentity_family originalIdentity meaning meaning_endpoint
    members members_at proofLine lexicalProjection lexicalProofProjection member_reads_of_payload sourceCode)
open SignatureNativePrefixMemberIdentityPathNames (lexicalMotions)
open SignatureKaposiKovacsDisplayedPathOverChange (ambientMap ambient_universal ambient_value_at reindex_fibrant classify_decoded encoded_reindex_coordinates)
open SignatureNativePrefixTermExpressions (Member nativeObservation)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first last proof : RawTerm}

section Whole

variable (code : Meaning host site domain) (motion : Motions code.endpoint)
  (left : SelectedMember code motion first) (right : SelectedMember code motion last)

private abbrev codeIdentity := originalIdentity code motion left right
private abbrev identityDisplay := evaluatedIdentity code motion left right
private abbrev identityMotion := lexicalMotions code motion left right
private abbrev identityTotal := total (identityDisplay code motion left right) (identityMotion code motion left right)
private abbrev ambient := total code.endpoint motion
private abbrev line (X : P.models.Obj) := SignatureNativePrefixMemberIdentitySemantics.line (evaluated code motion)
  (Morphism.id site.input) (members code motion left right) (members_at code motion left right) X

/-- Decode the whole compact proof in the actual relative request
    presheaf, compatibly with model changes and their entire motion. -/
def decode : Morphism (identityTotal code motion left right) (pathShape (ambient code motion)) where
  map X := proofLine (evaluated code motion) (Morphism.id site.input)
    (members code motion left right) (members_at code motion left right) X
  natural f := (SignatureNativePrefixMemberIdentitySemantics.proofLine_change (evaluated code motion)
    (Morphism.id site.input) (members code motion left right) (members_at code motion left right) f).symm
  preserves f := (SignatureNativePrefixMemberIdentitySemantics.proofLine_motion (evaluated code motion)
    (Morphism.id site.input) (members code motion left right) (members_at code motion left right) f).symm

private theorem realized_retag {K L : Context.{u}} {previous next : Fibrant.{u+1,u} K} {target : Fibrant.{u+1,u} L}
    (same : previous = next) (change : Map L K) (source : previous.reindex change = target) (chosen : next.reindex change = target) :
    (previous.family.realizedMap change (congrArg Fibrant.family source)).value.thenMap
        (same ▸ Map.identityMap previous.family.total) =
      (next.family.realizedMap change (congrArg Fibrant.family chosen)).value := by
  cases same
  rfl

/-- Interpretation and original lexical compact decoding read the same
    complete line for arbitrary independently represented endpoints. -/
theorem decode_lexical (X : P.models.Obj) {d : Nat} (value : ((identityTotal code motion left right).space X).At d) :
    ((codeIdentity code motion left right).proofDecode.apply
      ((lexicalProofProjection code motion left right X).value.apply value)).2.value =
      (lexicalProjection code X).value.apply (((decode code motion left right).map X).apply value) := by
  let identity := codeIdentity code motion left right
  let atSite := site.chart X
  let fibre := code.endpoint.family X
  let nextLine := line code motion left right X
  have ambientEq : identity.ambient.reindex atSite = fibre := Russell.decodeFibrant_reindex _ _
  have full {n : Nat} (parameter : (site.input.space X).At n) :
      atSite.apply (nextLine.line parameter) = identity.line.line (atSite.apply parameter) :=
    (atSite.natural parameter CubeSub.weaken).symm
  have signed {n : Nat} (parameter : (site.input.space X).At n) (side : Bool) :
      (ambientMap identity.ambient fibre atSite ambientEq).value.apply ((nextLine.endpoint side).apply parameter) =
        (identity.line.endpoint side).apply (atSite.apply parameter) := by
    cases side
    · exact congrArg (fun map => map.apply parameter) (left.reads X)
    · exact congrArg (fun map => map.apply parameter) (right.reads X)
  have exactFamily := reindex_fibrant identity.ambient fibre identity.line nextLine atSite atSite ambientEq full signed
  have bridge := realized_retag identity.code_decodes atSite
    ((Russell.decodeFibrant_reindex _ _).trans (evaluatedIdentity_family code motion left right X).symm) exactFamily
  have projected := encoded_reindex_coordinates identity.ambient fibre identity.line nextLine atSite atSite ambientEq full signed value
  exact (congrArg (fun map => ((SmallDisplayedPaths.encodeMap identity.ambient identity.line).apply
    (map.apply value)).2.value) bridge).trans projected

open SignatureSurface (MemberAt)

variable (checked : ValueRead (identityMotion code motion left right) host site proof)
  (sectionAt : checked.index = Morphism.id site.input)
  {member : MemberAt (sourceCode code motion left right).name}
  (selected : host.atMember (sourceCode code motion left right) checked.lexical = some member)

include sectionAt selected in
/-- A checked compact section reproduces the actual host-converted proof
    in the lexical chart. Both base and universal element come from its
    existing value judgment. -/
theorem section_reads (X : P.models.Obj) {d : Nat} (parameter : (site.input.space X).At d) :
    (lexicalProofProjection code motion left right X).value.apply ((checked.native.map X).apply parameter) =
      member.term.name.apply ((site.chart X).apply parameter) := by
  let family := Russell.decodeFibrant (sourceCode code motion left right).name
  let represented := (identityDisplay code motion left right).family X
  let chart := site.chart X
  have same : family.reindex chart = represented :=
    (Russell.decodeFibrant_reindex _ _).trans (evaluatedIdentity_family code motion left right X).symm
  apply ambient_value_at family represented chart same
  · exact (congrArg chart.apply (congrArg (fun map => (map.map X).apply parameter) sectionAt)).trans
      (member.atParameter (chart.apply parameter)).symm
  · let original := member.term.name.apply (chart.apply parameter)
    have values : (Russell.classifyTotal represented).value.apply ((checked.native.map X).apply parameter) =
        (Russell.decoded.reindexFamilyMap (sourceCode code motion left right).name).value.apply original :=
      (congrArg (fun map => map.apply parameter) (checked.converted selected X)).symm
    exact values.trans (congrArg (fun map => map.apply original)
      (classify_decoded (sourceCode code motion left right).name).symm)

end Whole

section Native

open SignatureNativePrefixNativePullbackDisplays (meaningPullback)
open SignatureNativePrefixBasedMotiveSite (start_index)

variable (type : CodeRead host site domain)

private abbrev domainMeaning := SignatureNativePrefixNativePullbackDisplays.meaning site type.code type.checked type.index type.agrees
private abbrev domainDisplay := meaningPullback site type.code type.checked type.index type.agrees

variable {written : RawTerm} (point : SignatureNativePrefixSourceIdentity.Endpoint type written)

private abbrev fits :
    point.value.thenMap (SignatureNativePrefixExpressions.projection P.paths) = (Morphism.id site.input).thenMap type.index :=
  start_index type point

private abbrev inFibre := lift (domainDisplay type).cartesian (Morphism.id site.input) point.value (fits type point)

theorem inFibre_read : (inFibre type point).thenMap (domainDisplay type).read = point.value :=
  lift_payload (domainDisplay type).cartesian (Morphism.id site.input) point.value (fits type point)

/-- The represented endpoint of the original native domain is a section
    of its actual relative pullback. The original host selection is unchanged. -/
def selectedEndpoint : SelectedMember (domainMeaning type) (domainDisplay type).motion written where
  inferred := point.inferred
  checked := point.checked
  member := point.member
  selected := point.selected
  value := inFibre type point
  sectionAt := lift_parameter (domainDisplay type).cartesian (Morphism.id site.input) point.value (fits type point)
  reads := member_reads_of_payload (domainMeaning type) (domainDisplay type).motion point.member (inFibre type point)
    (lift_parameter (domainDisplay type).cartesian (Morphism.id site.input) point.value (fits type point)) fun X => by
      have identity := congrArg (fun map => map.map X) (inFibre_read type point)
      exact (congrArg ((inFibre type point).map X).thenMap ((domainDisplay type).payload X).symm).trans
        ((congrArg (fun map => map.thenMap (nativeObservation X)) identity).trans (point.payload X).symm)

open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureNativePrefixResolvedMemberJCall (center accepted RepresentedProof)
open SignatureBasedSourceReindex (universeRead)

variable (start : SignatureNativePrefixSourceIdentity.Endpoint type first)
  {motive method : RawTerm} (call : JRead host scope (center type start).start motive method last proof)

private abbrev choice := (accepted type start call).selected

theorem endpoint_selected (source : Member host site last) :
    host.atMember type.code source.lexical = some (choice type start call).reached := by
  let picked := choice type start call
  have original : source.lexical.eraseCore = some (.member picked.rawEndpointCode picked.rawEndpoint) :=
    (by
      have found := call.endpointAt
      rw [source.checked] at found
      exact found.trans (congrArg some picked.endpointView))
  unfold Host.atMember
  rw [original]
  exact picked.endpointRead

/-- The output chart uses the endpoint actually converted by the
    original J kernel. Its native representation comes from the exact
    independently checked right-hand source member. -/
def reached (source : Member host site last) (typed : source.index = type.index) :
    SignatureNativePrefixSourceIdentity.Endpoint type last :=
  source.endpoint type (endpoint_selected type start call source)
    (fun X => congrArg (fun map => map.map X) typed)

variable (source : Member host site last) (typed : source.index = type.index)

private abbrev left := selectedEndpoint type start
private abbrev right := selectedEndpoint type (reached type start call source typed)
abbrev proofMotion := lexicalMotions (domainMeaning type) (domainDisplay type).motion
  (left type start) (right type start call source typed)

variable (read : ValueRead (proofMotion type start call source typed) host site proof)

private theorem proof_selected :
    host.atMember (sourceCode (domainMeaning type) (domainDisplay type).motion
      (left type start) (right type start call source typed)) read.lexical = some (choice type start call).path := by
  let picked := choice type start call
  have original : read.lexical.eraseCore = some (.member picked.rawProofCode picked.rawProof) := by
    have found := call.proofAt
    rw [read.checked] at found
    exact found.trans (congrArg some picked.proofView)
  unfold Host.atMember
  rw [original]
  exact picked.proofRead

private abbrev whole := read.native.thenMap
  (decode (domainMeaning type) (domainDisplay type).motion (left type start) (right type start call source typed))

/-- The raw proof port is obtained by decoding the already represented
    compact identity member, preserving both cubical axes. -/
def nativeLine : Morphism site.input (pathShape (totals P.paths)) :=
  (whole type start call source typed read).thenMap (pathMorphism (domainDisplay type).read)

theorem nativeLine_reads (sectionAt : read.index = Morphism.id site.input)
    (X : P.models.Obj) {d : Nat} (parameter : (site.input.space X).At d) :
    (nativeObservation (P := P) X).apply (((nativeLine type start call source typed read).map X).apply parameter) =
      (universeRead type.code.name).apply
        (((accepted type start call).selected.arguments.identity.apply ((site.chart X).apply parameter)).path) := by
  let left := left type start
  let right := right type start call source typed
  let picked := choice type start call
  let face := (read.native.map X).apply parameter
  let line := ((whole type start call source typed read).map X).apply parameter
  let lex := lexicalProjection (domainMeaning type) X
  have selected := section_reads (domainMeaning type) (domainDisplay type).motion left right read sectionAt
    (proof_selected type start call source typed read) X parameter
  have decode := decode_lexical (domainMeaning type) (domainDisplay type).motion left right X face
  have reads : lex.value.apply line = (picked.arguments.identity.apply ((site.chart X).apply parameter)).path :=
    (decode.symm.trans (congrArg (fun original =>
      (picked.meaning.proofDecode.apply original).2.value) selected)).trans
      (picked.path_cube ((site.chart X).apply parameter)).symm
  have rendering : lex.value.thenMap (universeRead type.code.name) =
      ((domainDisplay type).read.map X).thenMap (nativeObservation X) :=
    (congrArg lex.value.thenMap (classify_decoded type.code.name).symm).trans
      ((ambient_universal (Russell.decodeFibrant type.code.name) ((domainMeaning type).endpoint.family X) (site.chart X)
        (Russell.decodeFibrant_reindex _ _)).trans ((domainDisplay type).payload X).symm)
  exact (congrArg (fun map => map.apply line) rendering.symm).trans
    (congrArg (universeRead type.code.name).apply reads)

variable (sectionAt : read.index = Morphism.id site.input)

include sectionAt in
theorem nativeLine_lower :
    (nativeLine type start call source typed read).thenMap (endpointMorphism (totals P.paths) false) = start.value := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d parameter
  let localValue := (read.native.map X).apply parameter
  let base := ((identityDisplay (domainMeaning type) (domainDisplay type).motion
    (left type start) (right type start call source typed)).family X).family.projection
  let liftLine := ((whole type start call source typed read).map X).apply parameter
  let carrierMap := (domainDisplay type).read.map X
  have over : base.apply localValue = parameter :=
    congrArg (fun map => (map.map X).apply parameter) sectionAt
  have signed := SignatureNativePrefixMemberIdentitySemantics.proofLine_end (evaluated (domainMeaning type) (domainDisplay type).motion)
    (Morphism.id site.input) (members (domainMeaning type) (domainDisplay type).motion
      (left type start) (right type start call source typed))
    (members_at (domainMeaning type) (domainDisplay type).motion (left type start) (right type start call source typed)) X false
  have atEnd : ((ambient (domainMeaning type) (domainDisplay type).motion).space X).restrict liftLine (CubeSub.close false) =
      ((inFibre type start).map X).apply parameter :=
    (congrArg (fun map => map.apply localValue) signed).trans
      (congrArg ((inFibre type start).map X).apply over)
  exact (carrierMap.natural liftLine (CubeSub.close false)).trans
    ((congrArg carrierMap.apply atEnd).trans (congrArg (fun move => (move.map X).apply parameter) (inFibre_read type start)))

include sectionAt in
theorem nativeLine_index :
    (nativeLine type start call source typed read).thenMap (pathMorphism (SignatureNativePrefixExpressions.projection P.paths)) =
      type.index.thenMap (constantMorphism (indices P.paths)) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d parameter
  let localValue := (read.native.map X).apply parameter
  let base := ((identityDisplay (domainMeaning type) (domainDisplay type).motion
    (left type start) (right type start call source typed)).family X).family.projection
  let liftLine := ((whole type start call source typed read).map X).apply parameter
  have over : base.apply localValue = parameter :=
    congrArg (fun map => (map.map X).apply parameter) sectionAt
  have projects := SignatureNativePrefixMemberIdentitySemantics.proofLine_projects (evaluated (domainMeaning type) (domainDisplay type).motion)
    (Morphism.id site.input) (members (domainMeaning type) (domainDisplay type).motion
      (left type start) (right type start call source typed))
    (members_at (domainMeaning type) (domainDisplay type).motion (left type start) (right type start call source typed)) X
  have baseLine : ((projection (domainMeaning type).endpoint (domainDisplay type).motion).map X).apply liftLine =
      (site.input.space X).restrict parameter CubeSub.weaken :=
    (congrArg (fun map => map.apply localValue) projects).trans
      (congrArg (fun value => (site.input.space X).restrict value CubeSub.weaken) over)
  exact (congrArg (fun move => (move.map X).apply liftLine) (domainDisplay type).cartesian.square).trans
    ((congrArg (type.index.map X).apply baseLine).trans ((type.index.map X).natural parameter CubeSub.weaken).symm)

/-- All three obligations of the raw member-J proof port follow from an
    already checked compact proof section in the selected endpoint chart. -/
def representedProof : RepresentedProof type start call :=
  ⟨nativeLine type start call source typed read, nativeLine_lower type start call source typed read sectionAt,
    nativeLine_index type start call source typed read sectionAt,
    nativeLine_reads type start call source typed read sectionAt⟩

/-- The original raw path test accepts the synthesized port and returns
    the same represented proof. -/
theorem representedProof_replays :
    SignatureNativeRawMemberElimination.readProof type start call (nativeLine type start call source typed read) =
      some (representedProof type start call source typed read sectionAt) :=
  SignatureNativeRawMemberElimination.readProof_replays type start call
    (representedProof type start call source typed read sectionAt)

end Native

open SignatureNativeRawMemberElimination (readStart readMotive)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead readJ)
open SignatureNativePrefixResolvedMemberJCall (center)
open SignatureNativePrefixBasedMotiveSite (opened)

variable (type : CodeRead host site domain) {motive method : RawTerm}
  (body : ∀ start : SignatureNativePrefixSourceIdentity.Endpoint type first, Option (CodeRead host (opened type start) motive))
  (lower : Member host site first) (source : Member host site last) (base : Member host site method)
  (typed : source.index = type.index)

abbrev CompactReader :=
  ∀ (start : SignatureNativePrefixSourceIdentity.Endpoint type first)
    (call : JRead host scope (center type start).start motive method last proof),
    Option (ValueRead (proofMotion type start call source typed) host site proof)

/-- Run the original kernel and decode the already represented proof at
    its selected compact identity. The only post-check concerns the
    section projection and the strict motion of the emitted result. -/
def elaborateJ (proofs : CompactReader (first := first) (motive := motive) (method := method) (proof := proof) type source typed) :
    Option (Member host site (.memberJ domain first motive method last proof)) := by
  classical
  exact (readStart type lower).bind fun start =>
    (readJ host scope (center type start).start motive method last proof).bind fun call =>
      (body start).bind fun code =>
        (readMotive type start code base).bind fun prepared =>
          (proofs start call).bind fun read =>
            if sectionAt : read.index = Morphism.id site.input then
              SignatureNativeRawMemberElimination.Eliminate.finish type start prepared call
                (representedProof type start call source typed read sectionAt)
            else none

theorem elaborateJ_replays
    (proofs : CompactReader (first := first) (motive := motive) (method := method) (proof := proof) type source typed)
    {start : SignatureNativePrefixSourceIdentity.Endpoint type first} (startRead : readStart type lower = some start)
    (call : JRead host scope (center type start).start motive method last proof)
    (prepared : SignatureNativeRawMemberElimination.AtMotive (motive := motive) (method := method) type start)
    (bodyRead : body start = some prepared.code) (baseRead : base = prepared.method)
    (proofRead : ValueRead (proofMotion type start call source typed) host site proof)
    (found : proofs start call = some proofRead) (sectionAt : proofRead.index = Morphism.id site.input)
    (motion : SignatureNativeRawMemberElimination.Eliminate.ResultLaws type start prepared call
      (representedProof type start call source typed proofRead sectionAt)) :
    elaborateJ type body lower source base typed proofs =
      some (SignatureNativeRawMemberElimination.Eliminate.compile type start prepared call
        (representedProof type start call source typed proofRead sectionAt) motion) := by
  classical
  simp only [elaborateJ, startRead, Option.bind_some, call.replay, bodyRead, baseRead,
    SignatureNativeRawMemberElimination.readMotive_replays, found, dite_eq_left sectionAt,
    SignatureNativeRawMemberElimination.Eliminate.finish_replays type start prepared call _ motion]

end
end NatCubical.Glue.Sections.SignatureNativeRawMemberProof
