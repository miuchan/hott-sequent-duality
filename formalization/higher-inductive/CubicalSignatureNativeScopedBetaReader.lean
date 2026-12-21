import CubicalSignatureNativePrefixMovingCodeBeta
import CubicalSignatureKaposiKovacsDisplayedDecodedSpineCore
import CubicalSignatureNativeInstalledDecodedSpines
import CubicalSignatureNativeRawMemberElimination

namespace NatCubical.Glue.Sections.SignatureNativeScopedBetaReader

open SignatureIdentityCompiler (Context Binder)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureSurface (MemberAt)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (liftValue liftValue_over lifted_name)
open SignatureNativePrefixDecodedMemberSites (includeTotal includeTotal_over)
open SignatureNativePrefixCodeLineEndpointSubstitution (includeFamily)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeInstalledDecodedSpines (ResultName ResultNames nameAt)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativePrefixRawCodeElimination (FixedChart fixedFamily fixedMotion externalBeta readCodeBeta)
open SignatureNativePrefixMemberJSource (readMemberBeta)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureKaposiKovacsDisplayedPathOverChange (classify_decoded ambient_universal)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (applyPaths constant)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- A beta proof is a strict section in its original result family, with
    the whole path retained by the actual CCHM computation. -/
structure ProofRead (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) where
  endpoint : Endpoint site.input
  motion : Motions endpoint
  value : ValueRead motion host site source
  sectionAt : value.index = Morphism.id site.input

namespace ProofRead

variable {source : RawTerm} (proof : ProofRead host site source)

private theorem readsClassifier (X : P.models.Obj) :
    (proof.endpoint.family X).classify = (site.chart X).thenMap proof.value.code := by
  have rawCode : (observeMember proof.value.member).thenMap Russell.decoded.projection = proof.value.code :=
    Map.equal_of_apply_eq fun point =>
      ((Russell.decoded.reindexFamilyMap proof.value.code).over (proof.value.member.term.name.apply point)).trans
        (congrArg proof.value.code.apply (proof.value.member.atParameter point))
  have chosenCode : ((proof.value.native.map X).thenMap (Russell.classifyTotal (proof.endpoint.family X)).value).thenMap
      Russell.decoded.projection = (proof.endpoint.family X).classify := by
    apply Map.equal_of_apply_eq
    intro d point
    let family := proof.endpoint.family X
    exact ((Russell.classifyTotal family).over ((proof.value.native.map X).apply point)).trans
      (congrArg family.classify.apply (congrArg (fun move => (move.map X).apply point) proof.sectionAt))
  exact chosenCode.symm.trans
    ((congrArg (fun map : Map (site.input.space X) Russell.decoded.total => map.thenMap Russell.decoded.projection)
      (proof.value.observes X).symm).trans (congrArg (site.chart X).thenMap rawCode))

variable (name : ResultName host scope proof.value.code)

private theorem names (X : P.models.Obj) :
    (proof.endpoint.family X).classify = (site.chart X).thenMap name.code.name :=
  (proof.readsClassifier X).trans (congrArg (site.chart X).thenMap name.exactName.symm)

private def meaning : Meaning host site name.source :=
  ⟨name.code, name.checked, Action.ofEndpoint site proof.endpoint (proof.names name)⟩

private theorem meaning_endpoint : (proof.meaning name).endpoint = proof.endpoint :=
  Action.ofEndpoint_exact site proof.endpoint (proof.names name)

private def retag {domain : RawTerm} (type : Meaning host site domain) {E : Endpoint site.input} {motion : Motions E}
    (same : type.endpoint = E) (value : ValueRead motion host site source)
    (sectionAt : value.index = Morphism.id site.input) : SectionRead type (same.symm ▸ motion) source := by
  cases same
  exact ⟨value, sectionAt⟩

/-- Attach the original caller type, keeping the exact beta section and
    whole motion returned by the selected geometric evaluation. -/
def named : MemberRead host site source :=
  ⟨name.source, proof.meaning name, (proof.meaning_endpoint name).symm ▸ proof.motion,
    retag (proof.meaning name) (proof.meaning_endpoint name) proof.value proof.sectionAt⟩

theorem named_endpoint : (proof.named name).type.endpoint = proof.endpoint := proof.meaning_endpoint name

theorem named_motion : HEq (proof.named name).paths proof.motion := eqRec_heq _ _

end ProofRead

section Fixed

private abbrev ChartArrows (site : Site P.paths scope) :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), site.chart X = (site.input.change f).thenMap (site.chart Y)

private abbrev ChartMotions (site : Site P.paths scope) :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (site.chart (P.paths f).apex).thenMap (constant scope.total) =
      (site.input.motion f).thenMap (applyPaths (site.chart Y))

/-- Recognize exactly the lexical charts that give a strict morphism
    into the fixed external scope. Both arrow and motion laws are checked. -/
def detectFixed (site : Site P.paths scope) : Option (FixedChart site) := by
  classical
  exact if coherent : ChartArrows site ∧ ChartMotions site then
    some ⟨⟨site.chart, coherent.1, coherent.2⟩, fun _ => rfl⟩ else none

theorem detectFixed_replays (chart : FixedChart site) : detectFixed site = some chart := by
  classical
  have same : chart.lexical.map = site.chart := funext chart.names
  have arrows : ChartArrows site := by
    unfold ChartArrows
    rw [← same]
    exact chart.lexical.natural
  have motions : ChartMotions site := by
    unfold ChartMotions
    rw [← same]
    exact chart.lexical.preserves
  unfold detectFixed
  rw [dite_eq_left (show ChartArrows site ∧ ChartMotions site from ⟨arrows, motions⟩)]
  have exactly : (⟨site.chart, arrows, motions⟩ : Morphism site.input (SignatureNativePrefixExpressions.external P.paths scope.total)) =
      chart.lexical := Morphism.ext same.symm
  cases chart
  congr

variable (chart : FixedChart site) {source : RawTerm}

private def fixedCore (checked : CoreRead host scope source) : ValueRead (fixedMotion P checked.code) host site source where
  lexical := .core (.member checked.code checked.member)
  checked := checked.checked
  code := checked.code
  member := checked.member
  erased := rfl
  native := chart.lexical.thenMap (externalMap checked.member.term.name)
  observes X := (congrArg (fun map => map.thenMap (observeMember checked.member)) (chart.names X).symm).trans
    (congrArg ((chart.lexical.map X).thenMap checked.member.term.name).thenMap (classify_decoded checked.code).symm)

private theorem fixedCore_index (checked : CoreRead host scope source) : (fixedCore chart checked).index = chart.lexical :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point => checked.member.atParameter ((chart.lexical.map X).apply point))

private def pullFixed {code : Map scope.total russellUniverse.{u}}
    (fixed : ValueRead (fixedMotion P code) host site source) (sectionAt : fixed.index = chart.lexical) :
    ProofRead host site source :=
  let endpoint := fixedFamily P code
  let motion := fixedMotion P code
  let same : fixed.native.thenMap (projection endpoint motion) = (Morphism.id site.input).thenMap chart.lexical :=
    sectionAt.trans (Morphism.ext rfl)
  let native := liftValue endpoint motion chart.lexical (Morphism.id _) fixed.native same
  ⟨reindex endpoint chart.lexical, reindexMotions endpoint chart.lexical motion,
    ⟨fixed.lexical, fixed.checked, fixed.code, fixed.member, fixed.erased, native,
      fun X => (fixed.observes X).trans (lifted_name endpoint motion chart.lexical (Morphism.id _) fixed.native same X).symm⟩,
    liftValue_over endpoint motion chart.lexical (Morphism.id _) fixed.native same⟩

def ofFixedCore (checked : CoreRead host scope source) : ProofRead host site source :=
  pullFixed chart (fixedCore chart checked) (fixedCore_index chart checked)

variable {start domain point motive method : RawTerm}

/-- Use the original checked member beta and its chosen compact CCHM
    proof in the detected strict chart. -/
def fixedMember (accepted : SignatureNativePrefixMemberJSource.Computation host scope domain point motive method) :
    ProofRead host site (.memberBeta domain point motive method) :=
  ofFixedCore chart (CoreRead.memberBeta accepted.center.codeAt accepted.center.memberAt accepted.data)

/-- The fixed code beta uses the same original kernel computation as
    the raw checker, pulled to the actual reached arity. -/
def fixedCode (accepted : SignatureNativePrefixRawCodeElimination.Computation host scope start motive method) :
    ProofRead host site (.codeBeta start motive method) :=
  let read := externalBeta chart accepted
  let atBase : read.index = chart.lexical :=
    Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point => accepted.member.atParameter ((chart.lexical.map X).apply point))
  pullFixed chart read atBase

end Fixed

def fixedProof (site : Site P.paths scope) : (source : RawTerm) → Option (ProofRead host site source)
  | .memberBeta domain point motive method => (detectFixed site).bind fun chart =>
    (readMemberBeta host scope domain point motive method).map (fixedMember chart)
  | .codeBeta start motive method => (detectFixed site).bind fun chart =>
    (readCodeBeta host scope start motive method).map (fixedCode chart)
  | _ => none

def read (names : ResultNames host scope) (source : RawTerm) : Option (MemberRead host site source) :=
  (fixedProof site source).bind fun proof => (names proof.value.code).map proof.named

/-- A variable motive gives a written result code at reflexivity. Use
    the original elimination and method as the beta type's endpoints. -/
def writtenBetaType : RawTerm → Option RawTerm
  | .codeBeta point (.variable 1) method =>
    some (.memberIdentity point (.codeJ point (.variable 1) method point (.codeRefl point)) method)
  | .codeBeta point (.variable (slot + 2)) method =>
    some (.memberIdentity (.variable slot) (.codeJ point (.variable (slot + 2)) method point (.codeRefl point)) method)
  | .memberBeta domain point (.variable (slot + 2)) method =>
    some (.memberIdentity (.variable slot)
      (.memberJ domain point (.variable (slot + 2)) method point (.memberRefl domain point)) method)
  | _ => none

/-- Check the proposed written identity in the original scope. The
    candidate succeeds only at the exact classifier emitted by the beta kernel. -/
def namesWithBeta (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) (names : ResultNames host scope) :
    ResultNames host scope :=
  fun expected => ((writtenBetaType source).bind fun candidate => nameAt host scope candidate expected).orElse
    fun _ => names expected

theorem fixedProof_member_replays {domain point motive method : RawTerm} (chart : FixedChart site)
    (found : SignatureNativePrefixMemberJSource.Computation host scope domain point motive method) :
    fixedProof site (.memberBeta domain point motive method) = some (fixedMember chart found) := by
  rw [fixedProof, detectFixed_replays chart, Option.bind_some, found.replays, Option.map_some]

theorem fixedProof_code_replays {start motive method : RawTerm} (chart : FixedChart site)
    (found : SignatureNativePrefixRawCodeElimination.Computation host scope start motive method) :
    fixedProof site (.codeBeta start motive method) = some (fixedCode chart found) := by
  rw [fixedProof, detectFixed_replays chart, Option.bind_some, found.replays, Option.map_some]

theorem read_replays {source : RawTerm} (names : ResultNames host scope) (proof : ProofRead host site source)
    (found : fixedProof site source = some proof) (named : ResultName host scope proof.value.code)
    (namedAt : names proof.value.code = some named) :
    read names source = some (proof.named named) := by
  rw [read, found, Option.bind_some, namedAt, Option.map_some]

section MovingCode

open SignatureNativePrefixRawCodeElimination (Computation)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center opened refl)
open SignatureNativePrefixMovingCodeBeta (KernelSelection input atModel betaDisplay valueRead valueRead_section)

variable {start motive method : RawTerm} {U : Universe P}
  (accepted : Computation host scope start motive method) (center : Center host site U start accepted.point)
  (meaning : Meaning host (opened center) motive) (motion : Motions meaning.endpoint)
  (methodRead : ValueRead motion host site method) (atRefl : methodRead.index = refl center)

private abbrev chosen := atModel accepted center meaning motion methodRead atRefl

private abbrev arity := input accepted center meaning motion methodRead atRefl

private abbrev ChosenNaturality :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    ((chosen accepted center meaning motion methodRead atRefl X).thenMap
      ((arity accepted center meaning motion methodRead atRefl).change f)) =
      (site.input.change f).thenMap (chosen accepted center meaning motion methodRead atRefl Y)

private abbrev ChosenMotion :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    ((chosen accepted center meaning motion methodRead atRefl (P.paths f).apex).thenMap
      ((arity accepted center meaning motion methodRead atRefl).motion f)) =
      (site.input.motion f).thenMap (applyPaths (chosen accepted center meaning motion methodRead atRefl Y))

/-- Check strict naturality and whole motion of the original per-model
    CCHM fills. Successful selection uses those exact fills. -/
def strictSelection : Option (KernelSelection accepted center meaning motion methodRead atRefl) := by
  classical
  exact if coherent : ChosenNaturality accepted center meaning motion methodRead atRefl ∧
      ChosenMotion accepted center meaning motion methodRead atRefl then
    some ⟨⟨chosen accepted center meaning motion methodRead atRefl, coherent.1, coherent.2⟩, fun _ => rfl⟩
  else none

theorem strictSelection_replays (selection : KernelSelection accepted center meaning motion methodRead atRefl) :
    strictSelection accepted center meaning motion methodRead atRefl = some selection := by
  classical
  have maps : selection.select.map = chosen accepted center meaning motion methodRead atRefl := funext selection.exactAt
  have arrows : ChosenNaturality accepted center meaning motion methodRead atRefl := by
    unfold ChosenNaturality
    rw [← maps]
    exact selection.select.natural
  have motions : ChosenMotion accepted center meaning motion methodRead atRefl := by
    unfold ChosenMotion
    rw [← maps]
    exact selection.select.preserves
  unfold strictSelection
  rw [dite_eq_left (show ChosenNaturality accepted center meaning motion methodRead atRefl ∧
    ChosenMotion accepted center meaning motion methodRead atRefl from ⟨arrows, motions⟩)]
  have exactly : (⟨chosen accepted center meaning motion methodRead atRefl, arrows, motions⟩ :
      Morphism site.input (arity accepted center meaning motion methodRead atRefl)) = selection.select :=
    Morphism.ext maps.symm
  cases selection
  congr

def movingCode (selection : KernelSelection accepted center meaning motion methodRead atRefl) :
    ProofRead host site (.codeBeta start motive method) :=
  ⟨(betaDisplay accepted center meaning motion methodRead atRefl selection).endpoint,
    (betaDisplay accepted center meaning motion methodRead atRefl selection).motions,
    valueRead accepted center meaning motion methodRead atRefl selection,
    valueRead_section accepted center meaning motion methodRead atRefl selection⟩

def readMovingCode (names : ResultNames host scope) : Option (MemberRead host site (.codeBeta start motive method)) :=
  (strictSelection accepted center meaning motion methodRead atRefl).bind fun selection =>
    let proof := movingCode accepted center meaning motion methodRead atRefl selection
    (names proof.value.code).map proof.named

theorem readMovingCode_replays (names : ResultNames host scope)
    (selection : KernelSelection accepted center meaning motion methodRead atRefl)
    (name : ResultName host scope (movingCode accepted center meaning motion methodRead atRefl selection).value.code)
    (namedAt : names (movingCode accepted center meaning motion methodRead atRefl selection).value.code = some name) :
    readMovingCode accepted center meaning motion methodRead atRefl names =
      some ((movingCode accepted center meaning motion methodRead atRefl selection).named name) := by
  rw [readMovingCode, strictSelection_replays accepted center meaning motion methodRead atRefl selection, Option.bind_some]
  change (names (movingCode accepted center meaning motion methodRead atRefl selection).value.code).map _ = _
  rw [namedAt, Option.map_some]

end MovingCode

section ReachedMovingCode

open SignatureNativePrefixRawCodeElimination (Computation)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center opened refl prior chart_prior)
open SignatureNativeRawCodeFrontend (Read CodeSlots)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativePrefixTermExpressions (Substitution)

variable {start motive method : RawTerm} (accepted : Computation host scope start motive method)

/-- Evaluate the actual starting code on its reached native arity.
    Reflexivity uses that same arity and its whole model motion. -/
def reachedUniverse : Universe P where
  arity := site.input
  generated := site.generated
  observe X := (site.chart X).thenMap accepted.point.name

def reachedCenter : Center host site (reachedUniverse (site := site) accepted) start accepted.point :=
  ⟨accepted.pointAt, Morphism.id site.input, fun _ => rfl⟩

def reachedOpening : Substitution (opened (reachedCenter (site := site) accepted)) site :=
  ⟨prior (reachedCenter accepted), (Binder.codes accepted.point.name).forget, chart_prior (reachedCenter accepted)⟩

/-- Shift the original code slots through the true opened motive. The
    two added lexical slots are reserved for the endpoint and proof. -/
def reachedCodes (codes : CodeSlots host site) : CodeSlots host (opened (reachedCenter (site := site) accepted)) where
  variableAt
    | 0 | 1 => none
    | slot + 2 => (codes.variableAt slot).map
      (Read.retain slot (reachedOpening accepted) (ScopeWeakening.motive scope (Binder.codes accepted.point.name)) rfl)

theorem reachedCodes_older (codes : CodeSlots host site) (slot : Nat) :
    (reachedCodes accepted codes).variableAt (slot + 2) = (codes.variableAt slot).map
      (Read.retain slot (reachedOpening accepted) (ScopeWeakening.motive scope (Binder.codes accepted.point.name)) rfl) := rfl

variable (body : Read host (opened (reachedCenter (site := site) accepted)) motive)

private abbrev atReflexivity := refl (reachedCenter (site := site) accepted)
private abbrev bodyMotion := body.tree.motions body.leaves
private abbrev methodEndpoint := reindex body.tree.evaluate.endpoint (atReflexivity accepted)
private abbrev methodMotion := reindexMotions body.tree.evaluate.endpoint (atReflexivity accepted) (bodyMotion accepted body)

private def embedMethod (stored : ValueRead (methodMotion accepted body) host site method)
    (sectionAt : stored.index = Morphism.id site.input) :
    {methodRead : ValueRead (bodyMotion accepted body) host site method // methodRead.index = atReflexivity accepted} := by
  let bodyAt := body.tree.evaluate.endpoint
  let arity := atReflexivity (site := site) accepted
  let motion := bodyMotion accepted body
  let inclusion := includeTotal bodyAt motion arity
  let value : ValueRead motion host site method :=
    ⟨stored.lexical, stored.checked, stored.code, stored.member, stored.erased, stored.native.thenMap inclusion, fun X =>
      (stored.observes X).trans
        (congrArg (stored.native.map X).thenMap (ambient_universal (bodyAt.family X)
          ((methodEndpoint accepted body).family X) (arity.map X) rfl).symm)⟩
  refine ⟨value, ?_⟩
  have square := includeTotal_over bodyAt motion arity
  exact (congrArg stored.native.thenMap square).trans
    (congrArg (fun prior => prior.thenMap arity) sectionAt)

private def alignMethod {source target : Endpoint site.input} {before : Motions source} {after : Motions target}
    (stored : ValueRead before host site method) (sectionAt : stored.index = Morphism.id site.input)
    (same : source = target) (paths : HEq before after) :
    {read : ValueRead after host site method // read.index = Morphism.id site.input} := by
  cases same
  cases paths
  exact ⟨stored, sectionAt⟩

/-- The existing reached method is used at the true reflexivity index
    after its endpoint and whole section motion match the opened motive. -/
def reachedMethod (stored : MemberRead host site method) :
    Option {read : ValueRead (bodyMotion accepted body) host site method // read.index = atReflexivity accepted} := by
  classical
  exact if same : stored.type.endpoint = methodEndpoint accepted body then
    if agrees : HEq stored.paths (methodMotion accepted body) then
      let methodRead := alignMethod stored.sectionRead.value stored.sectionRead.sectionAt same agrees
      some (embedMethod accepted body methodRead.val methodRead.property)
    else none
  else none

/-- Recheck the literal code beta, read its motive at the actual opened
    site and retain the reached method only at that motive's reflexivity. -/
def readMovingAt (names : ResultNames host scope)
    (motiveAt : (accepted : Computation host scope start motive method) →
      Option (Read host (opened (reachedCenter (site := site) accepted)) motive))
    (methodRead : MemberRead host site method) : Option (MemberRead host site (.codeBeta start motive method)) :=
  (readCodeBeta host scope start motive method).bind fun accepted =>
    (motiveAt accepted).bind fun motive =>
      (reachedMethod accepted motive methodRead).bind fun prepared =>
        readMovingCode accepted (reachedCenter accepted) motive.tree.evaluate (motive.tree.motions motive.leaves)
          prepared.val prepared.property names

/-- The scoped moving-code beta reader derives its opened motive from
    the stored code slots and uses the original reached method section. -/
def readMovingFromSlots (choices : Choices B host) (codes : CodeSlots host site) (names : ResultNames host scope)
    (methodRead : MemberRead host site method) : Option (MemberRead host site (.codeBeta start motive method)) :=
  readMovingAt names (fun accepted => choices.read (reachedCodes accepted codes) motive) methodRead

end ReachedMovingCode

section ReachedMemberBeta

open BoundSides (CubeSub)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixBasedMotiveSite (opened)
open SignatureNativePrefixResolvedMemberJ (motiveTotal readMotive)
open SignatureNativeRawMemberElimination (Beta readBeta)
open SignatureNativePrefixArityLimits (pathShape)

variable {domain point motive method : RawTerm} {type : CodeRead host site domain}
  (accepted : Beta (point := point) (motive := motive) (method := method) type)

private abbrev motiveShape := motiveTotal type accepted.start accepted.interpretation accepted.motion

private abbrev LineArrows :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (accepted.lineAt X).thenMap ((pathShape (motiveShape accepted)).change f) =
      (site.input.change f).thenMap (accepted.lineAt Y)

private abbrev LineMotion :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (accepted.lineAt (P.paths f).apex).thenMap ((pathShape (motiveShape accepted)).motion f) =
      (site.input.motion f).thenMap (applyPaths (accepted.lineAt Y))

/-- The moving member beta is tested on the whole original selected
    lines in its actual interpreted motive. -/
structure MemberLine where
  whole : Morphism site.input (pathShape (motiveShape accepted))
  exactAt : ∀ X, whole.map X = accepted.lineAt X

def strictMemberLine : Option (MemberLine accepted) := by
  classical
  exact if coherent : LineArrows accepted ∧ LineMotion accepted then
    some ⟨⟨accepted.lineAt, coherent.1, coherent.2⟩, fun _ => rfl⟩ else none

theorem strictMemberLine_replays (line : MemberLine accepted) : strictMemberLine accepted = some line := by
  classical
  have maps : line.whole.map = accepted.lineAt := funext line.exactAt
  have arrows : LineArrows accepted := by
    unfold LineArrows
    rw [← maps]
    exact line.whole.natural
  have motions : LineMotion accepted := by
    unfold LineMotion
    rw [← maps]
    exact line.whole.preserves
  unfold strictMemberLine
  rw [dite_eq_left (show LineArrows accepted ∧ LineMotion accepted from ⟨arrows, motions⟩)]
  have exactly : (⟨accepted.lineAt, arrows, motions⟩ : Morphism site.input (pathShape (motiveShape accepted))) = line.whole :=
    Morphism.ext maps.symm
  cases line
  congr

theorem MemberLine.reads {accepted : Beta (point := point) (motive := motive) (method := method) type}
    (line : MemberLine accepted) (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (readMotive type accepted.start accepted.lexical accepted.interpretation X).value.apply ((line.whole.map X).apply point) =
      accepted.computation.line.value ((site.chart X).apply point) := by
  rw [line.exactAt X]
  exact accepted.valueAt_reads X point

theorem MemberLine.reads_face {accepted : Beta (point := point) (motive := motive) (method := method) type}
    (line : MemberLine accepted) (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) (side : Bool) :
    (readMotive type accepted.start accepted.lexical accepted.interpretation X).value.apply
      (((motiveShape accepted).space X).restrict ((line.whole.map X).apply point) (CubeSub.close side)) =
        (accepted.computation.line.endpoint side).apply ((site.chart X).apply point) := by
  rw [line.exactAt X]
  exact accepted.valueAt_face X point side

/-- Read the original member beta from its reached operands and retain
    the resulting whole line when it is strict in the compared models. -/
def readMemberLine (type : CodeRead host site domain) (first : Member host site point) (methodRead : Member host site method)
    (body : ∀ start : SignatureNativePrefixSourceIdentity.Endpoint type point,
      Option (CodeRead host (opened type start) motive)) :
    Option ((result : Beta (point := point) (motive := motive) (method := method) type) × MemberLine result) :=
  (readBeta type body first methodRead).bind fun accepted =>
    (strictMemberLine accepted).map fun line => ⟨accepted, line⟩

end ReachedMemberBeta

end
end NatCubical.Glue.Sections.SignatureNativeScopedBetaReader
