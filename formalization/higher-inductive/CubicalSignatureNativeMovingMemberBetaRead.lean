import CubicalSignatureNativeScopedBetaReader
import CubicalSignatureNativeUniqueMemberFillers

namespace NatCubical.Glue.Sections.SignatureNativeMovingMemberBetaRead

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (SectionAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedTermIdentity (readBased)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead)
open SignatureKaposiKovacsDisplayedPathOverChange
  (ambient_universal classify_decoded reindex_fibrant encoded_reindex_coordinates)
open SignatureBasedSourceReindex (betaBoundary_value)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixEndpointTotals (projection)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixBasedMotiveSite (opened refl arity chart chart_reflexivity prior chart_old binder)
open SignatureNativePrefixArityLimits (endpointMorphism pathMorphism constantMorphism lift)
open SignatureNativePrefixResolvedMemberJ (motiveTotal readMotive same_family wholeFiller selectedAt)
open SignatureNativeRawMemberElimination (Beta readStart readMotive)
open SignatureNativeUniqueMemberFillers (UniqueLower betaOfCarrier betaOfCarrier_reads)
open SignatureNativeScopedBetaReader (MemberLine ProofRead readMemberLine)
open SignatureNativePrefixMemberIdentitySemantics (evaluated line presentation)
open SignatureNativePrefixRelativeIdentityRequests (prescribed observe)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativeInstalledDecodedSpines (ResultNames)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawCodeFrontend (Read CodeSlots)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixExpressions (indices)
open SignatureNativeRawAutomaticDomains (checkedDomainsAtIndices indexCandidates domainsAtIndices)
open SignatureNativeRawMemberCarrierBridge (selectDomain toMember)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain point motive method : RawTerm} {type : CodeRead host site domain}
  (accepted : Beta (point := point) (motive := motive) (method := method) type)
  (chosen : MemberLine accepted)

private abbrev data := accepted.lexical.data
private abbrev resultTotal := motiveTotal type accepted.start accepted.interpretation accepted.motion
private abbrev over := projection accepted.interpretation.endpoint accepted.motion
private abbrev index := refl type accepted.start
private abbrev nativeEnds (side : Bool) := chosen.whole.thenMap (endpointMorphism (resultTotal accepted) side)

/-- The reversed chosen beta fill still lies over reflexivity's original
    constant contraction, in its full native dimension. -/
theorem projects : chosen.whole.thenMap (pathMorphism (over accepted)) =
    (index accepted).thenMap (constantMorphism (arity type accepted.start)) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let start := accepted.start
  let value := ((refl type start).map X).apply point
  let current := ((selectedAt type start accepted.lexical accepted.interpretation accepted.motion X accepted.laws)).apply value
  let native := ((wholeFiller type start accepted.lexical accepted.interpretation accepted.motion accepted.laws).map X).apply current
  let contraction := SignatureNativePrefixBasedContext.contraction (SignatureNativePrefixExpressions.projection P.paths)
    type.index start.value (SignatureNativePrefixBasedMotiveSite.start_index type start)
  have overNative : ((over accepted).map X).apply native =
      (contraction.map X).apply value :=
    congrArg (fun item => item.val.2) current.property
  have contracts : (contraction.map X).apply value = ((arity type start).space X).restrict value CubeSub.weaken :=
    congrArg (fun map => (map.map X).apply point)
      (SignatureNativePrefixBasedContext.contraction_reflexivity (SignatureNativePrefixExpressions.projection P.paths)
      type.index start.value (SignatureNativePrefixBasedMotiveSite.start_index type start))
  have selection := congrArg (fun map => map.apply point) (chosen.exactAt X)
  change ((over accepted).map X).apply ((chosen.whole.map X).apply point) = _
  rw [selection]
  change ((over accepted).map X).apply (((resultTotal accepted).space X).restrict native (reverseLineSub d)) = _
  refine (((over accepted).map X).natural native (reverseLineSub d)).symm.trans ?_
  exact (congrArg (fun name => ((arity type start).space X).restrict name (reverseLineSub d))
    (overNative.trans contracts)).trans
    ((((arity type start).space X).compose value CubeSub.weaken (reverseLineSub d)).trans
      (congrArg (fun sub => ((arity type start).space X).restrict value sub) (reverseLine_weaken d)))

private theorem endpoints_at (side : Bool) : (nativeEnds accepted chosen side).thenMap (over accepted) = index accepted := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let path := (chosen.whole.map X).apply point
  have overPath := congrArg (fun map => (map.map X).apply point) (projects accepted chosen)
  exact (((over accepted).map X).natural path (CubeSub.close side)).symm.trans
    ((congrArg (fun name => ((arity type accepted.start).space X).restrict name (CubeSub.close side)) overPath).trans
      (restrict_weaken_close ((arity type accepted.start).space X) ((index accepted).map X |>.apply point) side))

private abbrev nativeLine (X : P.models.Obj) := line (evaluated accepted.interpretation accepted.motion)
  (index accepted) (nativeEnds accepted chosen) (endpoints_at accepted chosen) X

private abbrev lexicalLine := (data accepted).decoded.motive.betaLine

private abbrev lexicalRead (X : P.models.Obj) := readMotive type accepted.start accepted.lexical accepted.interpretation X

private theorem line_base (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (chart type accepted.start X).apply ((nativeLine accepted chosen X).line point) =
      (lexicalLine accepted).line ((site.chart X).apply point) :=
  ((chart type accepted.start X).natural ((index accepted).map X |>.apply point) CubeSub.weaken).symm.trans
    (congrArg (fun value => (SignatureNativePrefixBasedMotiveSite.binder type accepted.start).scope.restrict value CubeSub.weaken)
      (congrArg (fun map => map.apply point) (chart_reflexivity type accepted.start X)))

private theorem line_ends (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) (side : Bool) :
    (lexicalRead accepted X).value.apply (((nativeLine accepted chosen X).endpoint side).apply point) =
      ((lexicalLine accepted).endpoint side).apply ((site.chart X).apply point) := by
  cases side
  · exact chosen.reads_face X point false
  · exact chosen.reads_face X point true

private theorem reads_beta (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (lexicalRead accepted X).value.apply ((chosen.whole.map X).apply point) =
      (data accepted).betaLineValue ((data accepted).computation.apply ((site.chart X).apply point)) :=
  (chosen.reads X point).trans ((betaBoundary_value (data accepted) accepted.lexical.body accepted.lexical.converted
    ((site.chart X).apply point)).trans ((data accepted).computation_line ((site.chart X).apply point)).symm)

abbrev display := presentation (evaluated accepted.interpretation accepted.motion) (index accepted)
  (nativeEnds accepted chosen) (endpoints_at accepted chosen)

theorem display_family (X : P.models.Obj) : (data accepted).betaFamily.reindex (site.chart X) = (display accepted chosen).family X :=
  reindex_fibrant (data accepted).family (accepted.interpretation.endpoint.family X)
    (lexicalLine accepted) (nativeLine accepted chosen X) (site.chart X) (chart type accepted.start X)
    (same_family type accepted.start accepted.lexical accepted.interpretation X)
    (line_base accepted chosen X) (line_ends accepted chosen X)

private def relativeName := lift (prescribed (over accepted) (index accepted)
      (nativeEnds accepted chosen) (endpoints_at accepted chosen))
    (observe (over accepted)) (Morphism.id site.input) chosen.whole fun X => by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · funext side
    rfl
  · exact (congrArg (fun map => (map.map X).apply point) (projects accepted chosen)).symm

def compactValue := (relativeName accepted chosen).thenMap (display accepted chosen).pack

private theorem compact_parameter (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    ((compactValue accepted chosen).map X |>.apply point).1 = point :=
  congrArg (fun map => map.apply (((relativeName accepted chosen).map X).apply point))
    ((display accepted chosen).backward_over X)

private theorem compact_line (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    ((SmallDisplayedPaths.encodeMap (accepted.interpretation.endpoint.family X) (nativeLine accepted chosen X)).apply
      (((compactValue accepted chosen).map X).apply point)).2.value = (chosen.whole.map X).apply point :=
  congrArg (fun item => item.val.2)
    (((display accepted chosen).read X).forward_backward (((relativeName accepted chosen).map X).apply point))

private def lexicalDisplay (X : P.models.Obj) :=
  (data accepted).betaFamily.family.realizedMap (site.chart X) (congrArg Fibrant.family (display_family accepted chosen X))

/-- Reading the compact section back into the written context gives the
    actual member emitted by the ordinary checker. -/
theorem compact_reads (X : P.models.Obj) :
    ((compactValue accepted chosen).map X).thenMap (lexicalDisplay accepted chosen X).value =
      (site.chart X).thenMap (data accepted).computation := by
  apply Map.equal_of_apply_eq
  intro d point
  let native := ((compactValue accepted chosen).map X).apply point
  let project := lexicalDisplay accepted chosen X
  let actual := project.value.apply native
  let expected := (data accepted).computation.apply ((site.chart X).apply point)
  let encode := SmallDisplayedPaths.encodeMap (data accepted).family (lexicalLine accepted)
  let decode := SmallDisplayedPaths.decodeMap (data accepted).family (lexicalLine accepted)
  have base := (project.over native).trans (congrArg (site.chart X).apply (compact_parameter accepted chosen X point))
  have coord := (encoded_reindex_coordinates (data accepted).family (accepted.interpretation.endpoint.family X)
    (lexicalLine accepted) (nativeLine accepted chosen X) (site.chart X) (chart type accepted.start X)
    (same_family type accepted.start accepted.lexical accepted.interpretation X) (line_base accepted chosen X)
    (line_ends accepted chosen X) native).trans
      ((congrArg (lexicalRead accepted X).value.apply (compact_line accepted chosen X point)).trans
        (reads_beta accepted chosen X point))
  have encoded : encode.apply actual = encode.apply expected :=
    Sigma.ext base (PathLine.Member.heq_value base coord)
  have roundTrip (value : (data accepted).betaFamily.family.total.At d) : decode.apply (encode.apply value) = value :=
    Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.decode_encode value.2))
  exact (roundTrip actual).symm.trans ((congrArg decode.apply encoded).trans (roundTrip expected))

private theorem observe_transport {A : Context.{u}} {code : Map A russellUniverse.{u}} {family : Fibrant.{u+1,u} A}
    (same : Russell.decodeFibrant code = family) (member : SectionAt family) :
    observeMember (cast (congrArg SectionAt same.symm) member) =
      member.term.name.thenMap (Russell.classifyTotal family).value := by
  cases same
  exact congrArg member.term.name.thenMap (classify_decoded code).symm

private abbrev checked := CoreRead.memberBeta accepted.computation.center.codeAt accepted.computation.center.memberAt
  accepted.computation.data

private def valueRead : ValueRead (display accepted chosen).motions host site (.memberBeta domain point motive method) where
  lexical := .core (.member (checked accepted).code (checked accepted).member)
  checked := (checked accepted).checked
  code := (checked accepted).code
  member := (checked accepted).member
  erased := rfl
  native := compactValue accepted chosen
  observes X := by
    have observation := observe_transport (data accepted).betaCode_decodes
      (⟨⟨(data accepted).computation, .computation (data accepted) accepted.lexical.body accepted.lexical.converted⟩,
        (data accepted).computation_at⟩ : SectionAt (data accepted).betaFamily)
    exact (congrArg (site.chart X).thenMap observation).trans
      ((congrArg (fun map => map.thenMap (Russell.classifyTotal (data accepted).betaFamily).value)
        (compact_reads accepted chosen X).symm).trans
        (congrArg ((compactValue accepted chosen).map X).thenMap
          (ambient_universal _ _ _ (display_family accepted chosen X))))

def compact : ProofRead host site (.memberBeta domain point motive method) :=
  ⟨(display accepted chosen).endpoint, (display accepted chosen).motions, valueRead accepted chosen,
    Morphism.ext (funext fun X => Map.equal_of_apply_eq (compact_parameter accepted chosen X))⟩

/-- The existing unique-relative-lift theorem is one constructive source
    of a strict whole beta line. -/
def fromUniqueCarrier (unique : UniqueLower (SignatureNativePrefixExpressions.projection P.paths)) : MemberLine accepted :=
  ⟨betaOfCarrier accepted unique, betaOfCarrier_reads accepted unique⟩

section Runtime

variable (type : CodeRead host site domain) (first : Member host site point) (methodRead : Member host site method)
  (body : ∀ start : SignatureNativePrefixSourceIdentity.Endpoint type point,
    Option (CodeRead host (opened type start) motive))

/-- Compile the original moving member beta from its reached children.
    Only the actual chosen CCHM line is tested for strictness. -/
def read (names : ResultNames host scope) : Option (MemberRead host site (.memberBeta domain point motive method)) :=
  (readMemberLine type first methodRead body).bind fun ⟨accepted, line⟩ =>
    let proof := compact accepted line
    (names proof.value.code).map proof.named

end Runtime

section Slots

variable (type : CodeRead host site domain) (start : SignatureNativePrefixSourceIdentity.Endpoint type point)

def motiveOpening : Substitution (opened type start) site :=
  ⟨prior type start, (binder type start).forget, chart_old type start⟩

/-- The genuine member motive shifts all earlier code slots past its
    new endpoint and proof. No independent code is assigned at those slots. -/
def openedCodes (codes : CodeSlots host site) : CodeSlots host (opened type start) where
  variableAt
    | 0 | 1 => none
    | slot + 2 => (codes.variableAt slot).map
      (Read.retain slot (motiveOpening type start) (ScopeWeakening.motive scope (binder type start)) rfl)

theorem openedCodes_older (codes : CodeSlots host site) (slot : Nat) :
    (openedCodes type start codes).variableAt (slot + 2) = (codes.variableAt slot).map
      (Read.retain slot (motiveOpening type start) (ScopeWeakening.motive scope (binder type start)) rfl) := rfl

variable (choices : Choices B host) (codes : CodeSlots host site) (names : ResultNames host scope)
  (first : MemberRead host site point) (method : MemberRead host site method)

private def carrierAtIndex {source : RawTerm} (member : MemberRead host site source) (index : Morphism site.input (indices P.paths)) :
    Option (Member host site source) :=
  (selectDomain member (domainsAtIndices member.type [index])).map fun selected =>
    toMember member selected.code selected.fits

private def preparedAt {methodSource : RawTerm} (names : ResultNames host scope)
    (type : CodeRead host site domain) (start : SignatureNativePrefixSourceIdentity.Endpoint type point)
    (checked : SignatureKaposiKovacsDisplayedTermIdentity.BasedRead host scope (binder type start) motive methodSource)
    (method : MemberRead host site methodSource) (body : CodeRead host (opened type start) motive) :
    Option (MemberRead host site (.memberBeta domain point motive methodSource)) :=
  (carrierAtIndex method ((refl type start).thenMap body.index)).bind fun methodValue =>
    (readMotive type start body methodValue).bind fun selected =>
      let accepted : Beta (point := point) (motive := motive) (method := methodSource) type := ⟨start, checked, selected⟩
      (SignatureNativeScopedBetaReader.strictMemberLine accepted).bind fun line =>
        let proof := compact accepted line
        (names proof.value.code).map proof.named

private def fromDomain {methodSource : RawTerm} (choices : Choices B host) (codes : CodeSlots host site)
    (names : ResultNames host scope) (first : MemberRead host site point) (method : MemberRead host site methodSource)
    (type : CodeRead host site domain) : Option (MemberRead host site (.memberBeta domain point motive methodSource)) :=
  (carrierAtIndex first type.index).bind fun pointValue =>
    (readStart type pointValue).bind fun start =>
      (readBased host scope (binder type start) motive methodSource).bind fun checked =>
        (choices.read (openedCodes type start codes) motive).bind fun body =>
          (checkedDomainsAtIndices body.tree.checked (indexCandidates (opened type start).generated)).findSome?
            (preparedAt names type start checked method)

/-- Use the recursively reached point and method and the actual decoded
    type. Recover the motive at its opened site using the retained code
    table and require each child to be at the selected native index. -/
def readFromSlots {methodSource : RawTerm} (choices : Choices B host) (codes : CodeSlots host site)
    (type : Read host site domain) (first : MemberRead host site point) (method : MemberRead host site methodSource)
    (names : ResultNames host scope) : Option (MemberRead host site (.memberBeta domain point motive methodSource)) :=
  (checkedDomainsAtIndices type.tree.checked (indexCandidates site.generated)).findSome?
    (fromDomain choices codes names first method)

end Slots
end
end NatCubical.Glue.Sections.SignatureNativeMovingMemberBetaRead
