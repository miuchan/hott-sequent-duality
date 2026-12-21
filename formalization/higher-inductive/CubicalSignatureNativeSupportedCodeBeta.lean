import CubicalSignatureNativeSupportedCodeJResolution
import CubicalSignatureNativeCommonArgumentSpine
import CubicalSignatureNativePrefixMovingCodeBeta

namespace NatCubical.Glue.Sections.SignatureNativeSupportedCodeBeta

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (SectionAt Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeSupportedBasedCodeMotive (Site Universe Center opened arity chart refl chart_reflexivity)
open SignatureNativeSupportedCodeJResolution (Body)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixArityLimits (constantMorphism endpointMorphism pathMorphism pathShape lift)
open SignatureNativePrefixEndpointTotals (total projection Motions)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativePrefixRawCodeElimination (Computation fixedFamily fixedMotion)
open SignatureNativeCommonArgumentSpine (LocalPayload rechartLocal rechartLocal_section rechartLocal_observes)
open SignatureKaposiKovacsDisplayedPathOverChange (classify_decoded ambient_universal reindex_fibrant encoded_reindex_coordinates)
open SignatureNativePrefixDecodedMemberSites (lifted_name includeTotal includeTotal_over)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixFillerMotiveBaseChange (selected selectedBox selected_argument)
open SignatureNativePrefixResolvedBeta (Resolved oldArgument wholeBeta wholeBeta_face wholeBeta_index ends ends_over)
open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixMemberIdentitySemantics (line presentation)
open SignatureNativePrefixRelativeIdentityRequests (prescribed observe)
open SignatureNativePrefixMemberJSource.BasedRead (lexical_method_chart)
open SignatureBasedSourceReindex (universeRead)
open SignatureLexicalChartReindex (observeMember)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (applyPaths constant paths)

universe u

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P scope}
  {start motive method : RawTerm} (accepted : Computation host scope start motive method)

/-- The original checked code β is realized as a strict compact member
on the supported caller, with its entire decoded observation. -/
structure Reading where
  payload : LocalPayload site.input
  observes : ∀ X, (payload.value.map X).thenMap (Russell.classifyTotal (payload.family.family X)).value =
    (site.chart X).thenMap (observeMember accepted.member)

namespace Reading

theorem checked {accepted : Computation host scope start motive method} (_ : Reading (site := site) accepted) :
    RawTerm.elaborate host scope (.codeBeta start motive method) = some accepted.output := accepted.checks

end Reading

section Fixed

variable (site)

structure FixedChart where
  lexical : Morphism site.input (external P.paths scope.total)
  names : ∀ X, lexical.map X = site.chart X

def detectFixed : Option (FixedChart site) := by
  classical
  exact if natural : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
      site.chart X = (site.input.change f).thenMap (site.chart Y) then
    if motion : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
        (site.chart (P.paths f).apex).thenMap (constant scope.total) =
          (site.input.motion f).thenMap (applyPaths (site.chart Y)) then
      some ⟨⟨site.chart, natural, motion⟩, fun _ => rfl⟩
    else none
  else none

variable {site} (chart : FixedChart site)

private abbrev fixedValue := chart.lexical.thenMap (externalMap (P := P.paths) accepted.member.term.name)

private theorem fixedValue_over : (fixedValue accepted chart).thenMap (projection (fixedFamily P accepted.code) (fixedMotion P accepted.code)) =
    chart.lexical :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point => accepted.member.atParameter ((chart.lexical.map X).apply point))

/-- A strict fixed lexical chart reads the complete original compact
reflexive computation directly on its pulled supported family. -/
def fixed : Reading (site := site) accepted where
  payload := LocalPayload.ofResolved (fixedFamily P accepted.code) (fixedMotion P accepted.code)
    chart.lexical (fixedValue accepted chart) (fixedValue_over accepted chart)
  observes X := (LocalPayload.ofResolved_observes (fixedFamily P accepted.code) (fixedMotion P accepted.code)
    chart.lexical (fixedValue accepted chart) (fixedValue_over accepted chart) X).trans
      ((congrArg ((chart.lexical.map X).thenMap accepted.member.term.name).thenMap (classify_decoded accepted.code)).trans
        (congrArg (fun map => map.thenMap (observeMember accepted.member)) (chart.names X)))

def readFixed (site : Site P scope) (accepted : Computation host scope start motive method) : Option (Reading (site := site) accepted) :=
  (detectFixed site).map (fixed accepted)

end Fixed

section Moving

variable {U : Universe P} (center : Center site U accepted.point) (body : Body host (opened center) motive)

private abbrev data := accepted.based.data

/-- The method is a strict member at the real native reflexivity point.
Its decoded observation is the method selected by the original β checker. -/
structure Prepared where
  method : Morphism site.input (total body.endpoint body.motion)
  method_over : method.thenMap (projection body.endpoint body.motion) = refl center
  methodReads : ∀ X, (method.map X).thenMap (Russell.classifyTotal (body.endpoint.family X)).value =
    (site.chart X).thenMap ((data accepted).method.thenMap (universeRead (data accepted).code))

def reachedCode (startRead : Body host site start) : Universe P :=
  ⟨site.input, site.supported, fun X => (startRead.endpoint.family X).classify⟩

def reachedCenter (startRead : Body host site start) : Center site (reachedCode startRead) accepted.point where
  native := Morphism.id _
  observes X := (startRead.names X).trans
    (congrArg (site.chart X).thenMap (congrArg Term.name (Option.some.inj (startRead.checked.symm.trans accepted.pointAt))))

abbrev methodDisplay := reindex body.endpoint (refl center)
abbrev methodMotion := reindexMotions body.endpoint (refl center) body.motion

/-- Recharting to the reflexive fibre and reinserting it into the motive
preserves the entire decoded method value. -/
theorem recharted_method (argument : LocalPayload site.input)
    {value : Morphism site.input (total (methodDisplay accepted center body) (methodMotion accepted center body))}
    (found : rechartLocal argument (methodDisplay accepted center body) (methodMotion accepted center body) = some value)
    (X : P.models.Obj) :
    ((value.thenMap (includeTotal body.endpoint body.motion (refl center))).map X).thenMap
        (Russell.classifyTotal (body.endpoint.family X)).value =
      (argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value :=
  (congrArg (value.map X).thenMap
    (ambient_universal (body.endpoint.family X) ((methodDisplay accepted center body).family X) ((refl center).map X) rfl)).trans
      (rechartLocal_observes argument found X)

def ofRecharted (argument : LocalPayload site.input)
    {value : Morphism site.input (total (methodDisplay accepted center body) (methodMotion accepted center body))}
    (found : rechartLocal argument (methodDisplay accepted center body) (methodMotion accepted center body) = some value)
    (observes : ∀ X, (argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value =
      (site.chart X).thenMap ((data accepted).method.thenMap (universeRead (data accepted).code))) :
    Prepared accepted center body where
  method := value.thenMap (includeTotal body.endpoint body.motion (refl center))
  method_over := (congrArg value.thenMap (includeTotal_over body.endpoint body.motion (refl center))).trans
    ((congrArg (fun map => map.thenMap (refl center)) (rechartLocal_section argument found)).trans
      (Morphism.ext (funext fun _ => rfl)))
  methodReads X := (recharted_method accepted center body argument found X).trans (observes X)

/-- Place the actual prior method at the interpreted reflexivity fibre
and check the original prepared method in the full lexical decoder. -/
def prepareFromLocal (argument : LocalPayload site.input) : Option (Prepared accepted center body) := by
  classical
  exact (rechartLocal argument (methodDisplay accepted center body) (methodMotion accepted center body)).attach.bind fun candidate =>
    if observes : ∀ X, (argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value =
        (site.chart X).thenMap ((data accepted).method.thenMap (universeRead (data accepted).code)) then
      some (ofRecharted accepted center body argument candidate.property observes)
    else none

/-- A recharted method with the original accepted member observation is
the method selected by the supported reader. -/
theorem prepareFromLocal_replays (argument : LocalPayload site.input)
    {value : Morphism site.input (total (methodDisplay accepted center body) (methodMotion accepted center body))}
    (found : rechartLocal argument (methodDisplay accepted center body) (methodMotion accepted center body) = some value)
    {code : Map scope.total russellUniverse.{u}} {member : SectionAt (Russell.decodeFibrant code)}
    (lexical : accepted.based.method = .member code member)
    (observes : ∀ X, (argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value =
      (site.chart X).thenMap (observeMember member)) :
    prepareFromLocal accepted center body argument = some (ofRecharted accepted center body argument found
      fun X => (observes X).trans (congrArg (site.chart X).thenMap (lexical_method_chart accepted.based lexical))) := by
  classical
  simp only [prepareFromLocal, Option.attach_eq_some _ ⟨value, found⟩, Option.bind_some,
    dite_eq_left (fun X => (observes X).trans (congrArg (site.chart X).thenMap (lexical_method_chart accepted.based lexical)))]

namespace Prepared

variable {accepted center body} (prepared : Prepared accepted center body)

private abbrev over := projection body.endpoint body.motion
private abbrev trace := (refl center).thenMap (constantMorphism (arity center))

private theorem starts : prepared.method.thenMap (over (body := body)) =
    (trace (center := center)).thenMap (endpointMorphism (arity center) false) :=
  prepared.method_over.trans ((Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    restrict_weaken_close ((arity center).space X) (((refl center).map X).apply point) false)).symm)

abbrev input := Resolved (over (body := body)) (refl center) prepared.method prepared.method_over
abbrev prior := oldArgument (over (body := body)) (refl center) prepared.method prepared.method_over
abbrev whole := wholeBeta (over (body := body)) (refl center) prepared.method prepared.method_over

def select (X : P.models.Obj) : Map (site.input.space X) ((input prepared).space X) :=
  selected (over (body := body)) prepared.method (trace (center := center)) (starts prepared) X (body.endpoint.family X).kan

theorem select_over (X : P.models.Obj) : (select prepared X).thenMap ((prior prepared).map X) = Map.identityMap _ :=
  selected_argument _ _ _ _ _ _

private theorem chosen_family (X : P.models.Obj) : (data accepted).family.reindex (chart center X) = body.endpoint.family X :=
  let code := accepted.based.code_exact.trans
    (congrArg Term.name (Option.some.inj (accepted.based.codeAt.symm.trans body.checked)))
  (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg (fun name => Russell.decodeFibrant ((chart center X).thenMap name)) code).trans
      ((congrArg Russell.decodeFibrant (body.names X).symm).trans (Russell.decodeFibrant_classify _)))

def readMotive (X : P.models.Obj) :
    FamilyMap (body.endpoint.family X).family.projection (data accepted).family.family.projection (chart center X) :=
  (data accepted).family.family.realizedMap (chart center X)
    (congrArg Fibrant.family (chosen_family (accepted := accepted) (center := center) (body := body) X))

private theorem respectsKan {A D : Context.{u}} (old : Fibrant.{u+1,u} D) (name : Map A D)
    {next : Fibrant.{u+1,u} A} (agrees : old.reindex name = next) :
    (old.family.realizedMap name (congrArg Fibrant.family agrees)).Preserves next.kan old.kan := by
  cases agrees
  exact old.reindex_preserves name

private theorem readMotive_kan (X : P.models.Obj) :
    (readMotive (accepted := accepted) (center := center) (body := body) X).Preserves (body.endpoint.family X).kan (data accepted).family.kan :=
  respectsKan _ _ (chosen_family (accepted := accepted) (center := center) (body := body) X)

private theorem readMotive_observes (X : P.models.Obj) :
    (readMotive (accepted := accepted) (center := center) (body := body) X).value.thenMap (universeRead (data accepted).code) =
      (Russell.classifyTotal (body.endpoint.family X)).value :=
  (congrArg (readMotive (accepted := accepted) (center := center) (body := body) X).value.thenMap (classify_decoded (data accepted).code).symm).trans
    (ambient_universal _ _ _ (chosen_family (accepted := accepted) (center := center) (body := body) X))

private theorem readMethod (X : P.models.Obj) :
    (prepared.method.map X).thenMap (readMotive (accepted := accepted) (center := center) (body := body) X).value =
      (site.chart X).thenMap (data accepted).method := by
  apply Map.equal_of_apply_eq
  intro d point
  let native := (prepared.method.map X).apply point
  let view := readMotive (accepted := accepted) (center := center) (body := body) X
  let name := (site.chart X).apply point
  apply (Russell.classifyLift (data accepted).family).ext
  · have atReflexivity := congrArg (fun map => (map.map X).apply point) prepared.method_over
    exact (view.over native).trans ((congrArg (chart center X).apply atReflexivity).trans
      ((congrArg (fun map => map.apply point) (chart_reflexivity center X)).trans ((data accepted).method_at name).symm))
  · let decode := classify_decoded (data accepted).code
    have observes := (congrArg (prepared.method.map X).thenMap
      (readMotive_observes (accepted := accepted) (center := center) (body := body) X)).trans (prepared.methodReads X)
    exact (congrArg (fun map => map.apply (view.value.apply native)) decode).trans
      ((congrArg (fun map => map.apply point) observes).trans
        (congrArg (fun map => map.apply ((data accepted).method.apply name)) decode).symm)

private theorem box_reads (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (readMotive (accepted := accepted) (center := center) (body := body) X).mapBox
      (selectedBox (over (body := body)) prepared.method (trace (center := center)) (starts prepared) X point) =
    (data accepted).decoded.motive.box ((Binder.codes accepted.point.name).refl.apply ((site.chart X).apply point)) := by
  apply Box.ext_components
  · change (chart center X).apply (((arity center).space X).restrict (((refl center).map X).apply point) CubeSub.weaken) = _
    rw [← (chart center X).natural]
    exact (congrArg (fun value => (Binder.codes accepted.point.name).scope.restrict value CubeSub.weaken)
      (congrArg (fun map => map.apply point) (chart_reflexivity center X))).trans
        (((Binder.codes accepted.point.name).pointed.contraction_refl ((site.chart X).apply point)).symm)
  · rfl
  · exact congrArg (fun map => map.apply point) (readMethod prepared X)
  · intro e sub _ active
    exact (Extent.empty_elim active).elim

/-- Before checking model compatibility of the selected fills, each
actual model already reads the original complete reversed β line. -/
theorem selected_whole (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (readMotive (accepted := accepted) (center := center) (body := body) X).value.apply
      (((whole prepared).map X).apply ((select prepared X).apply point)) =
      (data accepted).betaLineValue ((data accepted).computation.apply ((site.chart X).apply point)) := by
  let native := selectedBox (over (body := body)) prepared.method (trace (center := center)) (starts prepared) X point
  let fill := (body.endpoint.family X).kan.cchmFilling.fill native (Extent.empty_allowed d)
  let read := readMotive (accepted := accepted) (center := center) (body := body) X
  have selectedFill := (FamilyMap.Preserves.filling read
    (readMotive_kan (accepted := accepted) (center := center) (body := body) X) (fun _ => ⟨.literal 0 false, rfl⟩) native
    (Extent.empty_allowed d)).trans
      ((data accepted).family.kan.cchmFilling.fill_equal (box_reads prepared X point) (Extent.empty_allowed d) (Extent.empty_allowed d))
  have lineReads : read.value.apply ((body.endpoint.family X).family.total.restrict fill (reverseLineSub d)) =
      (data accepted).decoded.motive.beta ((site.chart X).apply point) :=
    (read.value.natural fill (reverseLineSub d)).symm.trans
      (congrArg (fun cube => (data accepted).family.family.total.restrict cube (reverseLineSub d)) selectedFill)
  exact lineReads.trans ((data accepted).computation_line ((site.chart X).apply point)).symm

structure Selection where
  value : Morphism site.input (input prepared)
  exactAt : ∀ X, value.map X = select prepared X

structure SelectionLaws : Prop where
  natural : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (select prepared X).thenMap ((input prepared).change f) = (site.input.change f).thenMap (select prepared Y)
  preserves : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (select prepared (P.paths f).apex).thenMap ((input prepared).motion f) = (site.input.motion f).thenMap (applyPaths (select prepared Y))

def strictSelection : Option (Selection prepared) := by
  classical
  exact if laws : SelectionLaws prepared then some ⟨⟨select prepared, laws.natural, laws.preserves⟩, fun _ => rfl⟩ else none

theorem strictSelection_exact : (strictSelection prepared).isSome ↔ SelectionLaws prepared := by
  classical
  unfold strictSelection
  split <;> simp_all

section Compact

variable (choice : Selection prepared)

def wholeAt : Morphism site.input (pathShape (total body.endpoint body.motion)) := choice.value.thenMap (whole prepared)

def signed (side : Bool) : Morphism site.input (total body.endpoint body.motion) :=
  choice.value.thenMap (ends (over (body := body)) (refl center) prepared.method prepared.method_over side)

private theorem choice_over : choice.value.thenMap (prior prepared) = Morphism.id site.input :=
  Morphism.ext (funext fun X => (congrArg (fun map => map.thenMap ((prior prepared).map X)) (choice.exactAt X)).trans
    (select_over prepared X))

theorem signed_over (side : Bool) : (signed prepared choice side).thenMap (over (body := body)) = refl center :=
  (congrArg choice.value.thenMap (ends_over (over (body := body)) (refl center) prepared.method prepared.method_over side)).trans
    (congrArg (fun map => map.thenMap (refl center)) (choice_over prepared choice))

theorem wholeAt_face (side : Bool) :
    (wholeAt prepared choice).thenMap (endpointMorphism (total body.endpoint body.motion) side) = signed prepared choice side :=
  congrArg choice.value.thenMap (wholeBeta_face (over (body := body)) (refl center) prepared.method prepared.method_over side)

theorem signed_method : signed prepared choice true = prepared.method :=
  (congrArg (fun map => map.thenMap prepared.method) (choice_over prepared choice)).trans
    (Morphism.ext (funext fun _ => rfl))

theorem wholeAt_index : (wholeAt prepared choice).thenMap (pathMorphism (over (body := body))) =
    (refl center).thenMap (constantMorphism (arity center)) :=
  (congrArg choice.value.thenMap (wholeBeta_index (over (body := body)) (refl center) prepared.method prepared.method_over)).trans
    (congrArg (fun map => (map.thenMap (refl center)).thenMap (constantMorphism (arity center))) (choice_over prepared choice))

theorem wholeAt_reads (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (readMotive (accepted := accepted) (center := center) (body := body) X).value.apply
      (((wholeAt prepared choice).map X).apply point) = (data accepted).betaLineValue ((data accepted).computation.apply ((site.chart X).apply point)) := by
  change (readMotive (accepted := accepted) (center := center) (body := body) X).value.apply
    (((whole prepared).map X).apply ((choice.value.map X).apply point)) = _
  rw [choice.exactAt X]
  exact selected_whole prepared X point

private def presentationOf (body : Body host (opened center) motive) : Presentation (over (body := body)) where
  family := body.endpoint.family
  read _ := ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩
  over _ := rfl

private abbrev lexicalLine := (data accepted).decoded.motive.betaLine

private abbrev nativeLine (X : P.models.Obj) :=
  line (presentationOf body) (refl center) (signed prepared choice) (signed_over prepared choice) X

private theorem line_base (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (chart center X).apply ((nativeLine prepared choice X).line point) = (lexicalLine (accepted := accepted)).line ((site.chart X).apply point) :=
  ((chart center X).natural (((refl center).map X).apply point) CubeSub.weaken).symm.trans
    (congrArg (fun value => (Binder.codes accepted.point.name).scope.restrict value CubeSub.weaken)
      (congrArg (fun map => map.apply point) (chart_reflexivity center X)))

private theorem line_ends (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) (side : Bool) :
    (readMotive (accepted := accepted) (center := center) (body := body) X).value.apply
      (((nativeLine prepared choice X).endpoint side).apply point) =
        ((lexicalLine (accepted := accepted)).endpoint side).apply ((site.chart X).apply point) := by
  let read := (readMotive (accepted := accepted) (center := center) (body := body) X).value
  let moved := ((wholeAt prepared choice).map X).apply point
  have actual := congrArg (fun map => (map.map X).apply point) (wholeAt_face prepared choice side)
  change read.apply (((signed prepared choice side).map X).apply point) = _
  refine (congrArg read.apply actual.symm).trans ((read.natural moved (CubeSub.close side)).symm.trans ?_)
  refine (congrArg (fun cube => (data accepted).family.family.total.restrict cube (CubeSub.close side))
    (wholeAt_reads prepared choice X point)).trans ?_
  cases side
  · exact ((data accepted).computation_ends ((site.chart X).apply point)).1
  · exact ((data accepted).computation_ends ((site.chart X).apply point)).2

abbrev compactDisplay := presentation (presentationOf body) (refl center) (signed prepared choice) (signed_over prepared choice)

theorem compactFamily (X : P.models.Obj) : (data accepted).betaFamily.reindex (site.chart X) =
    (compactDisplay prepared choice).family X :=
  reindex_fibrant (data accepted).family (body.endpoint.family X) (lexicalLine (accepted := accepted))
    (nativeLine prepared choice X) (site.chart X) (chart center X)
    (chosen_family (accepted := accepted) (center := center) (body := body) X)
    (line_base prepared choice X) (line_ends prepared choice X)

private def relativeName :=
  lift (prescribed (over (body := body)) (refl center) (signed prepared choice) (signed_over prepared choice))
    (observe (over (body := body))) (Morphism.id site.input) (wholeAt prepared choice) fun X => by
      apply Map.equal_of_apply_eq
      intro d point
      apply Subtype.ext
      apply Prod.ext
      · funext side
        exact (congrArg (fun map => (map.map X).apply point) (wholeAt_face prepared choice side.down)).symm
      · exact (congrArg (fun map => (map.map X).apply point) (wholeAt_index prepared choice)).symm

def compactValue := (relativeName prepared choice).thenMap (compactDisplay prepared choice).pack

private theorem compact_parameter (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (((compactValue prepared choice).map X).apply point).1 = point :=
  congrArg (fun map => map.apply (((relativeName prepared choice).map X).apply point))
    ((compactDisplay prepared choice).backward_over X)

private theorem compact_line (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    ((SmallDisplayedPaths.encodeMap (body.endpoint.family X) (nativeLine prepared choice X)).apply
      (((compactValue prepared choice).map X).apply point)).2.value = ((wholeAt prepared choice).map X).apply point :=
  congrArg (fun item => item.val.2) (((compactDisplay prepared choice).read X).forward_backward
    (((relativeName prepared choice).map X).apply point))

private def lexicalMap (X : P.models.Obj) :=
  (data accepted).betaFamily.family.realizedMap (site.chart X) (congrArg Fibrant.family (compactFamily prepared choice X))

theorem compact_reads (X : P.models.Obj) : ((compactValue prepared choice).map X).thenMap (lexicalMap prepared choice X).value =
    (site.chart X).thenMap (data accepted).computation := by
  apply Map.equal_of_apply_eq
  intro d point
  let native := ((compactValue prepared choice).map X).apply point
  let project := lexicalMap prepared choice X
  let actual := project.value.apply native
  let expected := (data accepted).computation.apply ((site.chart X).apply point)
  let encode := SmallDisplayedPaths.encodeMap (data accepted).family (lexicalLine (accepted := accepted))
  let decode := SmallDisplayedPaths.decodeMap (data accepted).family (lexicalLine (accepted := accepted))
  have index := (project.over native).trans (congrArg (site.chart X).apply (compact_parameter prepared choice X point))
  have coord := (encoded_reindex_coordinates (data accepted).family (body.endpoint.family X) (lexicalLine (accepted := accepted))
    (nativeLine prepared choice X) (site.chart X) (chart center X)
    (chosen_family (accepted := accepted) (center := center) (body := body) X)
    (line_base prepared choice X) (line_ends prepared choice X) native).trans
      ((congrArg (readMotive (accepted := accepted) (center := center) (body := body) X).value.apply
        (compact_line prepared choice X point)).trans (wholeAt_reads prepared choice X point))
  have encoded : encode.apply actual = encode.apply expected :=
    Sigma.ext index (PathLine.Member.heq_value index coord)
  have roundTrip (value : (data accepted).betaFamily.family.total.At d) : decode.apply (encode.apply value) = value :=
    Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.decode_encode value.2))
  exact (roundTrip actual).symm.trans ((congrArg decode.apply encoded).trans (roundTrip expected))

private theorem observe_transport {A : Context.{u}} {code : Map A russellUniverse.{u}} {type : Fibrant.{u+1,u} A}
    (same : Russell.decodeFibrant code = type) (value : SectionAt type) :
    observeMember (cast (congrArg SectionAt same.symm) value) = value.term.name.thenMap (Russell.classifyTotal type).value := by
  cases same
  exact congrArg value.term.name.thenMap (classify_decoded code).symm

/-- The complete strict β proof at its actual compact identity family. -/
def reading : Reading (site := site) accepted where
  payload := ⟨(compactDisplay prepared choice).endpoint, (compactDisplay prepared choice).motions, compactValue prepared choice,
    Morphism.ext (funext fun X => Map.equal_of_apply_eq (compact_parameter prepared choice X))⟩
  observes X := by
    have observation := observe_transport (data accepted).betaCode_decodes
      (⟨⟨(data accepted).computation, .computation (data accepted) accepted.based.body accepted.based.converted⟩,
        (data accepted).computation_at⟩ : SectionAt (data accepted).betaFamily)
    exact ((congrArg (site.chart X).thenMap observation).trans
      ((congrArg (fun map => map.thenMap (Russell.classifyTotal (data accepted).betaFamily).value)
        (compact_reads prepared choice X).symm).trans
        (congrArg ((compactValue prepared choice).map X).thenMap (ambient_universal _ _ _ (compactFamily prepared choice X))))).symm

end Compact

def read : Option (Reading (site := site) accepted) :=
  (strictSelection prepared).map (reading prepared)

theorem read_exact : (read prepared).isSome ↔ SelectionLaws prepared := by
  rw [read, Option.isSome_map, strictSelection_exact]

theorem read_replays (laws : SelectionLaws prepared) :
    read prepared = some (reading prepared ⟨⟨select prepared, laws.natural, laws.preserves⟩, fun _ => rfl⟩) := by
  simp only [read, strictSelection, dite_eq_left laws, Option.map_some]

end Prepared

end Moving

end
end NatCubical.Glue.Sections.SignatureNativeSupportedCodeBeta
