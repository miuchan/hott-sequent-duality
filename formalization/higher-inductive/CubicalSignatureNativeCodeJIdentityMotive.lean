import CubicalSignatureNativeMotiveMatching
import CubicalSignatureNativePrefixBasedCodeMotiveSite
import CubicalSignatureNativePrefixMemberIdentityPullbacks
import CubicalSignatureNativeRawMemberSlotEnvironment
import CubicalSignatureNativeRawReflexivity
import CubicalSignatureNativeInstalledUniverseSpines
import CubicalSignatureNativeInstalledDecodedSpineCarrier

namespace NatCubical.Glue.Sections.SignatureNativeCodeJIdentityMotive

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureKaposiKovacsRawRenaming (term term_id)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeExpandedIntervalProofContinuation (weakeningRenaming)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center opened prior binder chart_prior)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixEndpointTotals (total projection)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeMotiveMatching (MatchingRead)
open SignatureNativeInstalledUniverseSpines (Functions)
open SignatureNativeInstalledDecodedSpines (ResultNames nameAt namesFrom)
open SignatureNativeFreshExternalUniverseTape (CertifiedRead)
open SignatureNativePrefixMemberIdentityPullbacks (lexicalMeaningEndpointSupport)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember member_reads_of_payload)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativeRawMemberSlotTransport (MemberRead reindex)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawCodeFrontend (Read)
open SignatureLexicalChartReindex (observeMember)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits)

abbrev Members (host : Host.{u}) (site : Site P.paths scope) :=
  (source : RawTerm) → Option (MemberRead host site source)

section Opening

variable {U : Universe P} {start motive method reached proof : RawTerm}
  (found : Elimination host scope start motive method reached proof) (center : Center host site U start found.first)

def opening : Substitution (opened center) site :=
  ⟨prior center, (binder (code := found.first)).forget, chart_prior center⟩

def openingChange : ScopeChange scope (scope.underMotive (binder (code := found.first))) :=
  ⟨Map.identityMap _, weakeningRenaming (ScopeWeakening.motive scope (binder (code := found.first))), rfl⟩

variable (identity : Admits (Map.identityMap scope.base))

/-- Recheck the old member at its actual shifted address and pull its
    complete section through the original based motive projection. -/
def retain {slot : Nat} (member : MemberRead host site (.variable slot)) :
    MemberRead host (opened center) (.variable (slot + 2)) :=
  reindex member (openingChange found) (opening found center) rfl converts external applications identity

/-- The opened endpoint is a code and the new proof is a code path.
    Earlier small members are still available at their shifted addresses. -/
def openedMembers (members : Members host site) : Slots host (opened center) where
  memberAt
    | 0 | 1 => none
    | slot + 2 => (members (.variable slot)).map (retain converts external applications found center identity)

theorem openedMembers_older (members : Members host site) (slot : Nat) :
    (openedMembers converts external applications found center identity members).memberAt (slot + 2) =
      (members (.variable slot)).map (retain converts external applications found center identity) := rfl

/-- Recognize an older source by undoing the actual two-slot weakening.
    The forward check excludes terms that use a newly opened local. -/
def openedMemberReader (members : Members host site) : Members host (opened center) := by
  classical
  exact fun
    | .variable 0 | .variable 1 => none
    | .variable (slot + 2) => (members (.variable slot)).map
        (retain converts external applications found center identity)
    | source =>
      let before := term (fun address => address - 2) source
      let move := openingChange found
      if shifts : term move.rename.index before = source then
        (members before).map fun old =>
          shifts ▸ reindex old move (opening found center) rfl converts external applications identity
      else none

theorem openedMemberReader_older (members : Members host site) (slot : Nat) :
    openedMemberReader converts external applications found center identity members (.variable (slot + 2)) =
      (members (.variable slot)).map (retain converts external applications found center identity) := rfl

end Opening

section Identity

variable {domain source first last : RawTerm} (code : MatchingRead host site domain)

private def align (member : MemberRead host site source)
    (same : member.type.endpoint = code.code.tree.evaluate.endpoint)
    (paths : HEq member.paths (code.code.tree.motions code.code.leaves)) :
    SectionRead code.code.tree.evaluate (code.code.tree.motions code.code.leaves) source := by
  let carried := SignatureNativeRawMemberSectionTransport.retagRead same member.sectionRead.value member.sectionRead.sectionAt
  have exactPaths : (same ▸ member.paths) = code.code.tree.motions code.code.leaves :=
    eq_of_heq ((eqRec_heq same member.paths).trans paths)
  let selected : {value : SignatureNativePrefixCheckedEndpointBoundaries.ValueRead (code.code.tree.motions code.code.leaves)
    host site source // value.index = SignatureNativePrefixExpressions.Morphism.id site.input} := exactPaths ▸ carried
  exact ⟨selected.val, selected.property⟩

/-- Use the actual retained section when its whole geometry is the
    requested family, then perform the ordinary member conversion. -/
def select (member : MemberRead host site source) :
    Option (SelectedMember code.code.tree.evaluate (code.code.tree.motions code.code.leaves) source) := by
  classical
  exact if same : member.type.endpoint = code.code.tree.evaluate.endpoint then
    if paths : HEq member.paths (code.code.tree.motions code.code.leaves) then
      (align code member same paths).select
    else none
  else none

theorem select_replays (member : MemberRead host site source)
    (same : member.type.endpoint = code.code.tree.evaluate.endpoint)
    (paths : HEq member.paths (code.code.tree.motions code.code.leaves)) :
    select code member = (align code member same paths).select := by
  classical
  simp only [select, dite_eq_left same, dite_eq_left paths]

section Rechart

variable (stored : MemberRead host site source) {chosen : MemberAt code.code.tree.evaluate.code.name}
  (selected : host.atMember code.code.tree.evaluate.code stored.sectionRead.value.lexical = some chosen)

private theorem old_classifier (X : P.models.Obj) : (stored.type.endpoint.family X).classify =
    (site.chart X).thenMap stored.sectionRead.value.code := by
  let value := stored.sectionRead.value
  let family := stored.type.endpoint.family X
  apply Map.equal_of_apply_eq
  intro d point
  let native := (value.native.map X).apply point
  let lexical := value.member.term.name.apply ((site.chart X).apply point)
  have base : family.family.projection.apply native = point :=
    congrArg (fun map => (map.map X).apply point) stored.sectionRead.sectionAt
  have payload := congrArg (fun map => Russell.decoded.projection.apply (map.apply point)) (value.observes X)
  exact (congrArg family.classify.apply base.symm).trans
    (((Russell.classifyTotal family).over native).symm.trans
      (payload.symm.trans (((Russell.decoded.reindexFamilyMap value.code).over lexical).trans
        (congrArg value.code.apply (value.member.atParameter ((site.chart X).apply point))))))

include selected in
private theorem same_family (X : P.models.Obj) :
    stored.type.endpoint.family X = code.code.tree.evaluate.endpoint.family X := by
  have picked : host.identity.member stored.sectionRead.value.member = some chosen := by
    unfold Host.atMember at selected
    rw [stored.sectionRead.value.erased] at selected
    exact selected
  have converted := (host.identity.member_eq_some stored.sectionRead.value.member chosen).mp picked
  exact (Russell.decodeFibrant_classify _).symm.trans
    ((congrArg Russell.decodeFibrant ((old_classifier stored X).trans
      (congrArg (site.chart X).thenMap (host.identity.sound converted.1)))).trans (code.code.tree.evaluate.decodes X).symm)

private def retag {A : Context.{u}} {before after : Fibrant.{u+1,u} A} (same : before = after) :
    Map before.family.total after.family.total := same ▸ Map.identityMap _

private theorem retag_base {A : Context.{u}} {before after : Fibrant.{u+1,u} A} (same : before = after) :
    (retag same).thenMap after.family.projection = before.family.projection := by
  cases same
  rfl

private theorem retag_payload {A : Context.{u}} {before after : Fibrant.{u+1,u} A} (same : before = after) :
    (retag same).thenMap (Russell.classifyTotal after).value = (Russell.classifyTotal before).value := by
  cases same
  rfl

private abbrev expected := total code.code.tree.evaluate.endpoint (code.code.tree.motions code.code.leaves)

private def payloadAt (X : P.models.Obj) : Map (site.input.space X) ((expected code).space X) :=
  (stored.sectionRead.value.native.map X).thenMap (retag (same_family code stored selected X))

private abbrev Arrows := ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
  (payloadAt code stored selected X).thenMap ((expected code).change f) =
    (site.input.change f).thenMap (payloadAt code stored selected Y)

private abbrev Motion := ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
  (payloadAt code stored selected (P.paths f).apex).thenMap ((expected code).motion f) =
    (site.input.motion f).thenMap (applyPaths (payloadAt code stored selected Y))

/-- Retain the original transported member at every model and check
    that its recharted payload respects the entire requested motion. -/
private def recharted (arrows : Arrows code stored selected) (motion : Motion code stored selected) :
    SelectedMember code.code.tree.evaluate (code.code.tree.motions code.code.leaves) source := by
  let value : Morphism site.input (expected code) := ⟨payloadAt code stored selected, arrows, motion⟩
  have over : value.thenMap (projection code.code.tree.evaluate.endpoint (code.code.tree.motions code.code.leaves)) =
      Morphism.id site.input :=
    (Morphism.ext (funext fun X => (congrArg (stored.sectionRead.value.native.map X).thenMap
      (retag_base (same_family code stored selected X))))).trans stored.sectionRead.sectionAt
  refine ⟨stored.sectionRead.value.lexical, stored.sectionRead.value.checked, chosen, selected, value, over, ?_⟩
  apply member_reads_of_payload _ _ _ _ over
  intro X
  exact (congrArg (stored.sectionRead.value.native.map X).thenMap
    (retag_payload (same_family code stored selected X))).trans (stored.sectionRead.value.converted selected X).symm

/-- A successful conversion can also rechart the actual old payload
    into the requested family. Both strict motion laws are checked. -/
def selectRecharted : Option (SelectedMember code.code.tree.evaluate (code.code.tree.motions code.code.leaves) source) := by
  classical
  exact (host.atMember code.code.tree.evaluate.code stored.sectionRead.value.lexical).attach.bind fun found =>
    if strict : Arrows code stored found.property ∧ Motion code stored found.property then
      some (recharted code stored found.property strict.1 strict.2) else none

def selectWith : Option (SelectedMember code.code.tree.evaluate (code.code.tree.motions code.code.leaves) source) :=
  (select code stored).orElse fun _ => selectRecharted code stored

theorem selectWith_exact {result : SelectedMember code.code.tree.evaluate (code.code.tree.motions code.code.leaves) source}
    (found : select code stored = some result) : selectWith code stored = some result := by
  rw [selectWith, found, Option.orElse_some]

theorem selectWith_recharted {result : SelectedMember code.code.tree.evaluate (code.code.tree.motions code.code.leaves) source}
    (absent : select code stored = none) (found : selectRecharted code stored = some result) :
    selectWith code stored = some result := by
  rw [selectWith, absent, Option.orElse_none, found]

end Rechart

variable (lower : SelectedMember code.code.tree.evaluate (code.code.tree.motions code.code.leaves) first)
  (upper : SelectedMember code.code.tree.evaluate (code.code.tree.motions code.code.leaves) last)

/-- Matching of the original interpreted domain and its selected
    endpoints supplies matching of their actual written identity. -/
def identity : MatchingRead host site (.memberIdentity domain first last) :=
  ⟨SignatureNativeRawMemberIdentity.read code.code.tree.evaluate (code.code.tree.motions code.code.leaves) lower upper,
    lexicalMeaningEndpointSupport code.code.tree.evaluate (code.code.tree.motions code.code.leaves) lower upper
      (P.generated_supported site.generated) code.matching⟩

end Identity

section Reader

def externalMembers (members : Members host site) (domain : Fibrant.{u+1,u} scope.base)
    (admission : Admits domain.family.projection) : Members host (site.externalBinder domain) :=
  let weakening := ScopeWeakening.external scope domain
  let move : ScopeChange scope (scope.underExternal domain) :=
    ⟨domain.family.projection, weakeningRenaming weakening,
      Map.equal_of_apply_eq fun point => (domain.family.reindexFamilyMap scope.parameters).over point⟩
  let sub : Substitution (site.externalBinder domain) site :=
    ⟨oldInput site.parameter domain, weakening.map, site.external_chart_old domain⟩
  fun source => (members source).map fun old =>
    (term_id source) ▸ reindex old move sub rfl converts external applications admission

private def reflected {domain point : RawTerm} (code : MatchingRead host site domain)
    (center : SelectedMember code.code.tree.evaluate (code.code.tree.motions code.code.leaves) point) :
    MemberRead host site (.memberRefl domain point) :=
  let actual := SignatureNativeRawReflexivity.output code.code.tree.evaluate (code.code.tree.motions code.code.leaves) center
  ⟨.memberIdentity domain point point, actual.tree.evaluate, actual.tree.motions actual.leaves,
    SignatureNativeRawReflexivity.interpreted code.code.tree.evaluate (code.code.tree.motions code.code.leaves) center⟩

private def insertArgument {source : RawTerm} (value : Option (MemberRead host site source)) (older : Members host site) :
    Members host site := by
  classical
  exact fun raw => if same : source = raw then (same ▸ value).orElse (fun _ => older raw) else older raw

def fromCertified {source : RawTerm} (packet : CertifiedRead host site source) : MatchingRead host site source :=
  ⟨packet.read, packet.certificate.support⟩

private abbrev DecodedFunctions (host : Host.{u}) (site : Site P.paths scope) := SignatureNativeInstalledDecodedSpines.Functions host site

def resultNames (members : Members host site) : ResultNames host scope :=
  namesFrom host scope <| (List.range scope.locals.length).flatMap fun address =>
    .variable address :: ((members (.variable address)).map MemberRead.typeSource).toList

private def decodedMember (decoded : Option (DecodedFunctions host site)) (arguments : Members host site)
    (names : ResultNames host scope) (source : RawTerm) : Option (MemberRead host site source) :=
  decoded.bind fun table => (table.readStrictWith arguments names source).orElse fun _ => table.readWith arguments names source

/-- The already checked identity domain can name the decoded application
directly in the actual motive scope. Both paths verify the selected
member and its whole motion in the requested display. -/
def selectFrom {domain source : RawTerm} (code : MatchingRead host site domain) (decoded : Option (DecodedFunctions host site))
    (previous : Option (MemberRead host site source)) (arguments : Members host site) :
    Option (SelectedMember code.code.tree.evaluate (code.code.tree.motions code.code.leaves) source) :=
  match decoded with
  | none => previous.bind (selectWith code)
  | some table => (previous.bind (selectWith code)).orElse fun _ =>
      let expected := nameAt host scope domain
      ((table.readStrictWith arguments expected source).bind (selectWith code)).orElse fun _ =>
        (table.readWith arguments expected source).bind (selectWith code)

mutual

/-- Read nested identities, products and installed universe applications
on the actual opened geometry. Mixed applications use the original
represented operands and their certified result action. -/
def readWithTables : {scope : Scope.{u}} → {site : Site P.paths scope} →
    Option (Functions host site) → Option (DecodedFunctions host site) →
    SignatureNativeMotiveMatching.Slots host site → Members host site → (source : RawTerm) →
    Option (MatchingRead host site source)
  | _, _, _, _, codes, _, .variable address => codes address
  | _, _, spines, decoded, codes, members, .memberIdentity domain first last =>
    (readWithTables spines decoded codes members domain).bind fun code =>
      (selectFrom code decoded ((readMemberWithTables spines decoded codes members first).map ULift.down)
        (tableOperands spines decoded codes members first).down).bind fun lower =>
        (selectFrom code decoded ((readMemberWithTables spines decoded codes members last).map ULift.down)
          (tableOperands spines decoded codes members last).down).map (identity code lower)
  | scope, _, spines, decoded, codes, members, .infinitaryProduct token body => by
    classical
    exact (host.external.type scope.base token).attach.bind fun domain =>
      let earlier := fun slot => (codes slot).map (·.external domain.val)
      let current := if admission : Admits domain.val.family.projection then
        externalMembers converts external applications members domain.val admission else fun _ => none
      let moved := spines.map (fun tables => tables.externalBinder domain.val)
      let movedDecoded := decoded.map (fun tables => tables.externalBinder domain.val)
      (readWithTables moved movedDecoded earlier current body).map (MatchingRead.product domain.property)
  | _, _, spines, decoded, codes, members, .positiveApply function argument =>
    spines.bind fun tables =>
      let current := (readMemberWithTables spines decoded codes members argument).map ULift.down
      let earlier := (tableOperands spines decoded codes members function).down
      (tables.readWith (insertArgument current earlier) (.positiveApply function argument)).map fromCertified
  | _, _, spines, decoded, codes, members, .externalApply function token =>
    spines.bind fun tables =>
      (tables.readWith (tableOperands spines decoded codes members function).down (.externalApply function token)).map fromCertified
  | _, _, _, _, _, _, _ => none
termination_by structural _ _ _ _ _ _ source => source

/-- Read local reflexivity and decoded applications on the actual
opened site, preserving their strict native sections. -/
def readMemberWithTables : {scope : Scope.{u}} → {site : Site P.paths scope} →
    Option (Functions host site) → Option (DecodedFunctions host site) →
    SignatureNativeMotiveMatching.Slots host site → Members host site → (source : RawTerm) →
    Option (ULift.{u+3} (MemberRead host site source))
  | _, _, spines, decoded, codes, members, .memberRefl domain point =>
    ((readWithTables spines decoded codes members domain).bind fun code =>
      (selectFrom code decoded ((readMemberWithTables spines decoded codes members point).map ULift.down)
        (tableOperands spines decoded codes members point).down).map
        (fun center => ULift.up (reflected code center))).orElse
        (fun _ => (members (.memberRefl domain point)).map ULift.up)
  | _, _, spines, decoded, codes, members, .positiveApply function argument =>
    let current := (readMemberWithTables spines decoded codes members argument).map ULift.down
    let earlier := (tableOperands spines decoded codes members function).down
    let source := RawTerm.positiveApply function argument
    ((decodedMember decoded (insertArgument current earlier) (resultNames members) source).orElse
      fun _ => members source).map ULift.up
  | _, _, spines, decoded, codes, members, .externalApply function token =>
    let source := RawTerm.externalApply function token
    ((decodedMember decoded (tableOperands spines decoded codes members function).down (resultNames members) source).orElse
      fun _ => members source).map ULift.up
  | _, _, _, _, _, members, source => (members source).map ULift.up
termination_by structural _ _ _ _ _ _ source => source

/-- Recover the original arguments in source order, including a new
reflexivity term whose domain has itself been opened in this motive. -/
def tableOperands : {scope : Scope.{u}} → {site : Site P.paths scope} →
    Option (Functions host site) → Option (DecodedFunctions host site) →
    SignatureNativeMotiveMatching.Slots host site → Members host site → RawTerm →
    ULift.{u+3} (Members host site)
  | _, _, spines, decoded, codes, members, .positiveApply function argument =>
    ⟨insertArgument ((readMemberWithTables spines decoded codes members argument).map ULift.down)
      (tableOperands spines decoded codes members function).down⟩
  | _, _, spines, decoded, codes, members, .externalApply function _ => tableOperands spines decoded codes members function
  | _, _, _, _, _, members, _ => ⟨members⟩
termination_by structural _ _ _ _ _ _ source => source

end

abbrev readWithSpines {scope : Scope.{u}} {site : Site P.paths scope} (spines : Option (Functions host site)) :=
  readWithTables converts external applications spines none

abbrev readMemberWithSpines {scope : Scope.{u}} {site : Site P.paths scope} (spines : Option (Functions host site)) :=
  readMemberWithTables converts external applications spines none

abbrev spineOperands {scope : Scope.{u}} {site : Site P.paths scope} (spines : Option (Functions host site)) :=
  tableOperands converts external applications spines none

abbrev readWith {scope : Scope.{u}} {site : Site P.paths scope} :=
  readWithSpines (site := site) converts external applications none

abbrev readMember {scope : Scope.{u}} {site : Site P.paths scope} :=
  readMemberWithSpines (site := site) converts external applications none

def read (codes : SignatureNativeMotiveMatching.Slots host site) (slots : Slots host site) (source : RawTerm) :
    Option (MatchingRead host site source) :=
  readWith converts external applications codes (fun
    | .variable slot => slots.memberAt slot
    | _ => none) source

def readAt {U : Universe P} {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof) (center : Center host site U start found.first)
    (codes : SignatureNativeMotiveMatching.Slots host (opened center)) (members : Members host site)
    (identity : Admits (Map.identityMap scope.base)) : Option (MatchingRead host (opened center) motive) :=
  readWith converts external applications codes
    (openedMemberReader converts external applications found center identity members) motive

def readAtWithApplications {U : Universe P} {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof) (center : Center host site U start found.first)
    (codes : SignatureNativeMotiveMatching.Slots host (opened center)) (members : Members host site)
    (identity : Admits (Map.identityMap scope.base)) (histories : Functions host (opened center)) :
    Option (MatchingRead host (opened center) motive) :=
  readWithSpines converts external applications (some histories) codes
    (openedMemberReader converts external applications found center identity members) motive

def readAtWithTables {U : Universe P} {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof) (center : Center host site U start found.first)
    (codes : SignatureNativeMotiveMatching.Slots host (opened center)) (members : Members host site)
    (identity : Admits (Map.identityMap scope.base)) (histories : Functions host (opened center))
    (decoded : SignatureNativeInstalledDecodedSpines.Functions host (opened center)) :
    Option (MatchingRead host (opened center) motive) :=
  readWithTables converts external applications (some histories) (some decoded) codes
    (openedMemberReader converts external applications found center identity members) motive

section SpineReplay

variable (histories : Functions host site) (codes : SignatureNativeMotiveMatching.Slots host site) (members : Members host site)

/-- A certified positive application is the actual motive read, with
the same result display and pullback support as the installed function. -/
theorem readWithSpines_positive_replays {function argument : RawTerm}
    {packet : CertifiedRead host site (.positiveApply function argument)}
    (found : histories.readWith (spineOperands converts external applications (some histories) codes members
      (.positiveApply function argument)).down (.positiveApply function argument) = some packet) :
    readWithSpines converts external applications (some histories) codes members (.positiveApply function argument) =
      some (fromCertified packet) := by
  change (histories.readWith (spineOperands converts external applications (some histories) codes members
    (.positiveApply function argument)).down (.positiveApply function argument)).map fromCertified = _
  rw [found, Option.map_some]

theorem readWithSpines_external_replays {function : RawTerm} {token : Nat}
    {packet : CertifiedRead host site (.externalApply function token)}
    (found : histories.readWith (spineOperands converts external applications (some histories) codes members
      (.externalApply function token)).down (.externalApply function token) = some packet) :
    readWithSpines converts external applications (some histories) codes members (.externalApply function token) =
      some (fromCertified packet) := by
  change (histories.readWith (spineOperands converts external applications (some histories) codes members
    (.externalApply function token)).down (.externalApply function token)).map fromCertified = _
  rw [found, Option.map_some]

theorem spineOperands_positive_at {function argument : RawTerm} {checked : MemberRead host site argument}
    (found : readMemberWithSpines converts external applications (some histories) codes members argument = some ⟨checked⟩) :
    (spineOperands converts external applications (some histories) codes members (.positiveApply function argument)).down
      argument = some checked := by
  classical
  change insertArgument ((readMemberWithSpines converts external applications (some histories) codes members argument).map ULift.down)
    (spineOperands converts external applications (some histories) codes members function).down argument = some checked
  simp only [found, Option.map_some, insertArgument, dite_eq_left rfl, Option.orElse_some]

/-- Opening an external product carries installed function histories to
the actual external body before interpreting its code applications. -/
theorem readWithSpines_product_replays {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {body : RawTerm}
    (selected : host.external.type scope.base token = some domain) (admissible : Admits domain.family.projection)
    {inner : MatchingRead host (site.externalBinder domain) body}
    (found : readWithSpines converts external applications (some (histories.externalBinder domain))
      (fun slot => (codes slot).map (·.external domain))
      (externalMembers converts external applications members domain admissible) body = some inner) :
    readWithSpines converts external applications (some histories) codes members (.infinitaryProduct token body) =
      some (inner.product selected) := by
  classical
  simp only [readWithSpines] at found
  simp only [readWithSpines, readWithTables, Option.attach_eq_some _ ⟨domain, selected⟩, Option.bind_some,
    Option.map_some, Option.map_none, dite_eq_left admissible, found]

end SpineReplay

section DecodedReplay

variable (histories : Option (Functions host site)) (decoded : DecodedFunctions host site)
  (codes : SignatureNativeMotiveMatching.Slots host site) (members : Members host site)

/-- A decoded application can use the checked identity domain as its
type name, even when there was no successful earlier name lookup. -/
theorem selectFrom_expected_replays {domain source : RawTerm} (code : MatchingRead host site domain)
    (previous : Option (MemberRead host site source)) (arguments : Members host site)
    (absent : previous.bind (selectWith code) = none) {read : MemberRead host site source}
    (found : decoded.readStrictWith arguments (nameAt host scope domain) source = some read)
    {selected : SelectedMember code.code.tree.evaluate (code.code.tree.motions code.code.leaves) source}
    (converted : selectWith code read = some selected) :
    selectFrom code (some decoded) previous arguments = some selected := by
  simp only [selectFrom, absent, Option.orElse_none, found, Option.bind_some, converted, Option.orElse_some]

theorem selectFrom_expected_display_replays {domain source : RawTerm} (code : MatchingRead host site domain)
    (previous : Option (MemberRead host site source)) (arguments : Members host site)
    (absent : previous.bind (selectWith code) = none)
    (strict : (decoded.readStrictWith arguments (nameAt host scope domain) source).bind (selectWith code) = none)
    {read : MemberRead host site source}
    (found : decoded.readWith arguments (nameAt host scope domain) source = some read)
    {selected : SelectedMember code.code.tree.evaluate (code.code.tree.motions code.code.leaves) source}
    (converted : selectWith code read = some selected) :
    selectFrom code (some decoded) previous arguments = some selected := by
  simp only [selectFrom, absent, Option.orElse_none, strict, found, Option.bind_some, converted]

theorem readMemberWithTables_positive_replays {function argument : RawTerm}
    {read : MemberRead host site (.positiveApply function argument)}
    (found : decoded.readStrictWith (tableOperands converts external applications histories (some decoded) codes members
      (.positiveApply function argument)).down (resultNames members) (.positiveApply function argument) = some read) :
    readMemberWithTables converts external applications histories (some decoded) codes members
      (.positiveApply function argument) = some ⟨read⟩ := by
  change ((decodedMember (some decoded) (tableOperands converts external applications histories (some decoded) codes members
    (.positiveApply function argument)).down (resultNames members) (.positiveApply function argument)).orElse
      fun _ => members (.positiveApply function argument)).map ULift.up = _
  simp only [decodedMember, Option.bind_some, found, Option.orElse_some, Option.map_some]

theorem readMemberWithTables_external_replays {function : RawTerm} {token : Nat}
    {read : MemberRead host site (.externalApply function token)}
    (found : decoded.readStrictWith (tableOperands converts external applications histories (some decoded) codes members
      (.externalApply function token)).down (resultNames members) (.externalApply function token) = some read) :
    readMemberWithTables converts external applications histories (some decoded) codes members
      (.externalApply function token) = some ⟨read⟩ := by
  change ((decodedMember (some decoded) (tableOperands converts external applications histories (some decoded) codes members
    (.externalApply function token)).down (resultNames members) (.externalApply function token)).orElse
      fun _ => members (.externalApply function token)).map ULift.up = _
  simp only [decodedMember, Option.bind_some, found, Option.orElse_some, Option.map_some]

theorem readWithTables_product_replays {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {body : RawTerm}
    (selected : host.external.type scope.base token = some domain) (admissible : Admits domain.family.projection)
    {inner : MatchingRead host (site.externalBinder domain) body}
    (found : readWithTables converts external applications (histories.map (·.externalBinder domain))
      (some (decoded.externalBinder domain)) (fun slot => (codes slot).map (·.external domain))
      (externalMembers converts external applications members domain admissible) body = some inner) :
    readWithTables converts external applications histories (some decoded) codes members (.infinitaryProduct token body) =
      some (inner.product selected) := by
  classical
  simp only [readWithTables, Option.attach_eq_some _ ⟨domain, selected⟩, Option.bind_some, Option.map_some,
    dite_eq_left admissible, found]

end DecodedReplay

theorem readWithTables_identity_replays (histories : Option (Functions host site)) (decoded : Option (DecodedFunctions host site))
    (codes : SignatureNativeMotiveMatching.Slots host site) (members : Members host site)
    {domain first last : RawTerm} {read : MatchingRead host site domain}
    (codeAt : readWithTables converts external applications histories decoded codes members domain = some read)
    {lower : SelectedMember read.code.tree.evaluate (read.code.tree.motions read.code.leaves) first}
    {upper : SelectedMember read.code.tree.evaluate (read.code.tree.motions read.code.leaves) last}
    (lowerAt : selectFrom read decoded
      ((readMemberWithTables converts external applications histories decoded codes members first).map ULift.down)
      (tableOperands converts external applications histories decoded codes members first).down = some lower)
    (upperAt : selectFrom read decoded
      ((readMemberWithTables converts external applications histories decoded codes members last).map ULift.down)
      (tableOperands converts external applications histories decoded codes members last).down = some upper) :
    readWithTables converts external applications histories decoded codes members (.memberIdentity domain first last) =
      some (identity read lower upper) := by
  simp only [readWithTables, codeAt, Option.bind_some, lowerAt, upperAt, Option.map_some]

theorem readWithSpines_identity_replays (histories : Option (Functions host site))
    (codes : SignatureNativeMotiveMatching.Slots host site) (members : Members host site)
    {domain first last : RawTerm} {read : MatchingRead host site domain}
    (codeAt : readWithSpines converts external applications histories codes members domain = some read)
    {lower : SelectedMember read.code.tree.evaluate (read.code.tree.motions read.code.leaves) first}
    {upper : SelectedMember read.code.tree.evaluate (read.code.tree.motions read.code.leaves) last}
    (lowerAt : (readMemberWithSpines converts external applications histories codes members first).bind
      (fun member => selectWith read member.down) = some lower)
    (upperAt : (readMemberWithSpines converts external applications histories codes members last).bind
      (fun member => selectWith read member.down) = some upper) :
    readWithSpines converts external applications histories codes members (.memberIdentity domain first last) =
      some (identity read lower upper) := by
  simp only [readWithSpines] at codeAt
  simp only [readMemberWithSpines] at lowerAt upperAt
  simp only [readWithSpines, readWithTables, codeAt, Option.bind_some, selectFrom, Option.bind_map,
    Function.comp_def, lowerAt, upperAt, Option.map_some]

theorem readWith_identity_replays (codes : SignatureNativeMotiveMatching.Slots host site) (members : Members host site)
    {domain first last : RawTerm} {read : MatchingRead host site domain}
    (codeAt : readWith converts external applications codes members domain = some read)
    {lower : SelectedMember read.code.tree.evaluate (read.code.tree.motions read.code.leaves) first}
    {upper : SelectedMember read.code.tree.evaluate (read.code.tree.motions read.code.leaves) last}
    (lowerAt : (readMember converts external applications codes members first).bind
      (fun member => selectWith read member.down) = some lower)
    (upperAt : (readMember converts external applications codes members last).bind
      (fun member => selectWith read member.down) = some upper) :
    readWith converts external applications codes members (.memberIdentity domain first last) = some (identity read lower upper) :=
  readWithSpines_identity_replays converts external applications none codes members codeAt lowerAt upperAt

theorem readWith_product_replays (codes : SignatureNativeMotiveMatching.Slots host site) (members : Members host site)
    {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {body : RawTerm}
    (selected : host.external.type scope.base token = some domain) (admissible : Admits domain.family.projection)
    {inner : MatchingRead host (site.externalBinder domain) body}
    (found : readWith converts external applications (fun slot => (codes slot).map (·.external domain))
      (externalMembers converts external applications members domain admissible) body = some inner) :
    readWith converts external applications codes members (.infinitaryProduct token body) = some (inner.product selected) := by
  classical
  change ((host.external.type scope.base token).attach.bind fun picked =>
    let previous := fun slot => (codes slot).map (·.external picked.val)
    let current := if admission : Admits picked.val.family.projection then
      externalMembers converts external applications members picked.val admission else fun _ => none
    (readWith converts external applications previous current body).map (MatchingRead.product picked.property)) = _
  rw [Option.attach_eq_some _ ⟨domain, selected⟩, Option.bind_some]
  change (readWith converts external applications (fun slot => (codes slot).map (·.external domain))
    (if admission : Admits domain.family.projection then externalMembers converts external applications members domain admission
      else fun _ => none) body).map (MatchingRead.product selected) = _
  rw [dite_eq_left admissible, found, Option.map_some]

end Reader

end
end NatCubical.Glue.Sections.SignatureNativeCodeJIdentityMotive
