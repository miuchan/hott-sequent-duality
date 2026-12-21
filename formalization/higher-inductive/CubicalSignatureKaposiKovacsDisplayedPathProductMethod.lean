import CubicalSignatureKaposiKovacsDisplayedPathProductMotiveExample
import CubicalSignatureKaposiKovacsDisplayedMemberWeakening
import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt SectionAt)
open SignatureLexicalTypeClosure (TypeForm TypeAt Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase fieldPrefix field_commutes baseProjection)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening decodedField Locals)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes Step compileField decoded evaluatedCode selectCode noCodeIdentities)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedCodeWeakening (recheck recheck_iff recheck_name recheck_predicate)
open SignatureKaposiKovacsDisplayedProofMotive
  (ApplicationDisplay opened eraseOpening motiveSource reflexiveSource reflexive_reads checkedReflexivity reflexiveChecked native_reflexive_proof)
open SignatureKaposiKovacsDisplayedProofMotiveNative
  (Head readHead read_head_exact openedBranch reflexiveBranch reflexive_operands atPointArgument)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host initial)
open SignatureKaposiKovacsDisplayedPathProduct.Example
  (extended extendedScope extendedErase extendedDomain extendedPoint extended_point_exists head opened_conversion reflexive_conversion)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberInPrefix memberInPrefix_parameter)
open SignatureKaposiKovacsDisplayedRules (memberProof)
open SignatureKaposiKovacsDisplayedOlderPositive (Point PredicateAt)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedMotiveHistory (Entry)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (tryLiftAt tryLiftAt_accepts tryLiftAtCompatible Source Matches identityDomain)
open SignatureLargeApplication (decodedArgument decodedArgument_at)
open BoundSides (CubeSub)

noncomputable section

def startingPoint : LiftedMember extendedErase extendedDomain.code extendedDomain.witness host (.variable 1) :=
  Classical.choose extended_point_exists

theorem starting_point_reads : tryLiftAt extendedDomain extendedPoint = some startingPoint :=
  Classical.choose_spec extended_point_exists

abbrev sourceCode : RawTerm := reflexiveSource 0 (.variable 2) (.variable 1)
def methodSource : RawType := .decode sourceCode

private abbrev openedCut := openedBranch extendedDomain startingPoint head rfl
private abbrev originalCut := reflexiveBranch extendedDomain startingPoint head

abbrev nativeMethodCode := originalCut.app (checkedReflexivity extendedDomain startingPoint originalCut (reflexive_conversion startingPoint))

theorem native_method_code : RawTerm.code host extendedScope sourceCode = some nativeMethodCode :=
  reflexive_reads extendedDomain startingPoint originalCut (reflexive_conversion startingPoint)

theorem native_method_checks :
    RawType.elaborate host extendedScope methodSource = some (.decoded nativeMethodCode) :=
  (RawType.elaborate_iff host).mpr (.decode native_method_code)

/-- The actual code read under the opened proof and endpoint slots
determines the displayed type of the written reflexivity method. -/
abbrev OpenedCode := CheckedCode host (scope := opened extendedDomain startingPoint)
  (eraseOpening extendedDomain startingPoint) (motiveSource 0)

def methodCode (body : OpenedCode) : CheckedCode host extendedErase sourceCode :=
  let shown := ApplicationDisplay.ofCode extendedDomain startingPoint openedCut (opened_conversion startingPoint) body
  let aligned := reflexive_operands extendedDomain startingPoint head rfl (opened_conversion startingPoint)
    (reflexive_conversion startingPoint) (native_reflexive_proof extendedDomain startingPoint)
  reflexiveChecked extendedDomain startingPoint openedCut (opened_conversion startingPoint)
    originalCut (reflexive_conversion startingPoint) shown aligned

variable (body : OpenedCode)

abbrev formation : TypeForm extendedScope.total := .decoded (methodCode body).code

theorem method_derives : RawType.Derives host extendedScope methodSource (formation body) :=
  .decode (methodCode body).checked

def methodFamily := decodedField extendedErase (methodCode body).code (methodCode body).witness

def methodStep : Step (host := host) (formation body) extendedErase :=
  ⟨methodFamily body, extended.compiled.locals.bind (methodFamily body) none⟩

def methodReader : OtherCodes host := extended.motiveMethodReader (methodCode body)

theorem method_code_selected :
    selectCode (methodReader body) extended.compiled.locals sourceCode = some (methodCode body) :=
  extended.motiveMethodReader_here (methodCode body)

private theorem compile_selected {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
    {source : RawTerm} (code : CheckedCode host over source) (locals : Locals host over) (reader : OtherCodes host)
    (found : selectCode reader locals source = some code) :
    let family := decodedField over code.code code.witness
    compileField reader noCodeIdentities locals (Recipe.ofDerives (.decode code.checked)) =
      some ⟨family, locals.bind family none⟩ := by
  have recipe : Recipe.ofDerives (.decode code.checked) = Recipe.decoded code.checked :=
    eq_of_heq ((Recipe.ofDerives (.decode code.checked)).source_unique (Recipe.decoded code.checked))
  rw [recipe]
  unfold compileField
  change ((decoded reader locals code.checked (fieldValue (.decoded code.code) over))).map _ = _
  unfold decoded evaluatedCode
  rw [found]
  rfl

theorem method_field_accepted :
    compileField (methodReader body) noCodeIdentities extended.compiled.locals (Recipe.ofDerives (method_derives body)) =
      some (methodStep body) :=
  compile_selected (methodCode body) extended.compiled.locals (methodReader body) (method_code_selected body)

def methodMotive : Entry host extendedErase methodSource := Entry.ofBody extendedDomain startingPoint body

def withMethod :=
  extended.installWith (methodReader body) noCodeIdentities (method_derives body) (method_field_accepted body)
    (some (methodMotive body))

theorem installs_method :
    extended.advanceUsing (methodReader body) noCodeIdentities methodSource (some (methodMotive body)) = some (withMethod body) :=
  extended.advanceUsing_replay (methodReader body) noCodeIdentities (method_derives body) (method_field_accepted body)
    (some (methodMotive body))

theorem signature_checks_with_method :
    SignatureKaposiKovacsSyntax.checkSignature host initial (extended.written ++ [methodSource]) =
      some (withMethod body).fields.finish := by
  rw [← extended.advanceUsing_written (methodReader body) noCodeIdentities methodSource (installs_method body)]
  exact (withMethod body).fields.checks

abbrev afterMethod := extendedScope.bind (formation body)
abbrev afterErase := fieldErase (methodFamily body)

/-- The normal field view returns the newly bound generic method at
position zero, with the predicate used by the actual installation. -/
def methodReading : Reading host (afterErase body) (.variable 0) := by
  let tail : Fields host (afterMethod body) [] := .empty _
  let display : DisplayedFields tail (afterErase body) := .empty _
  exact Reading.ofPoint (Point.fromSuffix extendedErase (methodCode body).code (methodCode body).witness tail display)

abbrev scopeWeakening := ScopeWeakening.bind extendedScope (formation body)

def laterDomain : CheckedCode host (afterErase body) (.variable 3) :=
  extendedDomain.weaken (scopeWeakening body) (fieldPrefix (methodFamily body)) (field_commutes (methodFamily body))

def laterPoint : Reading host (afterErase body) (.variable 2) :=
  extendedPoint.weakenVariable (scopeWeakening body) (fieldPrefix (methodFamily body)) (field_commutes (methodFamily body))

theorem later_domain_name :
    (laterDomain body).code.name = (baseProjection (formation body)).thenMap extendedDomain.code.name :=
  (Classical.choose_spec ((scopeWeakening body).variable_code extendedDomain.checked)).2

def laterHead : Head (laterDomain body) 1 where
  origin := head.origin
  code := head.code
  proofCode := head.proofCode
  parameters := (baseProjection (formation body)).thenMap head.parameters
  term := SignatureLargeApplication.weakenTerm (baseProjection (formation body)) head.term
  projects := fun entry => head.projects ((baseProjection (formation body)).apply entry)
  reads := by
    have weakening := (scopeWeakening body).locals 0
    have earlier : extendedScope.locals[0]? =
        some (.bound ⟨head.origin, .inductiveProduct head.code head.body, head.parameters⟩ head.term head.projects) :=
      head.reads
    exact weakening.trans (congrArg (Option.map (Value.weaken (baseProjection (formation body)))) earlier)
  argumentName := (congrArg (baseProjection (formation body)).thenMap head.argumentName).trans
    (later_domain_name body).symm

theorem later_head_reads : readHead (laterDomain body) 1 = some (laterHead body) :=
  read_head_exact (laterDomain body) (laterHead body)

private theorem original_annotation : extendedPoint.ordinaryCode = extendedDomain.code.name := by
  have converted := startingPoint.reads
  unfold Host.atMember at converted
  rw [extendedPoint.checked, Option.bind_some, extendedPoint.erases] at converted
  exact (host.identity.member_eq_some _ _).mp converted |>.choose |> host.identity.sound

private def laterConversion :
    Source (laterPoint body) (laterDomain body).code (Map.identityMap (afterMethod body).total) :=
  ⟨(congrArg (baseProjection (formation body)).thenMap original_annotation).trans (later_domain_name body).symm⟩

theorem later_point_exists :
    ∃ lifted, tryLiftAt (laterDomain body) (laterPoint body) = some lifted := by
  have witness : Matches (reading := laterPoint body) (identityDomain (laterDomain body))
      (memberInPrefix (afterErase body) (laterDomain body).code (laterConversion body).member) := rfl
  exact Option.isSome_iff_exists.mp (tryLiftAt_accepts (laterConversion body) witness)

def laterLift : LiftedMember (afterErase body) (laterDomain body).code (laterDomain body).witness host (.variable 2) :=
  Classical.choose (later_point_exists body)

theorem later_lift_reads :
    tryLiftAt (laterDomain body) (laterPoint body) = some (laterLift body) :=
  Classical.choose_spec (later_point_exists body)

private abbrev oldProjection := baseProjection (formation body)

private abbrev toUniversal {X : Context.{0}} (code : Map X russellUniverse.{0}) :=
  (Russell.decoded.reindexFamilyMap code).value

private abbrev universalMember {X : Context.{0}} {code : Map X russellUniverse.{0}} (term : MemberAt code) :=
  term.term.name.thenMap (toUniversal code)

private theorem natural_decode {X Y : Context.{0}} (change : Map Y X) (code : Map X russellUniverse.{0}) :
    (SignatureLexical.decodedMap change code).value.thenMap (toUniversal code) = toUniversal (change.thenMap code) := by
  apply Map.equal_of_apply_eq
  intro d element
  let universeFamily : Fibrant.{1,0} russellUniverse.{0} := ⟨Russell.decoded, Russell.decodedKan⟩
  have same := congrArg Fibrant.family (universeFamily.reindex_compose code change)
  exact Sigma.ext (congrArg code.apply ((SignatureLexical.decodedMap change code).over element))
    ((Russell.decodeFibrant code).family.realizedMap_value change same element)

private theorem cast_member {X : Context.{0}} {before after : Map X russellUniverse.{0}} (same : before = after)
    (member : MemberAt before) : universalMember (show MemberAt after from same ▸ member) = universalMember member := by
  cases same
  rfl

private theorem selected_member {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
    {type written : RawTerm} (annotation : CheckedCode host over type) (value : Reading host over written)
    (lifted : LiftedMember over annotation.code annotation.witness host written) :
    universalMember lifted.member = value.term.name.thenMap (toUniversal value.code.name) := by
  have selected := lifted.reads
  unfold Host.atMember at selected
  rw [value.checked, Option.bind_some, value.erases] at selected
  obtain ⟨convert, result⟩ := (host.identity.member_eq_some _ _).mp selected
  exact (congrArg universalMember result).trans ((cast_member (host.identity.sound convert) value.ordinaryMember).trans
    ((congrArg value.ordinaryMember.term.name.thenMap (natural_decode value.change value.code.name)).symm.trans
      (congrArg (fun name => name.thenMap (toUniversal value.code.name)) value.ordinary_reads)))

theorem later_point_native :
    universalMember (laterLift body).member = (oldProjection body).thenMap (universalMember startingPoint.member) :=
  (selected_member (laterDomain body) (laterPoint body) (laterLift body)).trans
    (congrArg (oldProjection body).thenMap (selected_member extendedDomain extendedPoint startingPoint).symm)

private theorem cut_member {X Y : Context.{0}} (change : Map Y X) (code : Term X russellUniverse.{0})
    {source : Map Y russellUniverse.{0}} (same : source = change.thenMap code.name) (member : MemberAt source) :
    (decodedArgument change code (same ▸ member)).name.thenMap (toUniversal code.name) = universalMember member :=
  (congrArg (fun map => (show MemberAt (change.thenMap code.name) from same ▸ member).term.name.thenMap map)
    (natural_decode change code.name)).trans (cast_member same member)

private abbrev laterCut := reflexiveBranch (laterDomain body) (laterLift body) (laterHead body)

theorem later_cut_parameter :
    (laterCut body).parameters = (oldProjection body).thenMap originalCut.parameters := by
  have before := cut_member head.parameters head.code head.argumentName.symm startingPoint.member
  have after := cut_member (laterHead body).parameters (laterHead body).code
    (laterHead body).argumentName.symm (laterLift body).member
  have values : ((laterCut body).parameters).thenMap (toUniversal head.code.name) =
      ((oldProjection body).thenMap originalCut.parameters).thenMap (toUniversal head.code.name) :=
    after.trans ((later_point_native body).trans (congrArg (oldProjection body).thenMap before.symm))
  apply Map.equal_of_apply_eq
  intro d entry
  apply (Russell.decoded.reindexLift head.code.name).ext
  · exact (decodedArgument_at (laterHead body).parameters head.code
      ((laterHead body).argumentName.symm ▸ (laterLift body).member) entry).trans
      (decodedArgument_at head.parameters head.code (head.argumentName.symm ▸ startingPoint.member)
        ((oldProjection body).apply entry)).symm
  · exact congrArg (fun map => map.apply entry) values

theorem later_cut_function :
    (laterCut body).function.name = (oldProjection body).thenMap originalCut.function.name := by
  apply Map.equal_of_apply_eq
  intro d entry
  let old := (oldProjection body).apply entry
  let left := (laterCut body).parameters.apply entry
  let right := originalCut.parameters.apply old
  let function := head.term.name.apply old
  have leftAt : (Russell.decodeFibrant head.code.name).family.projection.apply left = function.1 :=
    (decodedArgument_at (laterHead body).parameters head.code
      ((laterHead body).argumentName.symm ▸ (laterLift body).member) entry).trans (head.projects old).symm
  have rightAt : (Russell.decodeFibrant head.code.name).family.projection.apply right = function.1 :=
    (decodedArgument_at head.parameters head.code (head.argumentName.symm ▸ startingPoint.member) old).trans
      (head.projects old).symm
  exact DependentProduct.evaluate_eq (b := head.body.formed.projection) (first := function) (next := function) rfl
    (congrArg (fun map => map.apply entry) (later_cut_parameter body)) leftAt rightAt

private abbrev oldIdentity := SignatureKaposiKovacsDisplayedSmallIdentity.identity extendedDomain startingPoint startingPoint

private abbrev newIdentity := SignatureKaposiKovacsDisplayedSmallIdentity.identity (laterDomain body) (laterLift body) (laterLift body)

theorem later_reflexive_identity : oldIdentity.substitute (oldProjection body) = newIdentity body := by
  apply MemberIdentity.eq_of_endpoints (later_domain_name body).symm
  · exact (oldIdentity.substitute_endpoint (oldProjection body) false).trans (later_point_native body).symm
  · exact (oldIdentity.substitute_endpoint (oldProjection body) true).trans (later_point_native body).symm

theorem later_reflexive_code :
    (newIdentity body).code = (oldProjection body).thenMap oldIdentity.code :=
  (congrArg MemberIdentity.code (later_reflexive_identity body)).symm.trans (oldIdentity.substitute_code (oldProjection body))

theorem later_reflexive_conversion :
    host.identity.converts (newIdentity body).code (laterCut body).target :=
  (later_reflexive_code body).trans
    ((congrArg (oldProjection body).thenMap (reflexive_conversion startingPoint)).trans
      (congrArg (fun map => map.thenMap head.proofCode.name) (later_cut_parameter body)).symm)

abbrev laterSourceCode := reflexiveSource 1 (.variable 3) (.variable 2)
abbrev laterNativeMethodCode := (laterCut body).app
  (checkedReflexivity (laterDomain body) (laterLift body) (laterCut body) (later_reflexive_conversion body))

theorem later_native_method_code :
    RawTerm.code host (afterMethod body) laterSourceCode = some (laterNativeMethodCode body) :=
  reflexive_reads (laterDomain body) (laterLift body) (laterCut body) (later_reflexive_conversion body)

private theorem comparison_named {X Y Z T : Context.{0}} (old : Fibrant.{1,0} X)
    (line : PathLine Y old.family.projection) (change : Map Z Y) (ambient : Map T X)
    (shape : PathLine.LinePull line change ambient) {new : Fibrant.{1,0} T}
    (agrees : old.reindex ambient = new) :
    StrictSmallDisplayedPaths.Comparison old.family line new.family
      (StrictSmallDisplayedPaths.namedLine old line change ambient shape agrees) change := by
  cases agrees
  exact StrictSmallDisplayedPaths.Comparison.ofLinePull ambient shape

private theorem substitute_comparison {X Y : Context.{0}} (identity : MemberIdentity X) (change : Map Y X) :
    StrictSmallDisplayedPaths.Comparison identity.ambient.family identity.line (identity.substitute change).ambient.family
      (identity.substitute change).line change :=
  (identity.substituted_line change) ▸ comparison_named identity.ambient identity.line change change
    (identity.substitutionShape change) (identity.substitute_ambient change)

private theorem identity_comparison :
    StrictSmallDisplayedPaths.Comparison oldIdentity.ambient.family oldIdentity.line (newIdentity body).ambient.family
      (newIdentity body).line (oldProjection body) :=
  (later_reflexive_identity body) ▸ substitute_comparison oldIdentity (oldProjection body)

private abbrev oldReflexivity := SignatureKaposiKovacsDisplayedSmallIdentityReflexivity.nativeProof extendedDomain startingPoint
private abbrev newReflexivity := SignatureKaposiKovacsDisplayedSmallIdentityReflexivity.nativeProof (laterDomain body) (laterLift body)

private def compactAt {X : Context.{0}} (identity : MemberIdentity X) (proof : MemberAt identity.code)
    {d : Nat} (entry : X.At d) : SmallDisplayedPaths.Member identity.ambient identity.line entry :=
  let decoded : SectionAt identity.family := cast (congrArg SectionAt identity.code_decodes) proof
  decoded.atParameter entry ▸ (decoded.term.name.apply entry).2

private theorem transported_payload {X : Context.{0}} {A B : Fibrant.{1,0} X} (same : A = B)
    (proof : SectionAt A) {d : Nat} (entry : X.At d) :
    HEq ((cast (congrArg SectionAt same) proof : SectionAt B).term.name.apply entry).2 (proof.term.name.apply entry).2 := by
  cases same
  rfl

private theorem payload_at {X : Type 1} {F : X → Type} {begin next : X} (same : begin = next) (piece : F begin) :
    HEq (show F next from same ▸ piece) piece := by
  cases same
  rfl

private theorem compact_payload {X : Context.{0}} (identity : MemberIdentity X) (proof : MemberAt identity.code)
    {d : Nat} (entry : X.At d) : HEq (compactAt identity proof entry) ((universalMember proof).apply entry).2 :=
  let decoded : SectionAt identity.family := cast (congrArg SectionAt identity.code_decodes) proof
  (payload_at (decoded.atParameter entry) (decoded.term.name.apply entry).2).trans
    (transported_payload identity.code_decodes proof entry)

private theorem encoded_cast {X : Context.{0}} (identity : MemberIdentity X) {d : Nat} {first next : X.At d}
    (same : first = next) (member : SmallDisplayedPaths.Member identity.ambient identity.line first) :
    (SmallDisplayedPaths.Member.encode (family := identity.ambient)
      (show SmallDisplayedPaths.Member identity.ambient identity.line next from same ▸ member)).value =
      (SmallDisplayedPaths.Member.encode (family := identity.ambient) member).value := by
  cases same
  rfl

private theorem compact_reads {X : Context.{0}} (identity : MemberIdentity X) (proof : MemberAt identity.code)
    {d : Nat} (entry : X.At d) :
    (SmallDisplayedPaths.Member.encode (family := identity.ambient) (compactAt identity proof entry)).value =
      ((memberProof identity proof).apply entry).2.value :=
  let decoded : SectionAt identity.family := cast (congrArg SectionAt identity.code_decodes) proof
  encoded_cast identity (decoded.atParameter entry) (decoded.term.name.apply entry).2

private theorem second_payload {P : Type 1} {F : P → Type} {first next : Sigma F} (same : first = next) :
    HEq first.2 next.2 := by
  cases same
  rfl

private theorem ambient_alignment : oldIdentity.ambient.reindex (oldProjection body) = (newIdentity body).ambient :=
  (oldIdentity.substitute_ambient (oldProjection body)).trans (congrArg MemberIdentity.ambient (later_reflexive_identity body))

private abbrev ambientProjection := oldIdentity.ambient.family.realizedMap (oldProjection body)
  (congrArg Fibrant.family (ambient_alignment body))

private theorem projection_payload {d : Nat} (value : (newIdentity body).ambient.family.total.At d) :
    HEq ((ambientProjection body).value.apply value).2 value.2 :=
  oldIdentity.ambient.family.realizedMap_value (oldProjection body)
    (congrArg Fibrant.family (ambient_alignment body)) value

private theorem ambient_universal :
    (ambientProjection body).value.thenMap (toUniversal oldIdentity.type) = toUniversal (newIdentity body).type := by
  apply Map.equal_of_apply_eq
  intro d value
  have over := congrArg oldIdentity.type.apply ((ambientProjection body).over value)
  have types := congrArg (fun name => name.apply value.1) (later_domain_name body)
  exact Sigma.ext (over.trans types.symm) (projection_payload body value)

private theorem old_point_reads {d : Nat} (entry : (afterMethod body).total.At d) :
    (ambientProjection body).value.apply ((laterLift body).member.term.name.apply entry) =
      startingPoint.member.term.name.apply ((oldProjection body).apply entry) := by
  apply (Russell.decoded.reindexLift oldIdentity.type).ext
  · exact ((ambientProjection body).over _).trans
      ((congrArg (oldProjection body).apply ((laterLift body).member.atParameter entry)).trans
        (startingPoint.member.atParameter ((oldProjection body).apply entry)).symm)
  · exact (congrArg (fun map => map.apply ((laterLift body).member.term.name.apply entry)) (ambient_universal body)).trans
      (congrArg (fun map => map.apply entry) (later_point_native body))

private theorem reflexivity_cube {d : Nat} (entry : (afterMethod body).total.At d) :
    (ambientProjection body).value.apply (((memberProof (newIdentity body) (newReflexivity body)).apply entry).2.value) =
      ((memberProof oldIdentity oldReflexivity).apply ((oldProjection body).apply entry)).2.value := by
  have first := congrArg (fun map => (map.apply entry).2.value)
    (SignatureKaposiKovacsDisplayedSmallIdentityReflexivity.nativeProof_line (laterDomain body) (laterLift body))
  let old := (oldProjection body).apply entry
  have last := congrArg (fun map => (map.apply old).2.value)
    (SignatureKaposiKovacsDisplayedSmallIdentityReflexivity.nativeProof_line extendedDomain startingPoint)
  exact (congrArg (ambientProjection body).value.apply first).trans
    (((ambientProjection body).value.natural ((laterLift body).member.term.name.apply entry) CubeSub.weaken).symm.trans
      ((congrArg (fun value => oldIdentity.ambient.family.total.restrict value CubeSub.weaken)
        (old_point_reads body entry)).trans last.symm))

private theorem compact_weakens {X Y : Context.{0}} (old : MemberIdentity X) (new : MemberIdentity Y)
    (change : Map Y X) (aligned : new.code = change.thenMap old.code)
    (compatible : StrictSmallDisplayedPaths.Comparison old.ambient.family old.line new.ambient.family new.line change)
    (projection : FamilyMap new.ambient.family.projection old.ambient.family.projection change)
    (keepsFibre : ∀ {d} (value : new.ambient.family.total.At d), HEq (projection.value.apply value).2 value.2)
    (first : MemberAt old.code) (next : MemberAt new.code)
    (reads : ∀ {d} (entry : Y.At d),
      projection.value.apply (((memberProof new next).apply entry).2.value) =
        ((memberProof old first).apply (change.apply entry)).2.value) :
    universalMember next = change.thenMap (universalMember first) := by
  apply Map.equal_of_apply_eq
  intro d entry
  let base := change.apply entry
  let before := compactAt old first base
  let after := compactAt new next entry
  have whole : projection.value.apply (SmallDisplayedPaths.Member.encode (family := new.ambient) after).value =
      (SmallDisplayedPaths.Member.encode (family := old.ambient) before).value :=
    (congrArg projection.value.apply (compact_reads new next entry)).trans
      ((reads entry).trans (compact_reads old first base).symm)
  have payload : HEq before.val after.val :=
    (second_payload whole.symm).trans (keepsFibre (SmallDisplayedPaths.Member.encode (family := new.ambient) after).value)
  have coherent := compatible.members entry (before := before) (after := after) payload
  have code : ((universalMember next).apply entry).1 = ((universalMember first).apply base).1 :=
    (congrArg new.code.apply (next.atParameter entry)).trans
      ((congrArg (fun name => name.apply entry) aligned).trans (congrArg old.code.apply (first.atParameter base)).symm)
  exact Sigma.ext code ((compact_payload new next entry).symm.trans (coherent.symm.trans (compact_payload old first base)))

/-- The shifted native reflexive proof preserves its whole compact
value at the exact transported Russell code. -/
theorem reflexivity_weakens :
    universalMember (newReflexivity body) = (oldProjection body).thenMap (universalMember oldReflexivity) :=
  compact_weakens oldIdentity (newIdentity body) (oldProjection body) (later_reflexive_code body)
    (identity_comparison body) (ambientProjection body) (projection_payload body) oldReflexivity
    (newReflexivity body) (reflexivity_cube body)

private abbrev priorReflexivityArgument :=
  checkedReflexivity extendedDomain startingPoint originalCut (reflexive_conversion startingPoint)

private abbrev laterReflexivityArgument :=
  checkedReflexivity (laterDomain body) (laterLift body) (laterCut body) (later_reflexive_conversion body)

private abbrev priorMethodArgument := decodedArgument originalCut.parameters head.proofCode priorReflexivityArgument

private abbrev laterMethodArgument := decodedArgument (laterCut body).parameters head.proofCode (laterReflexivityArgument body)

private theorem cut_argument_change {X Y Z : Context.{0}} (code : Term Z russellUniverse.{0})
    (change : Map Y X) (old : Map X Z) (new : Map Y Z) (parameters : new = change.thenMap old)
    {before : Map X russellUniverse.{0}} {after : Map Y russellUniverse.{0}}
    (beforeType : before = old.thenMap code.name) (afterType : after = new.thenMap code.name)
    (first : MemberAt before) (next : MemberAt after)
    (members : universalMember next = change.thenMap (universalMember first)) :
    (decodedArgument new code (afterType ▸ next)).name = change.thenMap (decodedArgument old code (beforeType ▸ first)).name := by
  let prior : MemberAt (old.thenMap code.name) := beforeType ▸ first
  let later : MemberAt (new.thenMap code.name) := afterType ▸ next
  have left := cut_member new code afterType next
  have right := cut_member old code beforeType first
  have member := left.trans (members.trans (congrArg change.thenMap right.symm))
  apply Map.equal_of_apply_eq
  intro d entry
  apply (Russell.decoded.reindexLift code.name).ext
  · exact (decodedArgument_at new code later entry).trans
      ((congrArg (fun map => map.apply entry) parameters).trans
        (decodedArgument_at old code prior (change.apply entry)).symm)
  · exact congrArg (fun map => map.apply entry) member

theorem method_argument_weakens :
    (laterMethodArgument body).name = (oldProjection body).thenMap priorMethodArgument.name :=
  cut_argument_change head.proofCode (oldProjection body) originalCut.parameters (laterCut body).parameters
    (later_cut_parameter body) (host.identity.sound (reflexive_conversion startingPoint))
    (host.identity.sound (later_reflexive_conversion body)) oldReflexivity (newReflexivity body) (reflexivity_weakens body)

private theorem branch_code_change {X Y : Scope.{0}} {Z : Context.{0}} {before after : RawTerm}
    {code : Term Z russellUniverse.{0}} (change : Map Y.total X.total)
    (old : SignatureKaposiKovacsDisplayedProofMotive.Branch host X before code)
    (new : SignatureKaposiKovacsDisplayedProofMotive.Branch host Y after code)
    (first : MemberAt old.target) (next : MemberAt new.target)
    (sameFunction : new.function.name = change.thenMap old.function.name)
    (sameArgument : (decodedArgument new.parameters code next).name =
      change.thenMap (decodedArgument old.parameters code first).name) :
    (new.app next).name = change.thenMap (old.app first).name := by
  apply Map.equal_of_apply_eq
  intro d entry
  let prior := change.apply entry
  let left := (decodedArgument new.parameters code next).name.apply entry
  let right := (decodedArgument old.parameters code first).name.apply prior
  let leftFn := new.function.name.apply entry
  let rightFn := old.function.name.apply prior
  let codomain : TypeForm (Russell.decodeFibrant code.name).family.total := .universeType
  have leftAt : (Russell.decodeFibrant code.name).family.projection.apply left = leftFn.1 :=
    (decodedArgument_at new.parameters code next entry).trans (new.over entry).symm
  have rightAt : (Russell.decodeFibrant code.name).family.projection.apply right = rightFn.1 :=
    (decodedArgument_at old.parameters code first prior).trans (old.over prior).symm
  exact congrArg Sigma.snd (DependentProduct.evaluate_eq (b := codomain.formed.projection)
    (congrArg (fun map => map.apply entry) sameFunction)
    (congrArg (fun map => map.apply entry) sameArgument) leftAt rightAt)

theorem later_method_name :
    (laterNativeMethodCode body).name = (oldProjection body).thenMap (methodCode body).code.name :=
  branch_code_change (oldProjection body) originalCut (laterCut body) priorReflexivityArgument
    (laterReflexivityArgument body) (later_cut_function body) (method_argument_weakens body)

/-- Recheck the unchanged meaning of the compound method type under
the actual native declaration projection and revive its old predicate. -/
def reviveMethodCode (written : RawTerm) : Option (CheckedCode host (afterErase body) written) :=
  recheck (baseProjection (formation body)) (fieldPrefix (methodFamily body)) (field_commutes (methodFamily body))
    (methodCode body) written

theorem revive_method_iff (written : RawTerm) :
    (reviveMethodCode body written).isSome ↔
      ∃ term : Term (afterMethod body).total russellUniverse.{0},
        RawTerm.code host (afterMethod body) written = some term ∧
          term.name = (baseProjection (formation body)).thenMap (methodCode body).code.name :=
  recheck_iff _ _ _ _ _

theorem revive_shifted_method :
    (reviveMethodCode body laterSourceCode).isSome :=
  (revive_method_iff body laterSourceCode).mpr
    ⟨laterNativeMethodCode body, later_native_method_code body, later_method_name body⟩

def revivedMethod : CheckedCode host (afterErase body) laterSourceCode :=
  Classical.choose (Option.isSome_iff_exists.mp (revive_shifted_method body))

theorem revived_method_reads : reviveMethodCode body laterSourceCode = some (revivedMethod body) :=
  Classical.choose_spec (Option.isSome_iff_exists.mp (revive_shifted_method body))

private theorem recheck_predicate_at {X Y : Scope.{0}} {P Q : Context.{0}}
    {over : Map P X.total} {nextOver : Map Q Y.total}
    (native : Map Y.total X.total) (shown : Map Q P) (square : shown.thenMap over = nextOver.thenMap native)
    {source next : RawTerm} (code : CheckedCode host over source) (result : CheckedCode host nextOver next)
    (reads : recheck native shown square code next = some result) :
    PredicateAt.ofWitness result.witness (Map.identityMap Q) = PredicateAt.ofWitness code.witness shown := by
  classical
  unfold recheck at reads
  split at reads
  · cases reads
  · split at reads
    · cases Option.some.inj reads
      rfl
    · cases reads

theorem revived_predicate :
    PredicateAt.ofWitness (revivedMethod body).witness (Map.identityMap _) =
      PredicateAt.ofWitness (methodCode body).witness (fieldPrefix (methodFamily body)) :=
  recheck_predicate_at (oldProjection body) (fieldPrefix (methodFamily body)) (field_commutes (methodFamily body))
    (methodCode body) (revivedMethod body) (revived_method_reads body)

theorem method_coordinates :
    (methodReading body).predicateAt = PredicateAt.ofWitness (methodCode body).witness (fieldPrefix (methodFamily body)) := rfl

private def methodConversion :
    Source (methodReading body) (revivedMethod body).code (Map.identityMap (afterMethod body).total) :=
  ⟨(recheck_name (oldProjection body) (fieldPrefix (methodFamily body)) (field_commutes (methodFamily body))
    (methodCode body) laterSourceCode (revived_method_reads body)).symm⟩

/-- Check the actually bound method under the revived compound code,
retaining the displayed coordinate generated by the declaration. -/
theorem method_lift_exists :
    ∃ lifted, tryLiftAt (revivedMethod body) (methodReading body) = some lifted := by
  let result := revivedMethod body
  let selected := methodConversion body
  let site := memberInPrefix (afterErase body) result.code selected.member
  have parameter : site.thenMap (identityDomain result).parameters = Map.identityMap _ :=
    Map.equal_of_apply_eq (memberInPrefix_parameter (afterErase body) result.code selected.member)
  have shown : Matches (reading := methodReading body) (identityDomain result) site :=
    (congrArg (PredicateAt.ofWitness result.witness) parameter).trans
      ((revived_predicate body).trans (method_coordinates body).symm)
  exact Option.isSome_iff_exists.mp (tryLiftAt_accepts selected shown)

def methodLift : LiftedMember (afterErase body) (revivedMethod body).code (revivedMethod body).witness host (.variable 0) :=
  Classical.choose (method_lift_exists body)

theorem method_lift_reads :
    tryLiftAt (revivedMethod body) (methodReading body) = some (methodLift body) :=
  Classical.choose_spec (method_lift_exists body)

theorem compatible_method_lift_reads :
    tryLiftAtCompatible (revivedMethod body) (methodReading body) = some (methodLift body) := by
  unfold tryLiftAtCompatible
  rw [method_lift_reads body]
  rfl

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod
