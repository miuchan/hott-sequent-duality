import CubicalSignatureFixedMapCoherence
import CubicalSignatureNativeUniverseEnrichedRoofs
import CubicalSignatureNativeAlgebraTelescope
import CubicalSignatureNativePointedTraceMaps

namespace NatCubical.Glue.Sections.SignatureNativeMemberPathTraceMaps

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters forget time)
open RelativeMapHomotopy (FixedSquare)

universe u

noncomputable section

/-- A small native family with a chosen whole relative member path. The two chosen points
    are its actual signed sections. -/
structure Model (B : Context.{u}) where
  family : SignatureNativeUniverseRoofs.Model B
  path : RelativeMapHomotopy (Map.identityMap B) family.family.projection

namespace Model

variable {B : Context.{u}} (value : Model B)

def point (side : Bool) : Map B value.family.family.total := (value.path.atEnd side).value

theorem point_over (side : Bool) {d : Nat} (probe : B.At d) : value.family.family.projection.apply ((value.point side).apply probe) = probe :=
  (value.path.atEnd side).over probe

end Model

variable {B : Context.{u}} {source target : Model B} {rank : Nat}

abbrev NativeCube (source target : Model B) (rank : Nat) :=
  SignatureNativeUniverseEnrichedRoofs.Cube source.family target.family rank

def selectedPath (target : Model B) (rank : Nat) : RelativeMapHomotopy (forget B rank) target.family.family.projection :=
  target.path.precompose (forget B rank)

private theorem line_ext {first next : RelativeMapHomotopy (forget B rank) target.family.family.projection}
    (same : @first.line = @next.line) : first = next := by
  cases first
  cases next
  cases same
  rfl

/-- Apply the native map to the whole selected source member line at the same exterior name. -/
def imagePath (map : NativeCube source target rank) : RelativeMapHomotopy (forget B rank) target.family.family.projection where
  line probe := map.value.apply (source.path.line probe.1, (representable rank).restrict probe.2 CubeSub.weaken)
  lineAt probe := (map.over _).trans (source.path.lineAt probe.1)
  natural probe sub := (map.value.natural _ sub.lift).trans (congrArg map.value.apply
    (Prod.ext (source.path.natural probe.1 sub) (restrict_weaken_lift (representable rank) probe.2 sub)))

theorem imagePath_end (map : NativeCube source target rank) (side : Bool) {d : Nat} (probe : (Parameters B rank).At d) :
    ((imagePath map).atEnd side).value.apply probe = map.value.apply ((source.point side).apply probe.1, probe.2) :=
  (map.value.natural (source.path.line probe.1, (representable rank).restrict probe.2 CubeSub.weaken) (CubeSub.close side)).trans
    (congrArg map.value.apply (Prod.ext rfl (restrict_weaken_close (representable rank) probe.2 side)))

theorem imagePath_restrict (map : NativeCube source target rank) {degree : Nat} (sub : CubeSub rank degree) :
    (imagePath map).precompose (time B sub) = imagePath (map.restrict sub) := by
  apply line_ext
  funext d probe
  exact congrArg map.value.apply (Prod.ext rfl ((cubeMap sub).natural probe.2 CubeSub.weaken))

/-- The endpoints are preserved strictly. The selected member paths are compared by a full
    fixed-wall square, including both signed path faces and every mixed restriction. -/
structure Cube (source target : Model B) (rank : Nat) where
  value : NativeCube source target rank
  points : ∀ side, (imagePath value).atEnd side = (selectedPath target rank).atEnd side
  square : FixedSquare ((selectedPath target rank).atEnd false) ((selectedPath target rank).atEnd true)
  lower : square.atEnd false = imagePath value
  upper : square.atEnd true = selectedPath target rank

namespace Cube

theorem ext {first next : Cube source target rank} (map : first.value = next.value)
    (whole : @first.square.coherence.square = @next.square.coherence.square) : first = next := by
  cases first with
  | mk first fp firstSquare fl fu =>
    cases next with
    | mk next np nextSquare nl nu =>
      cases map
      rcases firstSquare with ⟨⟨firstLine, _, _⟩, _⟩
      rcases nextSquare with ⟨⟨nextLine, _, _⟩, _⟩
      cases whole
      rfl

variable (cube : Cube source target rank)

theorem point_exact (side : Bool) {d : Nat} (probe : (Parameters B rank).At d) :
    cube.value.value.apply ((source.point side).apply probe.1, probe.2) = (target.point side).apply probe.1 :=
  (imagePath_end cube.value side probe).symm.trans (congrArg (fun map => map.value.apply probe) (cube.points side))

theorem wall_exact (side : Bool) {d : Nat} (probe : (Parameters B rank).At d) :
    target.family.family.total.restrict (cube.square.coherence.square probe) (SquareAxes.closeJ d side) =
      target.family.family.total.restrict ((target.point side).apply probe.1) CubeSub.weaken := by
  cases side
  · exact cube.square.fixed probe false
  · exact cube.square.fixed probe true

abbrev pathFamily (target : Model B) (rank : Nat) :=
  FixedSquare.pathFamily ((selectedPath target rank).atEnd false) ((selectedPath target rank).atEnd true)

/-- Read the full square as an actual relative line of sections of the fixed-endpoint path family. -/
def motion : RelativeMapHomotopy (Map.identityMap (Parameters B rank)) (pathFamily target rank).displayed.projection :=
  cube.square.encode

theorem motion_reads : FixedSquare.decode cube.motion = cube.square := FixedSquare.decode_encode cube.square

theorem motion_lower : FixedSquare.readSection (cube.motion.atEnd false) = imagePath cube.value :=
  (FixedSquare.encode_end cube.square false).trans cube.lower

theorem motion_upper : FixedSquare.readSection (cube.motion.atEnd true) = selectedPath target rank :=
  (FixedSquare.encode_end cube.square true).trans cube.upper

def restrict {degree : Nat} (sub : CubeSub rank degree) : Cube source target degree where
  value := cube.value.restrict sub
  points side := (congrArg (fun path => path.atEnd side) (imagePath_restrict cube.value sub)).symm.trans
    (congrArg (RelativeMapHomotopy.precomposeEnd (time B sub)) (cube.points side))
  square := cube.square.precompose (time B sub)
  lower := (congrArg (RelativeMapHomotopy.precompose (time B sub)) cube.lower).trans (imagePath_restrict cube.value sub)
  upper := congrArg (RelativeMapHomotopy.precompose (time B sub)) cube.upper

theorem restrict_value {degree : Nat} (sub : CubeSub rank degree) : (cube.restrict sub).value = cube.value.restrict sub := rfl

theorem restrict_square {degree d : Nat} (sub : CubeSub rank degree) (probe : (Parameters B degree).At d) :
    (cube.restrict sub).square.coherence.square probe = cube.square.coherence.square ((time B sub).apply probe) := rfl

theorem restrict_id : cube.restrict CubeSub.identity = cube := by
  apply ext cube.value.restrict_id
  funext d probe
  exact congrArg cube.square.coherence.square (Prod.ext rfl
    (congrArg (fun value => value.apply probe.2) (cubeMap_identity rank)))

theorem restrict_compose {degree further : Nat} (one : CubeSub rank degree) (two : CubeSub degree further) :
    (cube.restrict one).restrict two = cube.restrict (one.thenDo two) := by
  apply ext (cube.value.restrict_compose one two)
  funext d probe
  exact congrArg cube.square.coherence.square (Prod.ext rfl
    (congrArg (fun value => value.apply probe.2) (cubeMap_compose one two)).symm)

theorem restrict_congruent {degree : Nat} {one two : CubeSub rank degree} (same : CubeEquivalent one two) :
    cube.restrict one = cube.restrict two := by
  apply ext (cube.value.restrict_congruent same)
  funext d probe
  exact congrArg cube.square.coherence.square (Prod.ext rfl
    (congrArg (fun value => value.apply probe.2) (cubeMap_congruent same)))

def presheaf (source target : Model B) : Presheaf.{u+1} where
  At := Cube source target
  restrict value sub := value.restrict sub
  identity value := value.restrict_id
  compose value one two := value.restrict_compose one two
  congruent := by
    intro d e point one two same
    exact point.restrict_congruent same

end Cube

section NativeFields

open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeAlgebraTelescope (CheckedMemberIdentity)

abbrev initial (B : Context.{u}) := Scope.empty B
abbrev afterUniverse (B : Context.{u}) := (initial B).bind .universeType

private def readUniverse {Γ : Context.{u}} : Map (TypeForm.universeType (Γ := Γ)).formed.total russellUniverse.{u} :=
  ⟨fun cube => cube.2, fun _ _ => rfl⟩

private def universeSection (B : Context.{u}) : Section (afterUniverse B).total (TypeForm.universeType (Γ := (initial B).total)) :=
  Section.fresh (original := initial B) .universeType

def lowCode (B : Context.{u}) : Term (afterUniverse B).total russellUniverse.{u} := (universeSection B).term.follow readUniverse

abbrev lowType (B : Context.{u}) := TypeForm.decoded (lowCode B)
abbrev afterLow (B : Context.{u}) := (afterUniverse B).bind (lowType B)

def highCode (B : Context.{u}) : Term (afterLow B).total russellUniverse.{u} :=
  ((universeSection B).weaken (baseProjection (lowType B))).term.follow readUniverse

abbrev highType (B : Context.{u}) := TypeForm.decoded (highCode B)
abbrev beforePath (B : Context.{u}) := (afterLow B).bind (highType B)

def pathDomain (B : Context.{u}) : Term (beforePath B).total russellUniverse.{u} :=
  (((universeSection B).weaken (baseProjection (lowType B))).weaken (baseProjection (highType B))).term.follow readUniverse

private def lowSection (B : Context.{u}) : Section (beforePath B).total (lowType B) :=
  (Section.fresh (original := afterUniverse B) (lowType B)).weaken (baseProjection (highType B))

private def highSection (B : Context.{u}) : Section (beforePath B).total (highType B) :=
  Section.fresh (original := afterLow B) (highType B)

def lowMember (B : Context.{u}) : MemberAt (pathDomain B).name :=
  SignatureLexical.member (lowSection B).parameter (lowCode B).name (lowSection B).term.name (lowSection B).over

def highMember (B : Context.{u}) : MemberAt (pathDomain B).name :=
  SignatureLexical.member (highSection B).parameter (highCode B).name (highSection B).term.name (highSection B).over

abbrev meaning (B : Context.{u}) := SignatureSurface.Binding.memberMeaning (lowMember B) (highMember B)

def pathCode (B : Context.{u}) : Term (beforePath B).total russellUniverse.{u} := .named (meaning B).code

abbrev pathType (B : Context.{u}) := TypeForm.decoded (pathCode B)
abbrev finish (B : Context.{u}) := (beforePath B).bind (pathType B)

def writtenPath : RawTerm := .memberIdentity (.variable 2) (.variable 1) (.variable 0)

def written : List RawType := [.typeUniverse, .decode (.variable 0), .decode (.variable 1), .decode writtenPath]

theorem lowRead (host : Host.{u}) (B : Context.{u}) : RawTerm.code host (afterUniverse B) (.variable 0) = some (lowCode B) := rfl
theorem highRead (host : Host.{u}) (B : Context.{u}) : RawTerm.code host (afterLow B) (.variable 1) = some (highCode B) := rfl
theorem domainRead (host : Host.{u}) (B : Context.{u}) : RawTerm.code host (beforePath B) (.variable 2) = some (pathDomain B) := rfl

variable (host : Host.{u}) (B : Context.{u}) (reflexive : host.identity.converts (pathDomain B).name (pathDomain B).name)

include reflexive in
private theorem convert_self (member : MemberAt (pathDomain B).name) : host.identity.member member = some member :=
  (SignatureSurface.Host.member_eq_some host.identity member member).mpr
    ⟨reflexive, by have name : host.identity.sound reflexive = rfl := Subsingleton.elim _ _
                   rw [name]⟩

def pathReading : CheckedMemberIdentity host (beforePath B) (.variable 2) (.variable 1) (.variable 0) (pathCode B) :=
  ⟨pathDomain B, domainRead host B, lowMember B, highMember B,
    convert_self host B reflexive (lowMember B), convert_self host B reflexive (highMember B), rfl⟩

include reflexive in
theorem pathRead : RawTerm.code host (beforePath B) writtenPath = some (pathCode B) := by
  let reading := pathReading host B reflexive
  have accepted := (RawTerm.member_identity_iff host (beforePath B) (.variable 2) (.variable 1) (.variable 0)
    (.core (.code (pathCode B)))).mpr ⟨reading.domain, reading.annotationRead, reading.lower, reading.upper,
      reading.lowerRead, reading.upperRead, congrArg (fun value => SignatureLexicalTypeClosure.Value.core (.code value)) reading.code_exact⟩
  change (RawTerm.elaborate host (beforePath B) writtenPath).bind Host.asCode = _
  rw [show RawTerm.elaborate host (beforePath B) writtenPath = _ from accepted]
  rfl

/-- The actual four lexical declarations, accepted whenever the host checks the one original
    reflexive conversion used for the two members at the declared code. -/
def fields : Fields host (initial B) written :=
  .extend .universeType (.typeUniverse _) (.extend (lowType B) (.decode (lowRead host B))
    (.extend (highType B) (.decode (highRead host B)) (.extend (pathType B) (.decode (pathRead host B reflexive)) (.empty _))))

include reflexive in
theorem checked : SignatureKaposiKovacsSyntax.checkSignature host (initial B) written = some (finish B) :=
  (fields host B reflexive).checks

end NativeFields

section Realization

open ConstructorIdentityIntegration (NamedLine)
open SignatureSurface (Term MemberAt SectionAt)
open SignatureIdentityCompiler (MemberIdentity)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host RawType)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeGraph)
open SignatureKaposiKovacsDecodedFields (Decoded Field FibreLine)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection basePrefix)
open SignatureMixedDependentChoices (OverMap join)
open SignatureLexicalChartReindex (observeMember observe_lift)

variable {B : Context.{u}}

structure Prefix (B : Context.{u}) where
  codeGraph : Graph (TypeForm.universeType (Γ := (initial B).total)) (Map.identityMap B)
  lower : Field (lowCode B) codeGraph.lift
  upper : Field (highCode B) lower.lift

set_option genSizeOf false in
structure Realization (B : Context.{u}) (proofCode : Term (beforePath B).total russellUniverse.{u} := pathCode B) where
  binders : Prefix B
  path : Field proofCode binders.upper.lift

namespace Realization

variable (value : Realization B) (host : Host.{u}) (reflexive : host.identity.converts (pathDomain B).name (pathDomain B).name)

/-- The complete substitution into the actual four accepted declarations uses the literal
    four chosen graphs. -/
def chart : OverMap (basePrefix (fields host B reflexive)) (Map.identityMap B) :=
  let terminal : Fields host (finish B) [] := .empty _
  let pathFields : Fields host (beforePath B) [.decode writtenPath] := .extend (pathType B) (.decode (pathRead host B reflexive)) terminal
  let highFields : Fields host (afterLow B) [.decode (.variable 1), .decode writtenPath] :=
    .extend (highType B) (.decode (highRead host B)) pathFields
  let lowFields : Fields host (afterUniverse B) [.decode (.variable 0), .decode (.variable 1), .decode writtenPath] :=
    .extend (lowType B) (.decode (lowRead host B)) highFields
  let pathChart := join (formed := pathType B) (basePrefix terminal) value.path ⟨value.path.lift, rfl⟩
  let highChart := join (formed := highType B) (basePrefix pathFields) value.binders.upper pathChart
  let lowChart := join (formed := lowType B) (basePrefix highFields) value.binders.lower highChart
  join (formed := TypeForm.universeType (Γ := (initial B).total)) (basePrefix lowFields) value.binders.codeGraph lowChart

def localLine : FibreLine (.named ((meaning B).substitute value.binders.upper.lift).type) (Map.identityMap B) :=
  FibreLine.ofProof ((meaning B).substitute value.binders.upper.lift) ((pathReading host B reflexive).proofAt value.path)

/-- Decoding the actual accepted proof recovers a selected whole member path. -/
def model : Model B where
  family := Russell.decodeFibrant ((meaning B).substitute value.binders.upper.lift).type
  path := ⟨(value.localLine host reflexive).line.value, (value.localLine host reflexive).over,
    (value.localLine host reflexive).line.natural⟩

end Realization

section Literal

variable (name : Map B russellUniverse.{u})
  (line : RelativeMapHomotopy (Map.identityMap B) (Russell.decodeFibrant name).family.projection)

private def chosenMember (side : Bool) : MemberAt name := ⟨.named (line.atEnd side).value, (line.atEnd side).over⟩

private def universeGraphAt : Graph (TypeForm.universeType (Γ := (initial B).total)) (Map.identityMap B) := universeGraph (Map.identityMap B) name

private theorem low_named : (universeGraphAt name).lift.thenMap (lowCode B).name = name :=
  SignatureNativeAlgebraFieldMaps.CodeEntry.fresh_name (scope := initial B) (universeGraphAt name)

private def lowGraph : Field (lowCode B) (universeGraphAt name).lift :=
  Field.ofMember ((low_named name).symm ▸ chosenMember name line false)

private theorem high_named : (lowGraph name line).lift.thenMap (highCode B).name = name :=
  (congrArg (fun parameters => parameters.thenMap (lowCode B).name) (lowGraph name line).lift_over).trans (low_named name)

private def highGraph : Field (highCode B) (lowGraph name line).lift :=
  Field.ofMember ((high_named name line).symm ▸ chosenMember name line true)

private abbrev sampled := (highGraph name line).lift

private theorem path_named : (sampled name line).thenMap (pathDomain B).name = name :=
  (congrArg (fun parameters => parameters.thenMap (highCode B).name) (highGraph name line).lift_over).trans (high_named name line)

private theorem lowSection_reads : (sampled name line).thenMap (lowSection B).term.name = (lowGraph name line).value :=
  (congrArg (fun parameters => parameters.thenMap (Section.fresh (original := afterUniverse B) (lowType B)).term.name)
    (highGraph name line).lift_over).trans (lowGraph name line).lift_value

private theorem highSection_reads : (sampled name line).thenMap (highSection B).term.name = (highGraph name line).value :=
  (highGraph name line).lift_value

private theorem observe_cast {actual expected : Map B russellUniverse.{u}} (same : actual = expected) (point : MemberAt actual) :
    observeMember (same ▸ point : MemberAt expected) = observeMember point := by
  cases same
  rfl

private theorem observe_introduced {G : Context.{u}} {code : Term G russellUniverse.{u}} {parameters : Map B G}
    (point : MemberAt (parameters.thenMap code.name)) :
    observeMember (Field.ofMember (code := code) point).member = observeMember point :=
  congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap (parameters.thenMap code.name)).value)
    (Field.member_ofMember_name point)

private theorem observe_section {P X : Context.{u}} {code : Term X russellUniverse.{u}}
    {parameter : Map P X} (name : Map P (Decoded code).total)
    (over : ∀ {d} (point : P.At d), (name.apply point).1 = parameter.apply point)
    (sample : Map B P) {fieldAt : Map B X} (field : Field code fieldAt)
    (actual : sample.thenMap name = field.value) :
    sample.thenMap (observeMember (SignatureLexical.member parameter code.name name over)) = observeMember field.member :=
  (congrArg sample.thenMap (observe_lift parameter code.name name over)).trans
    ((congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap code.name).value) actual).trans field.member_chart.symm)

private theorem low_observed : (sampled name line).thenMap (observeMember (lowMember B)) = observeMember (chosenMember name line false) := by
  have names := observe_section (code := lowCode B) (lowSection B).term.name (lowSection B).over
    (sampled name line) (lowGraph name line) (lowSection_reads name line)
  have decoded := observe_introduced (code := lowCode B) (parameters := (universeGraphAt name).lift)
    ((low_named name).symm ▸ chosenMember name line false)
  exact names.trans (decoded.trans (observe_cast (low_named name).symm (chosenMember name line false)))

private theorem high_observed : (sampled name line).thenMap (observeMember (highMember B)) = observeMember (chosenMember name line true) := by
  have names := observe_section (code := highCode B) (highSection B).term.name (highSection B).over
    (sampled name line) (highGraph name line) (highSection_reads name line)
  have decoded := observe_introduced (code := highCode B) (parameters := (lowGraph name line).lift)
    ((high_named name line).symm ▸ chosenMember name line true)
  exact names.trans (decoded.trans (observe_cast (high_named name line).symm (chosenMember name line true)))

private abbrev chosenMeaning := SignatureSurface.Binding.memberMeaning (chosenMember name line false) (chosenMember name line true)

private theorem meaning_exact : (meaning B).substitute (sampled name line) = chosenMeaning name line :=
  MemberIdentity.eq_of_endpoints (path_named name line)
    ((MemberIdentity.substitute_endpoint (meaning B) (sampled name line) false).trans (low_observed name line))
    ((MemberIdentity.substitute_endpoint (meaning B) (sampled name line) true).trans (high_observed name line))

private def completeLine : Map B (chosenMeaning name line).line.displayed.total where
  apply point := ⟨point, ⟨line.line point, line.lineAt point, fun side => by cases side <;> rfl⟩⟩
  natural point sub := Sigma.ext rfl (PathLine.Member.heq_value rfl (line.natural point sub))

private def compactProof : SectionAt (chosenMeaning name line).family :=
  ⟨.named ((completeLine name line).thenMap
    (SmallDisplayedPaths.decodeMap (chosenMeaning name line).ambient (chosenMeaning name line).line)), fun _ => rfl⟩

private def chosenProof : MemberAt (chosenMeaning name line).code :=
  cast (congrArg SectionAt (chosenMeaning name line).code_decodes.symm) (compactProof name line)

private def nativeProof : MemberAt ((sampled name line).thenMap (pathCode B).name) :=
  (MemberIdentity.substitute_code (meaning B) (sampled name line)) ▸ ((meaning_exact name line).symm ▸ chosenProof name line)

/-- Install arbitrary points with their full selected line in the actual four-declaration model. -/
def realizeCode : Realization B :=
  ⟨⟨universeGraphAt name, lowGraph name line, highGraph name line⟩, Field.ofMember (nativeProof name line)⟩

private theorem compact_back {first next : Fibrant.{u+1,u} B} (same : first = next) (value : SectionAt next) :
    cast (congrArg SectionAt same) (cast (congrArg SectionAt same.symm) value) = value := by
  cases same
  rfl

private theorem installed_member {G : Context.{u}} {code : Term G russellUniverse.{u}} {parameters : Map B G}
    {written : Map B russellUniverse.{u}} (same : written = parameters.thenMap code.name) (proof : MemberAt written) :
    (cast (congrArg MemberAt same.symm) (Field.ofMember (same ▸ proof : MemberAt (parameters.thenMap code.name))).member).term.name =
      proof.term.name := by
  cases same
  exact Field.member_ofMember_name (code := code) (parameter := parameters) proof

set_option maxHeartbeats 600000 in
private theorem proof_roundTrip (host : Host.{u}) (reflexive : host.identity.converts (pathDomain B).name (pathDomain B).name) :
    ((pathReading host B reflexive).proofAt (realizeCode name line).path).term.name =
      ((meaning_exact name line).symm ▸ chosenProof name line : MemberAt ((meaning B).substitute (sampled name line)).code).term.name := by
  let same := MemberIdentity.substitute_code (meaning B) (sampled name line)
  let expected : MemberAt ((meaning B).substitute (sampled name line)).code := (meaning_exact name line).symm ▸ chosenProof name line
  exact installed_member (code := pathCode B) (parameters := sampled name line) same expected

private theorem chosenProof_reads {d : Nat} (point : B.At d) :
    ((chosenMeaning name line).proofDecode.apply ((chosenProof name line).term.name.apply point)).2.value = line.line point := by
  let identity := chosenMeaning name line
  let proof := chosenProof name line
  have initial := identity.proof_decode_eq_member proof
  have restored := compact_back identity.code_decodes (compactProof name line)
  have actual : proof.term.name.thenMap identity.proofDecode = (compactProof name line).term.name.thenMap
      (SmallDisplayedPaths.encodeMap identity.ambient identity.line) :=
    initial.trans (congrArg (fun p : SectionAt identity.family => p.term.name.thenMap
      (SmallDisplayedPaths.encodeMap identity.ambient identity.line)) restored)
  exact (congrArg (fun map => (map.apply point).2.value) actual).trans
    (congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode (family := identity.ambient)
      ((completeLine name line).apply point).2))

private def proofModel (identity : MemberIdentity B) (proof : MemberAt identity.code) : Model B :=
  let selected := FibreLine.ofProof identity proof
  ⟨identity.ambient, ⟨selected.line.value, selected.over, selected.line.natural⟩⟩

private theorem relative_values_ext {S : Context.{u}} {over : Map S B}
    {first next : RelativeMapHomotopy (Map.identityMap B) over}
    (lines : ∀ {d} (point : B.At d), first.line point = next.line point) : first = next := by
  have same : @first.line = @next.line := funext fun _ => funext fun point => lines point
  cases first
  cases next
  cases same
  rfl

private theorem proofModel_names {identity : MemberIdentity B} {left right : MemberAt identity.code}
    (names : left.term.name = right.term.name) : proofModel identity left = proofModel identity right := by
  apply congrArg (Model.mk identity.ambient)
  apply relative_values_ext
  intro d point
  exact congrArg (fun map : Map B (Russell.decodeFibrant identity.code).family.total =>
    (identity.proofDecode.apply (map.apply point)).2.value) names

private theorem proofModel_retag {first last : MemberIdentity B} (same : first = last) (proof : MemberAt last.code) :
    proofModel first (same.symm ▸ proof) = proofModel last proof := by
  cases same
  rfl

private theorem proofModel_exact : proofModel (chosenMeaning name line) (chosenProof name line) = ⟨Russell.decodeFibrant name, line⟩ := by
  apply congrArg (Model.mk (Russell.decodeFibrant name))
  exact relative_values_ext (chosenProof_reads name line)

theorem realizeCode_model (host : Host.{u}) (reflexive : host.identity.converts (pathDomain B).name (pathDomain B).name) :
    (realizeCode name line).model host reflexive = ⟨Russell.decodeFibrant name, line⟩ :=
  (proofModel_names (proof_roundTrip name line host reflexive)).trans
    ((proofModel_retag (meaning_exact name line) (chosenProof name line)).trans (proofModel_exact name line))

end Literal

private def codedPath (chosen : Model B) :
    RelativeMapHomotopy (Map.identityMap B) (Russell.decodeFibrant chosen.family.classify).family.projection :=
  (Russell.decodeFibrant_classify chosen.family).symm ▸ chosen.path

/-- Any small fibrant family with a chosen relative member line is realized by the native declarations. -/
def realize (chosen : Model B) : Realization B := realizeCode chosen.family.classify (codedPath chosen)

private theorem path_back {first next : Fibrant.{u+1,u} B} (same : first = next)
    (chosen : RelativeMapHomotopy (Map.identityMap B) next.family.projection) :
    (⟨first, same.symm ▸ chosen⟩ : Model B) = ⟨next, chosen⟩ := by
  cases same
  rfl

theorem realize_model (chosen : Model B) (host : Host.{u})
    (reflexive : host.identity.converts (pathDomain B).name (pathDomain B).name) :
    (realize chosen).model host reflexive = chosen :=
  (realizeCode_model chosen.family.classify (codedPath chosen) host reflexive).trans
    (path_back (Russell.decodeFibrant_classify chosen.family) chosen.path)

theorem Realization.sampled_code (chosen : Realization B) : chosen.binders.upper.lift.thenMap (pathDomain B).name =
    SignatureKaposiKovacsLargeGuardedFields.universeName chosen.binders.codeGraph :=
  (congrArg (fun site => site.thenMap (highCode B).name) chosen.binders.upper.lift_over).trans
    ((congrArg (fun site => site.thenMap (lowCode B).name) chosen.binders.lower.lift_over).trans
      (SignatureNativeAlgebraFieldMaps.CodeEntry.fresh_name (scope := initial B) chosen.binders.codeGraph))

end Realization

section CoherentTrace

open SignatureKaposiKovacsSyntax (Host)
open SignatureKaposiKovacsLargeGuardedFields (universeName)
open SignatureNativeFieldCubes (Step readMap readMap_restrict)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureAlgebraMapCubes (At)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

variable {B : Context.{u}} {source target : Realization B} {sourceHost targetHost : Host.{u}} {rank : Nat}

abbrev sourceReads (host : Host.{u}) (B : Context.{u}) := host.identity.converts (pathDomain B).name (pathDomain B).name

def emptyAt (B : Context.{u}) (rank : Nat) :
    Environment (first := initial B) (next := initial B) (Map.identityMap B) (Map.identityMap B) (Map.identityMap B) rank := fun _ => none

abbrev Head (sourceHost targetHost : Host.{u}) (source target : Realization B) (rank : Nat) :=
  Step (first := initial B) (next := initial B) (sourceHost := sourceHost) (targetHost := targetHost)
    (emptyAt B rank) .typeUniverse source.binders.codeGraph target.binders.codeGraph

variable (head : Head sourceHost targetHost source target rank)

def universeCube : At (source := ⟨B, universeName source.binders.codeGraph⟩)
    (target := ⟨B, universeName target.binders.codeGraph⟩) (Map.identityMap B) rank := by
  cases head with
  | «universe» value => exact value

def pathAnchor : Anchor (first := beforePath B) (next := beforePath B) source.binders.upper.lift target.binders.upper.lift
    (Map.identityMap B) rank 2 :=
  ((Anchor.fresh source.binders.codeGraph target.binders.codeGraph (universeCube head)).weaken source.binders.lower target.binders.lower).weaken
    source.binders.upper target.binders.upper

def pathEnvironment := ((head.nextEnvironment.extend source.binders.lower target.binders.lower none).extend
  source.binders.upper target.binders.upper none)

theorem pathAnchor_selected : pathEnvironment head 2 = some (pathAnchor head) := by
  cases head
  rfl

variable {sourceOK : sourceReads sourceHost B} {targetOK : sourceReads targetHost B}

/-- Read the family map from the original universe reference at the member-identity annotation. -/
def readAnchor : NativeCube (source.model sourceHost sourceOK) (target.model targetHost targetOK) rank :=
  readMap (pathAnchor head) (domainRead sourceHost B) (domainRead targetHost B)

private def recode {a a' b b' : Map B russellUniverse.{u}} (left : a = a') (right : b = b')
    (cube : At (source := ⟨B,a⟩) (target := ⟨B,b⟩) (Map.identityMap B) rank) :
    At (source := ⟨B,a'⟩) (target := ⟨B,b'⟩) (Map.identityMap B) rank := left ▸ right ▸ cube

private theorem recode_back {a a' b b' : Map B russellUniverse.{u}} (left : a = a') (right : b = b')
    (cube : At (source := ⟨B,a⟩) (target := ⟨B,b⟩) (Map.identityMap B) rank) :
    recode left.symm right.symm (recode left right cube) = cube := by
  cases left
  cases right
  rfl

def writeHead (cube : NativeCube (source.model sourceHost sourceOK) (target.model targetHost targetOK) rank) :
    Head sourceHost targetHost source target rank := .universe (recode source.sampled_code target.sampled_code cube)

theorem read_writeHead (cube : NativeCube (source.model sourceHost sourceOK) (target.model targetHost targetOK) rank) :
    readAnchor (writeHead cube) (sourceOK := sourceOK) (targetOK := targetOK) = cube :=
  recode_back source.sampled_code target.sampled_code cube

theorem write_readHead : writeHead (readAnchor head (sourceOK := sourceOK) (targetOK := targetOK)) = head := by
  cases head with
  | «universe» value => exact congrArg Step.universe (recode_back source.sampled_code.symm target.sampled_code.symm value)

theorem readAnchor_restrict {degree : Nat} (sub : CubeSub rank degree) :
    readAnchor (head.restrict sub) (sourceOK := sourceOK) (targetOK := targetOK) = (readAnchor head).restrict sub := by
  cases head with
  | «universe» value =>
    exact (readMap_restrict (pathAnchor (.universe value : Head sourceHost targetHost source target rank))
      (domainRead sourceHost B) (domainRead targetHost B) sub).symm

set_option genSizeOf false in
/-- At the actual four checked fields, retain the native universe step and both strict point
    comparisons, and replace strict equality of the whole proof line by its fixed-wall square. -/
structure CoherentTrace (sourceHost targetHost : Host.{u}) (source target : Realization B)
    (sourceOK : sourceReads sourceHost B) (targetOK : sourceReads targetHost B) (rank : Nat) where
  first : Head sourceHost targetHost source target rank
  comparison : Cube (source.model sourceHost sourceOK) (target.model targetHost targetOK) rank
  anchored : readAnchor first (sourceOK := sourceOK) (targetOK := targetOK) = comparison.value

namespace CoherentTrace

variable (trace : CoherentTrace sourceHost targetHost source target sourceOK targetOK rank)

abbrev read := trace.comparison

def write (cube : Cube (source.model sourceHost sourceOK) (target.model targetHost targetOK) rank) :
    CoherentTrace sourceHost targetHost source target sourceOK targetOK rank :=
  ⟨writeHead cube.value, cube, read_writeHead cube.value⟩

private theorem ext {first next : CoherentTrace sourceHost targetHost source target sourceOK targetOK rank}
    (heads : first.first = next.first) (paths : first.comparison = next.comparison) : first = next := by
  cases first
  cases next
  cases heads
  cases paths
  rfl

theorem write_read : write trace.read = trace :=
  ext ((congrArg writeHead trace.anchored.symm).trans (write_readHead trace.first)) rfl

theorem read_write (cube : Cube (source.model sourceHost sourceOK) (target.model targetHost targetOK) rank) :
    (write cube).read = cube := rfl

def restrict {degree : Nat} (sub : CubeSub rank degree) : CoherentTrace sourceHost targetHost source target sourceOK targetOK degree :=
  ⟨trace.first.restrict sub, trace.comparison.restrict sub,
    (readAnchor_restrict trace.first sub).trans (congrArg (fun map => map.restrict sub) trace.anchored)⟩

private theorem read_injective : Function.Injective (read (sourceHost := sourceHost) (targetHost := targetHost)
    (source := source) (target := target) (sourceOK := sourceOK) (targetOK := targetOK) (rank := rank)) :=
  fun {first next} same => (write_read first).symm.trans ((congrArg write same).trans (write_read next))

def presheaf (sourceHost targetHost : Host.{u}) (source target : Realization B)
    (sourceOK : sourceReads sourceHost B) (targetOK : sourceReads targetHost B) : Presheaf.{u+2} where
  At := CoherentTrace sourceHost targetHost source target sourceOK targetOK
  restrict trace sub := trace.restrict sub
  identity value := read_injective value.read.restrict_id
  compose value one two := read_injective (value.read.restrict_compose one two)
  congruent := by
    intro d e value one two same
    exact read_injective (value.read.restrict_congruent same)

/-- The coherent checked-field comparisons are exactly the fixed-endpoint cubical maps. -/
def iso (sourceHost targetHost : Host.{u}) (source target : Realization B)
    (sourceOK : sourceReads sourceHost B) (targetOK : sourceReads targetHost B) :
    Iso (presheaf sourceHost targetHost source target sourceOK targetOK)
      (Cube.presheaf (source.model sourceHost sourceOK) (target.model targetHost targetOK)) where
  forward := ⟨read, fun _ _ => rfl⟩
  backward := ⟨write, fun _ _ => read_injective rfl⟩
  backward_forward := write_read
  forward_backward := read_write

end CoherentTrace

end CoherentTrace

end
end NatCubical.Glue.Sections.SignatureNativeMemberPathTraceMaps
