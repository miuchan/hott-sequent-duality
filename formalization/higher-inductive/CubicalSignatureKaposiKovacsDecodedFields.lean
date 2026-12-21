import CubicalSignatureKaposiKovacsLargeGuardedFields
import CubicalSignatureLexicalChartReindex
import CubicalSignatureMemberIdentityProofSubstitution

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDecodedFields

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureLargeApplication (weakenTerm)
open SignatureLexicalChartReindex (observeMember observe_lift)

universe u

noncomputable section

variable {A B C X Y Z : Context.{u}}

abbrev Decoded (code : Term A russellUniverse.{u}) := (Russell.decodeFibrant code.name).family

abbrev Field (code : Term A russellUniverse.{u}) (parameter : Map X A) := Graph (.decoded code) parameter

abbrev FibreMap (first : Term A russellUniverse.{u}) (next : Term B russellUniverse.{u}) (base : Map A B) :=
  FamilyMap (Decoded first).projection (Decoded next).projection base

section Members

variable {code : Term A russellUniverse.{u}} {parameter : Map X A} (field : Field code parameter)

theorem Field.atParameter {d : Nat} (point : X.At d) : (field.value.apply point).1 = parameter.apply point :=
  congrArg (fun map => map.apply point) field.over

/-- The ordinary decoded field names an actual member at the pulled code. -/
def Field.member : MemberAt (parameter.thenMap code.name) :=
  SignatureLexical.member parameter code.name field.value field.atParameter

def Field.ofMember (member : MemberAt (parameter.thenMap code.name)) : Field code parameter :=
  ⟨member.term.name.thenMap (SignatureLexical.decodedMap parameter code.name).value,
    Map.equal_of_apply_eq fun point =>
      ((SignatureLexical.decodedMap parameter code.name).over (member.term.name.apply point)).trans
        (congrArg parameter.apply (member.atParameter point))⟩

theorem Field.member_reads :
    field.member.term.name.thenMap (SignatureLexical.decodedMap parameter code.name).value = field.value :=
  Map.equal_of_apply_eq (SignatureLexical.member_reads parameter code.name field.value field.atParameter)

theorem Field.ofMember_member : Field.ofMember field.member = field :=
  Graph.ext field.member_reads

theorem Field.member_ofMember_name (member : MemberAt (parameter.thenMap code.name)) :
    (Field.ofMember (code := code) member).member.term.name = member.term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (SignatureLexical.decodedLift parameter code.name).ext
  · exact ((Field.ofMember (code := code) member).member.atParameter point).trans (member.atParameter point).symm
  · exact congrArg (fun name => name.apply point) (Field.ofMember (code := code) member).member_reads

theorem Field.member_injective : Function.Injective (Field.member (code := code) (parameter := parameter)) :=
  fun first next equal => first.ofMember_member.symm.trans
    ((congrArg Field.ofMember equal).trans next.ofMember_member)

theorem Field.ofSection_member (chosen : Section X (.decoded code)) :
    (Field.member (Graph.ofSection chosen : Field code chosen.parameter)).term.name =
      (SignatureLexical.member chosen.parameter code.name chosen.term.name chosen.over).term.name := rfl

theorem Field.member_chart :
    observeMember field.member = field.value.thenMap (Russell.decoded.reindexFamilyMap code.name).value :=
  observe_lift parameter code.name field.value field.atParameter

theorem Field.member_pull (along : Map Y X) :
    observeMember (Field.member (field.pull along)) = along.thenMap (observeMember field.member) := by
  exact ((Field.member_chart (field.pull along)).trans
    (congrArg along.thenMap field.member_chart.symm))

end Members

section Morphisms

variable {first : Term A russellUniverse.{u}} {next : Term B russellUniverse.{u}}
  {parameter : Map X A} {newParameter : Map Y B} (source : Field first parameter) (target : Field next newParameter)
  {base : Map A B} (fibre : FibreMap first next base)

def Field.push : Field next (parameter.thenMap base) :=
  ⟨source.value.thenMap fibre.value, Map.equal_of_apply_eq fun point =>
    (fibre.over _).trans (congrArg base.apply (congrArg (fun map => map.apply point) source.over))⟩

theorem Field.push_pull (along : Map Z X) :
    Field.push (source.pull along) fibre = (source.push fibre).pull along :=
  Graph.ext (Map.equal_of_apply_eq fun _ => rfl)

def Field.pushAlong (map : Map X Y) (square : parameter.thenMap base = map.thenMap newParameter) :
    Field next (map.thenMap newParameter) :=
  ⟨(source.push fibre).value, (source.push fibre).over.trans square⟩

/-- A general algebra map can change the parameter context and can
act by any natural map on the actual decoded fibres. -/
structure Arrow where
  parameterMap : Map X Y
  baseMap : Map A B
  fibreMap : FibreMap first next baseMap
  parameterSquare : parameter.thenMap baseMap = parameterMap.thenMap newParameter
  fieldSquare : source.value.thenMap fibreMap.value = parameterMap.thenMap target.value

theorem Arrow.preserves (arrow : Arrow source target) :
    source.pushAlong arrow.fibreMap arrow.parameterMap arrow.parameterSquare = target.pull arrow.parameterMap :=
  Graph.ext arrow.fieldSquare

theorem Arrow.member (arrow : Arrow source target) :
    (source.pushAlong arrow.fibreMap arrow.parameterMap arrow.parameterSquare).member =
      (Field.member (target.pull arrow.parameterMap)) :=
  congrArg Field.member arrow.preserves

theorem arrow_iff_member (map : Map X Y) (square : parameter.thenMap base = map.thenMap newParameter) :
    source.value.thenMap fibre.value = map.thenMap target.value ↔
      (source.pushAlong fibre map square).member = (Field.member (target.pull map)) := by
  constructor
  · intro agrees
    exact congrArg Field.member (Graph.ext agrees)
  · intro agrees
    exact congrArg Graph.value (Field.member_injective agrees)

def Arrow.id : Arrow source source :=
  ⟨Map.identityMap X, Map.identityMap A, FamilyMap.identityFamily (Decoded first).projection, rfl, rfl⟩

def Arrow.thenMap {last : Term C russellUniverse.{u}} {lastParameter : Map Z C}
    {endField : Field last lastParameter} (one : Arrow source target) (two : Arrow target endField) :
    Arrow source endField where
  parameterMap := one.parameterMap.thenMap two.parameterMap
  baseMap := one.baseMap.thenMap two.baseMap
  fibreMap := one.fibreMap.thenFamily two.fibreMap
  parameterSquare := Map.equal_of_apply_eq fun point =>
    (congrArg two.baseMap.apply (congrArg (fun map : Map X B => map.apply point) one.parameterSquare)).trans
      (congrArg (fun map : Map Y C => map.apply (one.parameterMap.apply point)) two.parameterSquare)
  fieldSquare := Map.equal_of_apply_eq fun point =>
    (congrArg two.fibreMap.value.apply (congrArg (fun map : Map X (Decoded next).total => map.apply point) one.fieldSquare)).trans
      (congrArg (fun map : Map Y (Decoded last).total => map.apply (one.parameterMap.apply point)) two.fieldSquare)

end Morphisms

section PullBases

variable {L R : Context.{u}} {leftOver : Map L A} {rightOver : Map R B} {base : Map A B}
  (projection : FamilyMap leftOver rightOver base) (lifts : projection.Lift)
  (parameter : Map X A) (old : Map X R) (over : old.thenMap rightOver = parameter.thenMap base)

/-- A section of a pulled family is the uniquely lifted pair of its
new parameter and its old value. -/
private def liftName : Map X L where
  apply point := lifts.lift (parameter.apply point) (old.apply point) (congrArg (fun map => map.apply point) over)
  natural point sub := by
    apply lifts.ext
    · exact ((leftOver.natural _ sub).symm.trans
        ((congrArg (fun value => A.restrict value sub) (lifts.lift_parameter _ _ _)).trans
          (parameter.natural point sub))).trans (lifts.lift_parameter _ _ _).symm
    · exact ((projection.value.natural _ sub).symm.trans
        ((congrArg (fun value => R.restrict value sub) (lifts.lift_value _ _ _)).trans
          (old.natural point sub))).trans (lifts.lift_value _ _ _).symm

private theorem liftName_over : (liftName projection lifts parameter old over).thenMap leftOver = parameter :=
  Map.equal_of_apply_eq fun _ => lifts.lift_parameter _ _ _

private theorem liftName_reads : (liftName projection lifts parameter old over).thenMap projection.value = old :=
  Map.equal_of_apply_eq fun _ => lifts.lift_value _ _ _

end PullBases

section BaseChange

variable {first : Term A russellUniverse.{u}} {next : Term B russellUniverse.{u}} (change : Map C A)

set_option hygiene false in
local notation "FirstProjection" => SignatureLexical.decodedMap change first.name
set_option hygiene false in
local notation "FirstLift" => SignatureLexical.decodedLift change first.name

variable (parameter : Map X C) (original : Field first (parameter.thenMap change))

/-- Pull the ordinary field back from the original ambient decoded
family to the new one at the actual substituted code. -/
def Field.pullBase : Field (weakenTerm change first) parameter :=
  ⟨liftName (FirstProjection) (FirstLift) parameter original.value original.over,
    liftName_over (FirstProjection) (FirstLift) parameter original.value original.over⟩

theorem Field.pullBase_reads :
    ((original.pullBase change parameter).value).thenMap (FirstProjection).value = original.value :=
  liftName_reads (FirstProjection) (FirstLift) parameter original.value original.over

theorem Field.pullBase_unique (other : Field (weakenTerm change first) parameter)
    (read : other.value.thenMap (FirstProjection).value = original.value) :
    other = original.pullBase change parameter := by
  apply Graph.ext
  apply Map.equal_of_apply_eq
  intro d point
  apply (FirstLift).ext
  · exact congrArg (fun map => map.apply point) (other.over.trans (original.pullBase change parameter).over.symm)
  · exact congrArg (fun map => map.apply point) (read.trans (Field.pullBase_reads change parameter original).symm)

theorem Field.pullBase_push :
    (original.pullBase change parameter).push (FirstProjection) = original :=
  Graph.ext (Field.pullBase_reads change parameter original)

theorem Field.push_pullBase (field : Field (weakenTerm change first) parameter) :
    (field.push (FirstProjection)).pullBase change parameter = field :=
  (Field.pullBase_unique change parameter (field.push (FirstProjection)) field rfl).symm

theorem Field.pullBase_parameter (along : Map Y X) :
    (Field.pullBase change (along.thenMap parameter) (original.pull along)) =
      (original.pullBase change parameter).pull along := by
  symm
  apply Field.pullBase_unique
  exact congrArg along.thenMap (Field.pullBase_reads change parameter original)

section Maps

variable {D : Context.{u}} (otherChange : Map D B) {base : Map A B} (fibre : FibreMap first next base)
  (newBase : Map C D) (square : change.thenMap base = newBase.thenMap otherChange)

set_option hygiene false in
local notation "NewFirst" => Decoded (weakenTerm change first)
set_option hygiene false in
local notation "SecondProjection" => SignatureLexical.decodedMap otherChange next.name
set_option hygiene false in
local notation "SecondLift" => SignatureLexical.decodedLift otherChange next.name

include square in
private theorem mapped_over :
    (((FirstProjection).value.thenMap fibre.value).thenMap (Decoded next).projection) =
      ((NewFirst).projection.thenMap newBase).thenMap otherChange := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (fibre.over ((FirstProjection).value.apply point)).trans
    ((congrArg base.apply ((FirstProjection).over point)).trans
      (congrArg (fun map : Map C B => map.apply ((NewFirst).projection.apply point)) square))

/-- An arbitrary map of decoded fibres has a canonical pullback
across the two actual ambient changes. -/
def pullFibre : FibreMap (weakenTerm change first) (weakenTerm otherChange next) newBase :=
  ⟨liftName (SecondProjection) (SecondLift) ((NewFirst).projection.thenMap newBase)
    ((FirstProjection).value.thenMap fibre.value) (mapped_over change otherChange fibre newBase square),
    fun point => congrArg (fun map => map.apply point)
      (liftName_over (SecondProjection) (SecondLift) _ _ (mapped_over change otherChange fibre newBase square))⟩

theorem pullFibre_reads :
    (pullFibre change otherChange fibre newBase square).value.thenMap (SecondProjection).value =
      (FirstProjection).value.thenMap fibre.value :=
  liftName_reads (SecondProjection) (SecondLift) _ _ (mapped_over change otherChange fibre newBase square)

/-- Name the old pushforward over the comparison square's literal
parameter, so that it can be pulled into the new target family. -/
def Field.pushForBase : Field next ((parameter.thenMap newBase).thenMap otherChange) :=
  ⟨original.value.thenMap fibre.value, (original.push fibre).over.trans (congrArg parameter.thenMap square)⟩

/-- Pushing the reindexed field on the new fibres agrees strictly with
pushing first and pulling the resulting field across the square. -/
theorem Field.pullFibre_push :
    (Field.pullBase change parameter original).push (pullFibre change otherChange fibre newBase square) =
      Field.pullBase otherChange (parameter.thenMap newBase)
        (Field.pushForBase change parameter original otherChange fibre newBase square) := by
  apply Field.pullBase_unique
  exact (congrArg ((Field.pullBase change parameter original).value.thenMap)
    (pullFibre_reads change otherChange fibre newBase square)).trans
      (congrArg (fun map => map.thenMap fibre.value) (Field.pullBase_reads change parameter original))

end Maps
end BaseChange

section Identities

variable {code : Term A russellUniverse.{u}} {parameter : Map X A}

/-- A genuine whole line in the decoded family, vertically over the
actual parameter. Its endpoints are ordinary decoded fields. -/
structure FibreLine (code : Term A russellUniverse.{u}) (parameter : Map X A) where
  line : NamedLine X (Decoded code).total
  over : ∀ {d} (point : X.At d), (line.value point).1 = A.restrict (parameter.apply point) CubeSub.weaken

namespace FibreLine

variable (chosen : FibreLine code parameter)

theorem ext {first next : FibreLine code parameter} (same : first.line = next.line) : first = next := by
  cases first
  cases next
  cases same
  rfl

private theorem named_ext {first next : NamedLine X (Decoded code).total}
    (same : ∀ {d}, (point : X.At d) → first.value point = next.value point) :
    first = next := by
  have value : @first.value = @next.value := funext fun _ => funext same
  have endpoints : first.endpoint = next.endpoint := funext fun side => Map.equal_of_apply_eq fun point =>
    (first.end_at point side).symm.trans
      ((congrArg (fun cube => (Decoded code).total.restrict cube (CubeSub.close side)) (same point)).trans
        (next.end_at point side))
  cases first
  cases next
  cases value
  cases endpoints
  rfl

theorem ext_cubes {first next : FibreLine code parameter}
    (same : ∀ {d}, (point : X.At d) → first.line.value point = next.line.value point) :
    first = next :=
  ext (named_ext same)

def endpoint (side : Bool) : Field code parameter :=
  ⟨chosen.line.endpoint side, Map.equal_of_apply_eq fun point =>
    (congrArg (fun value => value.1) (chosen.line.end_at point side).symm).trans
      ((congrArg (fun value => A.restrict value (CubeSub.close side)) (chosen.over point)).trans
        (restrict_weaken_close A (parameter.apply point) side))⟩

def identity : MemberIdentity X :=
  SignatureLexical.identity parameter code.name chosen.line chosen.over

abbrev compact : SignatureSurface.SectionAt chosen.identity.family :=
  SignatureLexical.proof parameter code.name chosen.line chosen.over

/-- Interpret the line in the actual small native identity code. -/
def proof : MemberAt chosen.identity.code :=
  cast (congrArg SignatureSurface.SectionAt chosen.identity.code_decodes.symm) chosen.compact

theorem endpoints_named (side : Bool) :
    (if side then chosen.identity.next else chosen.identity.first) = (Field.member (chosen.endpoint side)).term.name := by
  cases side <;> rfl

theorem encoded_value {d : Nat} (point : X.At d) :
    ((SmallDisplayedPaths.encodeMap chosen.identity.ambient chosen.identity.line).apply
      (chosen.compact.term.name.apply point)).2.value =
      SignatureLexical.path parameter code.name chosen.line chosen.over point :=
  congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode
    (family := chosen.identity.ambient) (line := chosen.identity.line) _)

/-- Encoding the actual compact member and projecting it back to the
original decoder recovers every complete path cube. -/
theorem encoded_reads {d : Nat} (point : X.At d) :
    (SignatureLexical.decodedMap parameter code.name).value.apply
      ((SmallDisplayedPaths.encodeMap chosen.identity.ambient chosen.identity.line).apply
        (chosen.compact.term.name.apply point)).2.value = chosen.line.value point :=
  (congrArg (SignatureLexical.decodedMap parameter code.name).value.apply (chosen.encoded_value point)).trans
    (SignatureLexical.path_reads parameter code.name chosen.line chosen.over point)

/-- The original decoder sees the actual named native identity proof
as the complete vertical cube of this field. -/
theorem proof_reads {d : Nat} (point : X.At d) :
    (SignatureLexical.decodedMap parameter code.name).value.apply
      (chosen.identity.proofDecode.apply (chosen.proof.term.name.apply point)).2.value = chosen.line.value point := by
  have names := chosen.identity.proof_decode_eq_member chosen.proof
  have same : cast (congrArg SignatureSurface.SectionAt chosen.identity.code_decodes) chosen.proof = chosen.compact := by
    have cancel {F G : Fibrant.{u+1,u} X} (equal : F = G) (proof : SignatureSurface.SectionAt G) :
        cast (congrArg SignatureSurface.SectionAt equal)
          (cast (congrArg SignatureSurface.SectionAt equal.symm) proof) = proof := by
      cases equal
      rfl
    exact cancel chosen.identity.code_decodes chosen.compact
  have encoded : chosen.proof.term.name.thenMap chosen.identity.proofDecode =
      chosen.compact.term.name.thenMap (SmallDisplayedPaths.encodeMap chosen.identity.ambient chosen.identity.line) :=
    names.trans (congrArg (fun member : SignatureSurface.SectionAt chosen.identity.family =>
      member.term.name.thenMap (SmallDisplayedPaths.encodeMap chosen.identity.ambient chosen.identity.line)) same)
  exact (congrArg (fun map : Map X chosen.identity.line.displayed.total =>
    (SignatureLexical.decodedMap parameter code.name).value.apply (map.apply point).2.value) encoded).trans
      (chosen.encoded_reads point)

theorem encoded_signed {d : Nat} (point : X.At d) (side : Bool) :
    (Decoded code).total.restrict
      ((SignatureLexical.decodedMap parameter code.name).value.apply
        ((SmallDisplayedPaths.encodeMap chosen.identity.ambient chosen.identity.line).apply
          (chosen.compact.term.name.apply point)).2.value) (CubeSub.close side) =
      (chosen.endpoint side).value.apply point :=
  (congrArg (fun cube => (Decoded code).total.restrict cube (CubeSub.close side)) (chosen.encoded_reads point)).trans
    (chosen.line.end_at point side)

def pull (along : Map Y X) : FibreLine code (along.thenMap parameter) :=
  ⟨chosen.line.substitute along, fun point => chosen.over (along.apply point)⟩

theorem endpoint_pull (along : Map Y X) (side : Bool) :
    (chosen.pull along).endpoint side = (chosen.endpoint side).pull along :=
  Graph.ext rfl

variable {newCode : Term B russellUniverse.{u}} {base : Map A B} (fibre : FibreMap code newCode base)

def push : FibreLine newCode (parameter.thenMap base) :=
  ⟨chosen.line.map fibre.value, fun point =>
    (fibre.over _).trans ((congrArg base.apply (chosen.over point)).trans
      (base.natural (parameter.apply point) CubeSub.weaken).symm)⟩

theorem endpoint_push (side : Bool) :
    (chosen.push fibre).endpoint side = Field.push (chosen.endpoint side) fibre :=
  Graph.ext rfl

theorem push_pull (along : Map Y X) :
    (chosen.pull along).push fibre = (chosen.push fibre).pull along :=
  ext (NamedLine.map_substitute chosen.line fibre.value along).symm

/-- Every signed endpoint of the image identity is the image of its
actual original endpoint. -/
theorem pushed_signed {d : Nat} (point : X.At d) (side : Bool) :
    (Decoded newCode).total.restrict ((chosen.push fibre).line.value point) (CubeSub.close side) =
      fibre.value.apply ((chosen.endpoint side).value.apply point) :=
  (chosen.push fibre).line.end_at point side

/-- Decode an independently available native member identity. Both
signed fields are those already named by that identity. -/
def ofProof (identity : MemberIdentity X) (named : MemberAt identity.code) :
    FibreLine (.named identity.type) (Map.identityMap X) := by
  let read := named.term.name.thenMap identity.proofDecode
  have atPoint {d : Nat} (point : X.At d) : (read.apply point).1 = point :=
    (identity.proof_decode_parameter (named.term.name.apply point)).trans (named.atParameter point)
  refine ⟨⟨fun point => (read.apply point).2.value, ?_, identity.line.endpoint, ?_⟩, ?_⟩
  · intro d e point sub
    exact congrArg (fun cube : identity.line.displayed.total.At e => cube.2.value) (read.natural point sub)
  · intro d point side
    exact ((read.apply point).2.endpoint side).trans (congrArg (identity.line.endpoint side).apply (atPoint point))
  · intro d point
    exact ((read.apply point).2.atLine).trans (congrArg (fun p => X.restrict p CubeSub.weaken) (atPoint point))

theorem ofProof_value (identity : MemberIdentity X) (named : MemberAt identity.code) {d : Nat} (point : X.At d) :
    (ofProof identity named).line.value point =
      (identity.proofDecode.apply (named.term.name.apply point)).2.value := rfl

theorem ofProof_endpoint (identity : MemberIdentity X) (named : MemberAt identity.code) (side : Bool) :
    ((ofProof identity named).endpoint side).value = if side then identity.next else identity.first := by
  cases side <;> rfl

def pushAlong {targetParameter : Map Y B} (map : Map X Y)
    (square : parameter.thenMap base = map.thenMap targetParameter) : FibreLine newCode (map.thenMap targetParameter) :=
  ⟨(chosen.push fibre).line, fun point =>
    ((chosen.push fibre).over point).trans
      (congrArg (fun map : Map X B => B.restrict (map.apply point) CubeSub.weaken) square)⟩

end FibreLine
/-- Compare the actual decoded identities by a square on the complete
path cubes. The signed endpoint squares then follow by restriction. -/
structure LineArrow {first : Term A russellUniverse.{u}} {next : Term B russellUniverse.{u}}
    {parameter : Map X A} {newParameter : Map Y B}
    (source : FibreLine first parameter) (target : FibreLine next newParameter) where
  parameterMap : Map X Y
  baseMap : Map A B
  fibreMap : FibreMap first next baseMap
  parameterSquare : parameter.thenMap baseMap = parameterMap.thenMap newParameter
  lineSquare : ∀ {d} (point : X.At d),
    fibreMap.value.apply (source.line.value point) = target.line.value (parameterMap.apply point)

namespace LineArrow

variable {first : Term A russellUniverse.{u}} {next : Term B russellUniverse.{u}}
  {parameter : Map X A} {newParameter : Map Y B}
  {source : FibreLine first parameter} {target : FibreLine next newParameter} (arrow : LineArrow source target)

theorem preserves :
    source.pushAlong arrow.fibreMap arrow.parameterMap arrow.parameterSquare = target.pull arrow.parameterMap :=
  FibreLine.ext_cubes arrow.lineSquare

def endpoint (side : Bool) : Arrow (source.endpoint side) (target.endpoint side) where
  parameterMap := arrow.parameterMap
  baseMap := arrow.baseMap
  fibreMap := arrow.fibreMap
  parameterSquare := arrow.parameterSquare
  fieldSquare := Map.equal_of_apply_eq fun point =>
    (congrArg arrow.fibreMap.value.apply (source.line.end_at point side).symm).trans
      (((arrow.fibreMap.value.natural (source.line.value point) (CubeSub.close side)).symm.trans
        (congrArg (fun cube => (Decoded next).total.restrict cube (CubeSub.close side)) (arrow.lineSquare point))).trans
          (target.line.end_at (arrow.parameterMap.apply point) side))

theorem proof_commutes {d : Nat} (point : X.At d) :
    arrow.fibreMap.value.apply ((SignatureLexical.decodedMap parameter first.name).value.apply
      (source.identity.proofDecode.apply (source.proof.term.name.apply point)).2.value) =
    (SignatureLexical.decodedMap newParameter next.name).value.apply
      (target.identity.proofDecode.apply (target.proof.term.name.apply (arrow.parameterMap.apply point))).2.value :=
  (congrArg arrow.fibreMap.value.apply (source.proof_reads point)).trans
    ((arrow.lineSquare point).trans (target.proof_reads (arrow.parameterMap.apply point)).symm)

end LineArrow

end Identities

section IdentityBaseChange

variable {code : Term A russellUniverse.{u}} (change : Map C A) (parameter : Map X C)
  (original : FibreLine code (parameter.thenMap change))

set_option hygiene false in
local notation "Projection" => SignatureLexical.decodedMap change code.name
set_option hygiene false in
local notation "Lift" => SignatureLexical.decodedLift change code.name
set_option hygiene false in
local notation "New" => Decoded (weakenTerm change code)

private def pulledCube {d : Nat} (point : X.At d) : (New).total.At (d+1) :=
  (Lift).lift (C.restrict (parameter.apply point) CubeSub.weaken) (original.line.value point)
    ((original.over point).trans (change.natural (parameter.apply point) CubeSub.weaken))

private theorem pulledCube_over {d : Nat} (point : X.At d) :
    (pulledCube change parameter original point).1 = C.restrict (parameter.apply point) CubeSub.weaken :=
  (Lift).lift_parameter _ _ _

private theorem pulledCube_reads {d : Nat} (point : X.At d) :
    (Projection).value.apply (pulledCube change parameter original point) = original.line.value point :=
  (Lift).lift_value _ _ _

/-- Pull the full signed identity back to the new ambient decoded
family. Both old endpoint graphs are independently pulled by the same
Cartesian family projection. -/
def FibreLine.pullBase : FibreLine (weakenTerm change code) parameter where
  line := {
    value := pulledCube change parameter original
    natural := by
      intro d e point sub
      apply (Lift).ext
      · exact (((New).projection.natural _ sub.lift).symm.trans
          ((congrArg (fun value => C.restrict value sub.lift) (pulledCube_over change parameter original point)).trans
            ((restrict_weaken_lift C (parameter.apply point) sub).trans
              (congrArg (fun value => C.restrict value CubeSub.weaken) (parameter.natural point sub))))).trans
                (pulledCube_over change parameter original (X.restrict point sub)).symm
      · exact (((Projection).value.natural _ sub.lift).symm.trans
          ((congrArg (fun value => (Decoded code).total.restrict value sub.lift)
            (pulledCube_reads change parameter original point)).trans (original.line.natural point sub))).trans
              (pulledCube_reads change parameter original (X.restrict point sub)).symm
    endpoint := fun side => ((original.endpoint side).pullBase change parameter).value
    end_at := by
      intro d point side
      apply (Lift).ext
      · exact (((New).projection.natural _ (CubeSub.close side)).symm.trans
          ((congrArg (fun value => C.restrict value (CubeSub.close side)) (pulledCube_over change parameter original point)).trans
            (restrict_weaken_close C (parameter.apply point) side))).trans
              (Field.atParameter ((original.endpoint side).pullBase change parameter) point).symm
      · exact (((Projection).value.natural _ (CubeSub.close side)).symm.trans
          ((congrArg (fun value => (Decoded code).total.restrict value (CubeSub.close side))
            (pulledCube_reads change parameter original point)).trans (original.line.end_at point side))).trans
              (congrArg (fun map => map.apply point)
                (Field.pullBase_reads change parameter (original.endpoint side))).symm }
  over := pulledCube_over change parameter original

theorem FibreLine.pullBase_reads {d : Nat} (point : X.At d) :
    (Projection).value.apply ((original.pullBase change parameter).line.value point) = original.line.value point :=
  pulledCube_reads change parameter original point

theorem FibreLine.pullBase_endpoint (side : Bool) :
    (original.pullBase change parameter).endpoint side = (original.endpoint side).pullBase change parameter :=
  Graph.ext rfl

theorem FibreLine.pullBase_unique (other : FibreLine (weakenTerm change code) parameter)
    (reads : ∀ {d}, (point : X.At d) → (Projection).value.apply (other.line.value point) = original.line.value point) :
    other = original.pullBase change parameter := by
  apply FibreLine.ext_cubes
  intro d point
  apply (Lift).ext
  · exact (other.over point).trans ((original.pullBase change parameter).over point).symm
  · exact (reads point).trans (FibreLine.pullBase_reads change parameter original point).symm

theorem FibreLine.pullBase_push :
    (original.pullBase change parameter).push (Projection) = original :=
  FibreLine.ext_cubes (FibreLine.pullBase_reads change parameter original)

theorem FibreLine.push_pullBase (localLine : FibreLine (weakenTerm change code) parameter) :
    (localLine.push (Projection)).pullBase change parameter = localLine :=
  (FibreLine.pullBase_unique change parameter (localLine.push (Projection)) localLine (fun _ => rfl)).symm

theorem FibreLine.pullBase_parameter (along : Map Y X) :
    (original.pull along).pullBase change (along.thenMap parameter) = (original.pullBase change parameter).pull along := by
  symm
  exact FibreLine.pullBase_unique change (along.thenMap parameter) (original.pull along) _
    (fun point => FibreLine.pullBase_reads change parameter original (along.apply point))

section Mapped

variable {D : Context.{u}} {newCode : Term B russellUniverse.{u}} (otherChange : Map D B)
  {base : Map A B} (fibre : FibreMap code newCode base)
  (newBase : Map C D) (square : change.thenMap base = newBase.thenMap otherChange)

include square in
/-- The Cartesian pullback of a fibre map commutes with reindexing the
entire identity section and both endpoint graphs. -/
theorem FibreLine.pullFibre_push :
    (original.pullBase change parameter).push (pullFibre change otherChange fibre newBase square) =
      (original.pushAlong fibre (targetParameter := (parameter.thenMap newBase).thenMap otherChange)
        (Map.identityMap X) (congrArg parameter.thenMap square)).pullBase
        otherChange (parameter.thenMap newBase) := by
  apply FibreLine.pullBase_unique
  intro d point
  have mapped := congrArg (fun map => map.apply ((original.pullBase change parameter).line.value point))
    (pullFibre_reads change otherChange fibre newBase square)
  exact mapped.trans (congrArg fibre.value.apply (FibreLine.pullBase_reads change parameter original point))

end Mapped

end IdentityBaseChange

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDecodedFields
