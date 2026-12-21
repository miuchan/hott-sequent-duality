import CubicalSignatureNativeAlgebraTelescope
import CubicalSignatureDecodedFieldCubes
import CubicalSignatureCodeIdentityMapCubes

namespace NatCubical.Glue.Sections.SignatureNativeCoherentConstructorCalls

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsScopedConstructorNames (lexicalSlot)
open SignatureKaposiKovacsTerminalSpines (Applied Cursor Spine Section installedCursor)
open SignatureNativeTelescopeTransport (ArgumentOver Arguments Decoded Leaf Transport leafForm nativeArguments
  nativeArguments_final nativeArguments_evaluate)
open SignatureKaposiKovacsLargeGuardedFields (Boundary Graph Satisfies)
open SignatureKaposiKovacsDecodedFields (Field FibreLine)
open SignatureNativeAlgebraTelescope (CheckedMemberIdentity)
open SignatureNativeAlgebraMaps (IdentityField)
open SignatureAlgebraMapCubes (Parameters forget time)

universe u v

noncomputable section

/-- The transported actual operand at each positive or external cut has the
    name selected by the target checker. The remaining cuts depend on those names. -/
inductive ArgumentCoherence (Ω : Context.{u}) :
    ∀ {A B : Context.{u}} {first : TypeForm A} {next : TypeForm B} {change : Map A B}
      {p : Map Ω A} {q : Map Ω B}, Transport first next change → Arguments Ω first p → Arguments Ω next q → Prop where
  | leaf {A B : Context.{u}} {first : TypeForm A} {next : TypeForm B} {change : Map A B}
      {p : Map Ω A} {q : Map Ω B} {l : Leaf first} {r : Leaf next} {pLeaf : Leaf first} {qLeaf : Leaf next}
      (parameters : p.thenMap change = q) :
      ArgumentCoherence Ω (.leaf (change := change) l r) (.leaf (parameter := p) pLeaf) (.leaf (parameter := q) qLeaf)
  | positive {A B : Context.{u}} {source : Term A russellUniverse.{u}} {target : Term B russellUniverse.{u}}
      {first : TypeForm (Decoded source).total} {next : TypeForm (Decoded target).total} {change : Map A B}
      {p : Map Ω A} {q : Map Ω B} {domain : FamilyMap (Decoded source).projection (Decoded target).projection change}
      {transport : Transport first next domain.value}
      {a : ArgumentOver (Decoded source).projection p} {b : ArgumentOver (Decoded target).projection q}
      {remaining : Arguments Ω first a.term.name} {nextRemaining : Arguments Ω next b.term.name}
      (head : a.term.name.thenMap domain.value = b.term.name)
      (tail : ArgumentCoherence Ω transport remaining nextRemaining) :
      ArgumentCoherence Ω (.positive domain transport) (.positive a remaining) (.positive b nextRemaining)
  | external {A B : Context.{u}} {source : Fibrant.{u+1,u} A} {target : Fibrant.{u+1,u} B}
      {first : TypeForm source.family.total} {next : TypeForm target.family.total} {change : Map A B}
      {p : Map Ω A} {q : Map Ω B} {domain : FamilyMap source.family.projection target.family.projection change}
      {transport : Transport first next domain.value}
      {a : ArgumentOver source.family.projection p} {b : ArgumentOver target.family.projection q}
      {remaining : Arguments Ω first a.term.name} {nextRemaining : Arguments Ω next b.term.name}
      (head : a.term.name.thenMap domain.value = b.term.name)
      (tail : ArgumentCoherence Ω transport remaining nextRemaining) :
      ArgumentCoherence Ω (.external domain transport) (.external a remaining) (.external b nextRemaining)

namespace ArgumentCoherence

variable {Ω Ξ A B : Context.{u}} {first : TypeForm A} {next : TypeForm B}
  {change : Map A B} {p : Map Ω A} {q : Map Ω B} {transport : Transport first next change}
  {source : Arguments Ω first p} {target : Arguments Ω next q}
  (matched : ArgumentCoherence Ω transport source target)

private theorem head_parameters {S T : Context.{u}} {s : Map S A} {t : Map T B}
    (domain : FamilyMap s t change) (a : ArgumentOver s p) (b : ArgumentOver t q)
    (exactName : a.term.name.thenMap domain.value = b.term.name) : p.thenMap change = q :=
  Map.equal_of_apply_eq fun point =>
    (congrArg change.apply (a.over point)).symm.trans ((domain.over (a.term.name.apply point)).symm.trans
      ((congrArg (fun name => t.apply (name.apply point)) exactName).trans (b.over point)))

include matched

theorem parameters : p.thenMap change = q := by
  cases matched with
  | leaf named => exact named
  | positive name _ => exact head_parameters _ _ _ name
  | external name _ => exact head_parameters _ _ _ name

/-- The terminal square follows from the structural argument comparison. -/
theorem final : source.finalParameter.thenMap transport.leafMap = target.finalParameter := by
  induction matched with
  | @leaf _ _ first next _ _ _ l r pLeaf qLeaf named =>
    cases l <;> cases r <;> cases pLeaf <;> cases qLeaf <;> exact named
  | positive _ _ induction | external _ _ induction => exact induction

theorem weaken (along : Map Ξ Ω) : ArgumentCoherence Ξ transport (source.weaken along) (target.weaken along) := by
  induction matched with
  | leaf named => exact .leaf (congrArg along.thenMap named)
  | positive name _ induction => exact .positive (congrArg along.thenMap name) induction
  | external name _ induction => exact .external (congrArg along.thenMap name) induction

end ArgumentCoherence

section CheckedCalls

variable {host : Host.{u}} {current frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}

/-- A saturated application backed by the actual checker, with its complete
    selected spine and original declared formation both retained. -/
structure CheckedCall (recipe : Recipe host frame written formed) where
  head : RawTerm
  cursor : Cursor host current formed head
  spine : Spine host recipe
  accepted : Applied host current spine cursor

namespace CheckedCall

variable {recipe : Recipe host frame written formed} (call : CheckedCall (current := current) recipe)

private theorem precompose_heq {A B E Ω : Context.{u}} {a : Map E A} {b : Map E B}
    (bases : A = B) (same : HEq a b) (sample : Map Ω E) : HEq (sample.thenMap a) (sample.thenMap b) := by
  cases bases
  cases same
  rfl

abbrev source : RawTerm := call.spine.apply call.head

theorem reads : RawTerm.elaborate host current call.source = some call.accepted.finish.sectionValue.value :=
  call.accepted.finish.read

theorem core_reads : (RawTerm.elaborate host current call.source).bind Value.eraseCore = some call.accepted.core :=
  call.accepted.core_reads

abbrev arguments {Ω : Context.{u}} (sample : Map Ω current.total) :
    Arguments Ω formed (sample.thenMap call.cursor.sectionValue.parameter) :=
  (nativeArguments call.accepted).weaken sample

abbrev resultAt {Ω : Context.{u}} (sample : Map Ω current.total) : Section Ω call.spine.terminal.formed :=
  call.accepted.finish.sectionValue.weaken sample

abbrev graphAt {Ω : Context.{u}} (sample : Map Ω current.total) :
    Graph call.spine.terminal.formed (call.resultAt sample).parameter :=
  Graph.ofSection (call.resultAt sample)

theorem final_sample {Ω : Context.{u}} (sample : Map Ω current.total) :
    HEq (call.arguments sample).finalParameter (call.resultAt sample).parameter := by
  rw [Arguments.final_weaken]
  exact precompose_heq (SignatureNativeTelescopeTransport.leafContext_spine call.spine) (nativeArguments_final call.accepted) sample

theorem resultCarrier {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}
    {recipe : Recipe host frame written formed} (spine : Spine host recipe) :
    (leafForm formed).formed.total = spine.terminal.formed.formed.total := by
  induction spine with
  | sort | member | identity => rfl
  | positive _ _ induction | external _ _ induction => exact induction

abbrev functionAt {Ω : Context.{u}} (sample : Map Ω current.total) :
    ArgumentOver formed.formed.projection (sample.thenMap call.cursor.sectionValue.parameter) :=
  (ArgumentOver.mk call.cursor.sectionValue.term call.cursor.sectionValue.over).weaken sample

/-- All sampled cuts compute the name of the original checker-selected result. -/
theorem evaluation_sample {Ω : Context.{u}} (sample : Map Ω current.total) :
    HEq ((call.arguments sample).evaluate (call.functionAt sample)).term.name (call.resultAt sample).term.name :=
  (heq_of_eq (Arguments.evaluate_weaken (nativeArguments call.accepted) ⟨call.cursor.sectionValue.term,
    call.cursor.sectionValue.over⟩ sample)).trans
      (precompose_heq (resultCarrier call.spine) (nativeArguments_evaluate call.accepted) sample)

/-- Choose an exact native terminal formation without changing the accepted name. -/
def terminalAs {Ω : Context.{u}} (sample : Map Ω current.total) {form : TypeForm call.spine.terminal.frame.total}
    (same : call.spine.terminal.formed = form) : Section Ω form :=
  same ▸ call.resultAt sample

private theorem section_name_cast {A Ω : Context.{u}} {first next : TypeForm A}
    (same : first = next) (sectionValue : Section Ω first) :
    HEq (show Section Ω next from same ▸ sectionValue).term.name sectionValue.term.name := by
  cases same
  rfl

private theorem section_parameter_cast {A Ω : Context.{u}} {first next : TypeForm A}
    (same : first = next) (sectionValue : Section Ω first) :
    (show Section Ω next from same ▸ sectionValue).parameter = sectionValue.parameter := by
  cases same
  rfl

theorem terminalAs_name {Ω : Context.{u}} (sample : Map Ω current.total) {form : TypeForm call.spine.terminal.frame.total}
    (same : call.spine.terminal.formed = form) :
    HEq (call.terminalAs sample same).term.name (call.resultAt sample).term.name :=
  section_name_cast same _

theorem terminalAs_parameter {Ω : Context.{u}} (sample : Map Ω current.total) {form : TypeForm call.spine.terminal.frame.total}
    (same : call.spine.terminal.formed = form) :
    (call.terminalAs sample same).parameter = (call.resultAt sample).parameter :=
  section_parameter_cast same _

/-- Boundaries belong to the graph of the actual evaluated native terminal. -/
structure GuardedProbe {Ω : Context.{u}} (sample : Map Ω current.total) (Index : Type v) where
  boundaries : Index → Boundary call.spine.terminal.formed (call.resultAt sample).parameter
  satisfied : Satisfies (call.graphAt sample) boundaries

namespace GuardedProbe

variable {Ω Ξ : Context.{u}} {sample : Map Ω current.total} {Index : Type v}
  (guard : call.GuardedProbe sample Index)

def weaken (along : Map Ξ Ω) : call.GuardedProbe (along.thenMap sample) Index :=
  ⟨fun index => (guard.boundaries index).pull along, guard.satisfied.pull along⟩

theorem admitted : SignatureKaposiKovacsLargeGuardedFields.choose (call.graphAt sample) guard.boundaries =
    some ⟨call.graphAt sample, rfl, guard.satisfied⟩ :=
  SignatureKaposiKovacsLargeGuardedFields.choose_replays _ _ guard.satisfied

end GuardedProbe

section DecodedResult

variable {code : Term call.spine.terminal.frame.total russellUniverse.{u}}
  (same : call.spine.terminal.formed = .decoded code)
  {Ω : Context.{u}} (sample : Map Ω current.total)

abbrev decodedAt : Field code (call.terminalAs sample same).parameter :=
  Graph.ofSection (call.terminalAs sample same)

theorem decodedAt_name : HEq (call.decodedAt same sample).value (call.resultAt sample).term.name :=
  call.terminalAs_name sample same

variable {annotation lower upper : RawTerm}
  (read : CheckedMemberIdentity host call.spine.terminal.frame annotation lower upper code)

/-- Decode the proof selected by the saturated call, then transport its
    whole native line to the probe. The endpoint terms are the original reads. -/
def memberLineAt : FibreLine read.domain (sample.thenMap (call.terminalAs (Map.identityMap current.total) same).parameter) :=
  (read.lineAt (call.decodedAt same (Map.identityMap current.total))).pull sample

theorem memberLineAt_endpoint (side : Bool) :
    ((call.memberLineAt same sample read).endpoint side).value =
      (call.resultAt sample).parameter.thenMap (if side then read.upper.term.name else read.lower.term.name) := by
  let original := call.terminalAs (Map.identityMap current.total) same
  let signed := if side then read.upper.term.name else read.lower.term.name
  calc
    _ = sample.thenMap (original.parameter.thenMap signed) :=
      congrArg sample.thenMap (read.lineAt_endpoint (call.decodedAt same (Map.identityMap current.total)) side)
    _ = (call.resultAt sample).parameter.thenMap signed :=
      congrArg (fun parameter => (sample.thenMap parameter).thenMap signed)
        (call.terminalAs_parameter (Map.identityMap current.total) same)

theorem memberLineAt_signed {d : Nat} (point : Ω.At d) (side : Bool) :
    (Decoded read.domain).total.restrict ((call.memberLineAt same sample read).line.value point) (CubeSub.close side) =
      ((call.resultAt sample).parameter.thenMap (if side then read.upper.term.name else read.lower.term.name)).apply point :=
  ((call.memberLineAt same sample read).line.end_at point side).trans
    (congrArg (fun name => name.apply point) (call.memberLineAt_endpoint same sample read side))

theorem memberLineAt_weaken {Ξ : Context.{u}} (along : Map Ξ Ω) :
    call.memberLineAt same (along.thenMap sample) read = (call.memberLineAt same sample read).pull along :=
  FibreLine.ext_cubes fun _ => rfl

end DecodedResult

section CodeResult

variable {lower upper : Term call.spine.terminal.frame.total russellUniverse.{u}}
  (same : call.spine.terminal.formed = .codeIdentity lower upper)
  {Ω : Context.{u}} (sample : Map Ω current.total)

/-- Read the whole code line from the actual saturated native value before
    substituting the probe. No independently selected path is involved. -/
def codeLineAt : NamedLine Ω russellUniverse.{u} :=
  ((call.terminalAs (Map.identityMap current.total) same).codeLine lower upper).substitute sample

theorem codeLineAt_endpoint (side : Bool) :
    (call.codeLineAt same sample).endpoint side =
      (call.resultAt sample).parameter.thenMap (if side then upper.name else lower.name) := by
  let signed := if side then upper.name else lower.name
  exact (congrArg sample.thenMap ((call.terminalAs (Map.identityMap current.total) same).codeLine_endpoint lower upper side)).trans
    (congrArg (fun parameter => (sample.thenMap parameter).thenMap signed)
      (call.terminalAs_parameter (Map.identityMap current.total) same))

theorem codeLineAt_signed {d : Nat} (point : Ω.At d) (side : Bool) :
    russellUniverse.{u}.restrict ((call.codeLineAt same sample).value point) (CubeSub.close side) =
      ((call.resultAt sample).parameter.thenMap (if side then upper.name else lower.name)).apply point :=
  ((call.codeLineAt same sample).end_at point side).trans
    (congrArg (fun name => name.apply point) (call.codeLineAt_endpoint same sample side))

abbrev codeIdentityAt : IdentityField.{u} := ⟨Ω, call.codeLineAt same sample⟩

theorem codeIdentityAt_weaken {Ξ : Context.{u}} (along : Map Ξ Ω) :
    call.codeIdentityAt same (along.thenMap sample) = (call.codeIdentityAt same sample).pull along :=
  rfl

end CodeResult

end CheckedCall

section Installed

variable {host : Host.{u}} {initial : Scope.{u}} {written : RawSignature}
  (fields : Fields host initial written) (position : Fin written.length)
  {recipe : Recipe host (fields.locate position).scope written[position.val] (fields.locate position).formation}
  (spine : Spine host recipe)

/-- The actual older lexical callable and its complete accepted application. -/
def installedCall (applied : Applied host fields.finish spine (installedCursor fields position)) :
    CheckedCall (current := fields.finish) recipe :=
  ⟨.variable (lexicalSlot position), installedCursor fields position, spine, applied⟩

theorem installedCall_exact {value : Value fields.finish.total}
    (checked : RawTerm.elaborate host fields.finish (spine.apply (.variable (lexicalSlot position))) = some value) :
    ∃ applied : Applied host fields.finish spine (installedCursor fields position),
      (installedCall fields position spine applied).accepted.finish.sectionValue.value = value ∧
      value.eraseCore = some (installedCall fields position spine applied).accepted.core :=
  SignatureKaposiKovacsTerminalSpines.installed_application fields position spine checked

end Installed
end CheckedCalls

section TerminalTransport

variable {sourceHost targetHost : Host.{u}} {current shifted first next : Scope.{u}}
  {written targetWritten : RawType} {firstForm : TypeForm first.total} {nextForm : TypeForm next.total}
  {firstRecipe : Recipe sourceHost first written firstForm} {nextRecipe : Recipe targetHost next targetWritten nextForm}
  (source : CheckedCall (current := current) firstRecipe) (target : CheckedCall (current := shifted) nextRecipe)
  {change : Map first.total next.total} (transport : Transport firstForm nextForm change)

private def carryMap {A B C D : Context.{u}} (source : A = C) (target : B = D) (map : Map A B) : Map C D :=
  source ▸ target ▸ map

/-- The map induced on the actual terminal declaration contexts of the
    two earlier checked callables. -/
def terminalMap : Map source.spine.terminal.frame.total target.spine.terminal.frame.total :=
  carryMap (SignatureNativeTelescopeTransport.leafContext_spine source.spine)
    (SignatureNativeTelescopeTransport.leafContext_spine target.spine) transport.leafMap

private theorem identityLeafMap {A : Context.{u}} (form : TypeForm A) :
    (Transport.id form).leafMap = Map.identityMap _ := by
  induction form with
  | universeType | decoded | codeIdentity => rfl
  | inductiveProduct _ _ induction | externalProduct _ _ induction => exact induction

private theorem carryIdentity {A B : Context.{u}} (same : A = B) :
    carryMap same same (Map.identityMap A) = Map.identityMap B := by
  cases same
  rfl

theorem terminalMap_id :
    terminalMap source source (Transport.id firstForm) = Map.identityMap source.spine.terminal.frame.total := by
  unfold terminalMap
  rw [identityLeafMap]
  exact carryIdentity (SignatureNativeTelescopeTransport.leafContext_spine source.spine)

private theorem mappedTerminal {Ω A B C D : Context.{u}} {a : Map Ω A} {b : Map Ω B}
    {c : Map Ω C} {d : Map Ω D} (source : A = C) (target : B = D) (map : Map A B)
    (first : HEq a c) (next : HEq b d) (agrees : a.thenMap map = b) : c.thenMap (carryMap source target map) = d := by
  cases source
  cases target
  cases first
  cases next
  exact agrees

theorem terminalMap_exact {Ω : Context.{u}} (sample : Map Ω current.total) (targetSample : Map Ω shifted.total)
    (args : ArgumentCoherence Ω transport (source.arguments sample) (target.arguments targetSample)) :
    (source.resultAt sample).parameter.thenMap (terminalMap source target transport) = (target.resultAt targetSample).parameter :=
  mappedTerminal _ _ transport.leafMap (source.final_sample sample) (target.final_sample targetSample) args.final

variable {X : Context.{u}} {rank : Nat}

/-- A varying family map between the actual saturated result formations.
    Its base is computed by transport through the mixed spine. -/
abbrev ResultCube (rank : Nat) := FamilyMap
  ((forget source.spine.terminal.formed.formed.total rank).thenMap source.spine.terminal.formed.formed.projection)
  target.spine.terminal.formed.formed.projection (terminalMap source target transport)

namespace ResultCube

variable {source target transport}

def restrict (cube : ResultCube source target transport rank) {degree : Nat} (sub : CubeSub rank degree) :
    ResultCube source target transport degree :=
  ⟨(time source.spine.terminal.formed.formed.total sub).thenMap cube.value,
    fun point => cube.over ((time source.spine.terminal.formed.formed.total sub).apply point)⟩

end ResultCube

variable (sample : Map (Parameters X rank) current.total) (targetSample : Map (Parameters X rank) shifted.total)
  (cube : ResultCube source target transport rank)

/-- A whole-result law compares the checker-selected saturated values
    on every generalized probe and uses the very same exterior cube. -/
def ResultPreserves : Prop := ∀ {d} (point : (Parameters X rank).At d),
  cube.value.apply ((source.graphAt sample).value.apply point, point.2) = (target.graphAt targetSample).value.apply point

theorem resultPreserves_restrict (agrees : ResultPreserves source target transport sample targetSample cube)
    {degree : Nat} (sub : CubeSub rank degree) :
    ResultPreserves source target transport ((time X sub).thenMap sample) ((time X sub).thenMap targetSample) (cube.restrict sub) :=
  fun point => agrees ((time X sub).apply point)

/-- A target guard compares with its chosen actual source guard at a
    mapped boundary context. Its expected result uses the same moving map. -/
structure GuardCoherence
    (original : Boundary source.spine.terminal.formed (source.resultAt sample).parameter)
    (selected : Boundary target.spine.terminal.formed (target.resultAt targetSample).parameter) where
  guardMap : Map selected.context original.context
  over : guardMap.thenMap original.along = selected.along
  expected : ∀ {d} (point : selected.context.At d),
    cube.value.apply (original.expected.value.apply (guardMap.apply point), (selected.along.apply point).2) =
      selected.expected.value.apply point

variable {source target transport sample targetSample cube} {FirstIndex NextIndex : Type v}
  (admitted : source.GuardedProbe sample FirstIndex)
  (selected : NextIndex → Boundary target.spine.terminal.formed (target.resultAt targetSample).parameter)
  (guardIndex : NextIndex → FirstIndex)
  (guards : ∀ index, GuardCoherence source target transport sample targetSample cube (admitted.boundaries (guardIndex index)) (selected index))
  (agrees : ResultPreserves source target transport sample targetSample cube)

/-- Transport the original certified restrictions to the actual native
    target result. Target guard validity is a conclusion. -/
def replayGuards : target.GuardedProbe targetSample NextIndex where
  boundaries := selected
  satisfied index := by
    let guard := guards index
    apply Map.equal_of_apply_eq
    intro d point
    have sameSite := congrArg (fun map => map.apply point) guard.over
    have sourceGuard := congrArg (fun map => map.apply (guard.guardMap.apply point)) (admitted.satisfied (guardIndex index))
    have read := (congrArg (source.graphAt sample).value.apply sameSite).symm.trans sourceGuard
    exact (agrees ((selected index).along.apply point)).symm.trans
      ((congrArg (fun value => cube.value.apply (value, ((selected index).along.apply point).2)) read).trans (guard.expected point))

include guards agrees in
theorem replayGuards_checked :
    (SignatureKaposiKovacsLargeGuardedFields.choose (target.graphAt targetSample) selected).isSome :=
  (SignatureKaposiKovacsLargeGuardedFields.choose_iff _ _).mpr (replayGuards admitted selected guardIndex guards agrees).satisfied

theorem replayGuards_replays :
    SignatureKaposiKovacsLargeGuardedFields.choose (target.graphAt targetSample) selected =
      some ⟨target.graphAt targetSample, rfl, (replayGuards admitted selected guardIndex guards agrees).satisfied⟩ :=
  (replayGuards admitted selected guardIndex guards agrees).admitted

end TerminalTransport

section HigherComparison

variable {sourceHost targetHost : Host.{u}} {current shifted first next : Scope.{u}}
  {written targetWritten : RawType} {firstForm : TypeForm first.total} {nextForm : TypeForm next.total}
  {firstRecipe : Recipe sourceHost first written firstForm} {nextRecipe : Recipe targetHost next targetWritten nextForm}
  (source : CheckedCall (current := current) firstRecipe) (target : CheckedCall (current := shifted) nextRecipe)
  {X Y : Context.{u}} (sample : Map X current.total) (targetSample : Map Y shifted.total)
  (along : Map X Y) {rank : Nat}

section Member

variable {firstCode : Term source.spine.terminal.frame.total russellUniverse.{u}}
  {nextCode : Term target.spine.terminal.frame.total russellUniverse.{u}}
  (firstType : source.spine.terminal.formed = .decoded firstCode) (nextType : target.spine.terminal.formed = .decoded nextCode)
  {annotation lower upper nextAnnotation nextLower nextUpper : RawTerm}
  (firstRead : CheckedMemberIdentity sourceHost source.spine.terminal.frame annotation lower upper firstCode)
  (nextRead : CheckedMemberIdentity targetHost target.spine.terminal.frame nextAnnotation nextLower nextUpper nextCode)
  {move : Map source.spine.terminal.frame.total target.spine.terminal.frame.total}
  (cube : SignatureDecodedFieldCubes.FieldMap (first := firstRead.domain) (next := nextRead.domain) move rank)

/-- The result law compares the actual decoded proof along its entire path. -/
abbrev MemberResultPreserves := SignatureDecodedFieldCubes.LinePreserves cube along
  (source.memberLineAt firstType sample firstRead) (target.memberLineAt nextType targetSample nextRead)

/-- Both signed restrictions of a preserved result are the original
    independently checked endpoint names, evaluated at the real final parameters. -/
theorem memberResult_signed
    (agrees : MemberResultPreserves source target sample targetSample along firstType nextType firstRead nextRead cube)
    {d : Nat} (point : (Parameters X rank).At d) (side : Bool) :
    cube.value.apply (((source.resultAt sample).parameter.thenMap
        (if side then firstRead.upper.term.name else firstRead.lower.term.name)).apply point.1, point.2) =
      ((target.resultAt targetSample).parameter.thenMap
        (if side then nextRead.upper.term.name else nextRead.lower.term.name)).apply (along.apply point.1) := by
  have endpoints := SignatureDecodedFieldCubes.LinePreserves.endpoint cube along agrees side point
  change cube.value.apply (((source.memberLineAt firstType sample firstRead).endpoint side).value.apply point.1, point.2) =
    ((target.memberLineAt nextType targetSample nextRead).endpoint side).value.apply (along.apply point.1) at endpoints
  rw [source.memberLineAt_endpoint, target.memberLineAt_endpoint] at endpoints
  exact endpoints

end Member

section Code

variable {a b : Term source.spine.terminal.frame.total russellUniverse.{u}}
  {c d : Term target.spine.terminal.frame.total russellUniverse.{u}}
  (firstType : source.spine.terminal.formed = .codeIdentity a b) (nextType : target.spine.terminal.formed = .codeIdentity c d)

/-- A result square uses the actual two selected code proofs and their
    induced transport maps. It keeps a separate coherence coordinate. -/
abbrev CodeResultCube (rank : Nat) := SignatureCodeIdentityMapCubes.Square
  (source := source.codeIdentityAt firstType sample) (target := target.codeIdentityAt nextType targetSample) along rank

theorem codeResult_face (cube : CodeResultCube source target sample targetSample along firstType nextType rank)
    {degree : Nat} (point : (Parameters ((source.codeIdentityAt firstType sample).endpoint false).family.family.total rank).At degree)
    (side : Bool) :
    (SignatureAlgebraMapCubes.restrict cube.path (CubeSub.close side : CubeSub (rank+1) rank)).value.apply point =
      if side then cube.upper.value.apply ((source.codeIdentityAt firstType sample).transport.forward.value.apply point.1, point.2)
      else (target.codeIdentityAt nextType targetSample).transport.forward.value.apply (cube.lower.value.apply point) := by
  cases side
  · exact congrArg (fun selected => selected.value.apply point) cube.atFalse
  · exact congrArg (fun selected => selected.value.apply point) cube.atTrue

end Code
end HigherComparison

end
end NatCubical.Glue.Sections.SignatureNativeCoherentConstructorCalls
