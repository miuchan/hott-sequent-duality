import CubicalSignatureNativeCoherentProductComposition

namespace NatCubical.Glue.Sections.SignatureNativeCoherentExternalProduct

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeTelescopeTransport (ArgumentOver cut cut_weaken)
open SignatureAlgebraMapCubes (Parameters forget time)
open SignatureDecodedFieldCubes (keepTime)
open SignatureNativeCoherentProduct (probe)
open SignatureNativeCoherentProductComposition (carryTime carryFamily)
open SignatureKaposiKovacsDisplayedExternal (liftMap)

universe u

noncomputable section

section Sections

variable {A X Ω : Context.{u}} {domain : Fibrant.{u+1,u} A}
  {body : TypeForm domain.family.total} {parameter : Map X A}
  (sectionValue : Graph (.externalProduct domain body) parameter)

/-- Sample the actual external binder at the model's parameter map. -/
abbrev Sample (domain : Fibrant.{u+1,u} A) (parameter : Map X A) := (domain.reindex parameter).family

abbrev nativeArgument (domain : Fibrant.{u+1,u} A) (parameter : Map X A) := domain.family.reindexFamilyMap parameter

private def functionTerm : ArgumentOver (TypeForm.externalProduct domain body).formed.projection parameter :=
  ⟨.named sectionValue.value, fun point => congrArg (fun map => map.apply point) sectionValue.over⟩

private def openingArgument : ArgumentOver domain.family.projection ((Sample domain parameter).projection.thenMap parameter) :=
  ⟨.named (nativeArgument domain parameter).value, (nativeArgument domain parameter).over⟩

/-- Open the chosen function by the literal native cut at the generic sampled argument. -/
def opening : Graph body (nativeArgument domain parameter).value :=
  let result := cut body.formed ((functionTerm sectionValue).weaken (Sample domain parameter).projection)
    (openingArgument (domain := domain))
  ⟨result.term.name, Map.equal_of_apply_eq result.over⟩

/-- The body can be decoded or large. Its result is sampled by the same strict pullback. -/
def Result (domain : Fibrant.{u+1,u} A) (body : TypeForm domain.family.total) (parameter : Map X A) : Context.{u} :=
  body.formed.projection.pullback (nativeArgument domain parameter).value

def resultProjection (domain : Fibrant.{u+1,u} A) (body : TypeForm domain.family.total) (parameter : Map X A) :
    Map (Result domain body parameter) (Sample domain parameter).total :=
  body.formed.projection.pullbackProjection (nativeArgument domain parameter).value

def resultForget (domain : Fibrant.{u+1,u} A) (body : TypeForm domain.family.total) (parameter : Map X A) :
    Map (Result domain body parameter) body.formed.total :=
  body.formed.projection.pullbackForget (nativeArgument domain parameter).value

def opened : Map (Sample domain parameter).total (Result domain body parameter) :=
  liftMap (body.formed.projection.pullbackLift (nativeArgument domain parameter).value)
    (Map.identityMap _) (opening sectionValue).value
    (fun point => congrArg (fun map => map.apply point) (opening sectionValue).over)

theorem opened_over : (opened sectionValue).thenMap (resultProjection domain body parameter) = Map.identityMap _ := rfl

theorem opened_reads : (opened sectionValue).thenMap (resultForget domain body parameter) = (opening sectionValue).value := rfl

def atArgument (argument : Map Ω (Sample domain parameter).total) :
    Graph body (argument.thenMap (nativeArgument domain parameter).value) :=
  let generic := openingArgument (domain := domain) (parameter := parameter)
  let result := cut body.formed (((functionTerm sectionValue).weaken (Sample domain parameter).projection).weaken argument)
    (generic.weaken argument)
  ⟨result.term.name, Map.equal_of_apply_eq result.over⟩

theorem atArgument_opening (argument : Map Ω (Sample domain parameter).total) :
    (atArgument sectionValue argument).value = argument.thenMap (opening sectionValue).value :=
  cut_weaken body.formed ((functionTerm sectionValue).weaken (Sample domain parameter).projection)
    (openingArgument (domain := domain)) argument

end Sections

section SampleMaps

variable {A B X Y : Context.{u}} {first : Fibrant.{u+1,u} A} {next : Fibrant.{u+1,u} B}
  {p : Map X A} {q : Map Y B} {change : Map X Y} {base : Map A B}
  (move : FamilyMap first.family.projection next.family.projection base)
  (square : change.thenMap q = p.thenMap base)

include square in
private theorem sample_over {d : Nat} (point : (Sample first p).total.At d) :
    next.family.projection.apply (move.value.apply ((nativeArgument first p).value.apply point)) =
      q.apply (change.apply ((Sample first p).projection.apply point)) :=
  (move.over ((nativeArgument first p).value.apply point)).trans
    ((congrArg base.apply ((nativeArgument first p).over point)).trans
      (congrArg (fun map => map.apply ((Sample first p).projection.apply point)) square.symm))

/-- Transport an actual external domain along a commuting sampled base square. -/
def sampleMap : FamilyMap (Sample first p).projection (Sample next q).projection change :=
  let lifted := next.family.reindexLift q
  ⟨liftMap lifted ((Sample first p).projection.thenMap change) ((nativeArgument first p).value.thenMap move.value)
      (sample_over move square), fun point => lifted.lift_parameter _ _ (sample_over move square point)⟩

theorem sampleMap_reads : (sampleMap move square).value.thenMap (nativeArgument next q).value =
    (nativeArgument first p).value.thenMap move.value :=
  Map.equal_of_apply_eq fun point => (next.family.reindexLift q).lift_value _ _ (sample_over move square point)

variable {C Z : Context.{u}} {last : Fibrant.{u+1,u} C} {r : Map Z C} {after : Map Y Z} {nextBase : Map B C}
  (following : FamilyMap next.family.projection last.family.projection nextBase)
  (nextSquare : after.thenMap r = q.thenMap nextBase)

include square nextSquare in
theorem sampleSquare_then : (change.thenMap after).thenMap r = p.thenMap (base.thenMap nextBase) :=
  (congrArg change.thenMap nextSquare).trans (congrArg (fun name => name.thenMap nextBase) square)

theorem sampleMap_then :
    (sampleMap move square).thenFamily (sampleMap following nextSquare) =
      sampleMap (move.thenFamily following) (sampleSquare_then square nextSquare) := by
  let firstMap := sampleMap move square
  let secondMap := sampleMap following nextSquare
  let joined := sampleMap (move.thenFamily following) (sampleSquare_then square nextSquare)
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply (last.family.reindexLift r).ext
  · exact ((firstMap.thenFamily secondMap).over point).trans (joined.over point).symm
  · have firstName := congrArg (fun map => map.apply point) (sampleMap_reads move square)
    have nextName := congrArg (fun map => map.apply (firstMap.value.apply point)) (sampleMap_reads following nextSquare)
    have joinedName := congrArg (fun map => map.apply point)
      (sampleMap_reads (move.thenFamily following) (sampleSquare_then square nextSquare))
    exact nextName.trans ((congrArg following.value.apply firstName).trans joinedName.symm)

end SampleMaps

section Cubes

variable {A B C X Y Z Ω : Context.{u}} {rank : Nat}
  {first : Fibrant.{u+1,u} A} {next : Fibrant.{u+1,u} B} {last : Fibrant.{u+1,u} C}
  {firstBody : TypeForm first.family.total} {nextBody : TypeForm next.family.total} {lastBody : TypeForm last.family.total}
  {p : Map X A} {q : Map Y B} {r : Map Z C} {change : Map X Y} {after : Map Y Z}

abbrev DomainMap (first : Fibrant.{u+1,u} A) (next : Fibrant.{u+1,u} B) (p : Map X A) (q : Map Y B)
    (change : Map X Y) (rank : Nat) :=
  FamilyMap ((forget (Sample first p).total rank).thenMap (Sample first p).projection) (Sample next q).projection change

def constantDomain (arguments : FamilyMap (Sample first p).projection (Sample next q).projection change) :
    DomainMap first next p q change rank :=
  ⟨(forget (Sample first p).total rank).thenMap arguments.value, fun point => arguments.over point.1⟩

variable (arguments : DomainMap first next p q change rank)

abbrev DependentMap (firstBody : TypeForm first.family.total) (nextBody : TypeForm next.family.total) :=
  FamilyMap (keepTime (resultProjection first firstBody p) rank) (resultProjection next nextBody q) arguments.value

variable (bodyMap : DependentMap arguments firstBody nextBody)
  (source : Graph (.externalProduct first firstBody) p) (target : Graph (.externalProduct next nextBody) q)

/-- The transported dependent body agrees on the two actual functions at every exterior cube. -/
def Preserves : Prop := (keepTime (opened source) rank).thenMap bodyMap.value = arguments.value.thenMap (opened target)

def transportedArgument (argument : Map Ω (Sample first p).total) (clock : Map Ω (representable rank)) :
    Map Ω (Sample next q).total := (probe argument clock).thenMap arguments.value

theorem preserves_probe (law : Preserves arguments bodyMap source target)
    (argument : Map Ω (Sample first p).total) (clock : Map Ω (representable rank)) :
    (probe (argument.thenMap (opened source)) clock).thenMap bodyMap.value =
      (transportedArgument arguments argument clock).thenMap (opened target) :=
  congrArg (probe argument clock).thenMap law

def restrictDomain {d : Nat} (sub : CubeSub rank d) : DomainMap first next p q change d :=
  ⟨(time (Sample first p).total sub).thenMap arguments.value, fun point => arguments.over ((time (Sample first p).total sub).apply point)⟩

theorem constantDomain_restrict (family : FamilyMap (Sample first p).projection (Sample next q).projection change)
    {d : Nat} (sub : CubeSub rank d) : restrictDomain (constantDomain family) sub = constantDomain family := rfl

theorem restrictDomain_id : restrictDomain arguments CubeSub.identity = arguments := by
  apply FamilyMap.equal_of_value_eq
  intro degree point
  exact congrArg arguments.value.apply (Prod.ext rfl (congrArg (fun map => map.apply point.2) (cubeMap_identity rank)))

theorem restrictDomain_compose {d e : Nat} (one : CubeSub rank d) (two : CubeSub d e) :
    restrictDomain (restrictDomain arguments one) two = restrictDomain arguments (one.thenDo two) := by
  apply FamilyMap.equal_of_value_eq
  intro degree point
  exact congrArg arguments.value.apply (Prod.ext rfl (congrArg (fun map => map.apply point.2) (cubeMap_compose one two)).symm)

theorem restrictDomain_congruent {d : Nat} {one two : CubeSub rank d} (same : CubeEquivalent one two) :
    restrictDomain arguments one = restrictDomain arguments two := by
  apply FamilyMap.equal_of_value_eq
  intro degree point
  exact congrArg arguments.value.apply (Prod.ext rfl (congrArg (fun map => map.apply point.2) (cubeMap_congruent same)))

def restrictBody {d : Nat} (sub : CubeSub rank d) : DependentMap (restrictDomain arguments sub) firstBody nextBody :=
  ⟨(time (Result first firstBody p) sub).thenMap bodyMap.value, fun point => bodyMap.over ((time (Result first firstBody p) sub).apply point)⟩

theorem preserves_restrict {d : Nat} (sub : CubeSub rank d) (law : Preserves arguments bodyMap source target) :
    Preserves (restrictDomain arguments sub) (restrictBody arguments bodyMap sub) source target :=
  congrArg (time (Sample first p).total sub).thenMap law

variable (following : DomainMap next last q r after rank) (nextMap : DependentMap following nextBody lastBody)
  (final : Graph (.externalProduct last lastBody) r)

def thenDomain : DomainMap first last p r (change.thenMap after) rank :=
  ⟨(carryTime arguments.value).thenMap following.value,
    fun point => (following.over (arguments.value.apply point, point.2)).trans (congrArg after.apply (arguments.over point))⟩

theorem constantDomain_then
    (before : FamilyMap (Sample first p).projection (Sample next q).projection change)
    (afterward : FamilyMap (Sample next q).projection (Sample last r).projection after) :
    thenDomain (rank := rank) (constantDomain before) (constantDomain afterward) = constantDomain (before.thenFamily afterward) := rfl

theorem thenDomain_restrict {d : Nat} (sub : CubeSub rank d) :
    restrictDomain (thenDomain arguments following) sub = thenDomain (restrictDomain arguments sub) (restrictDomain following sub) :=
  FamilyMap.equal_of_value_eq fun _ => rfl

def thenBody : DependentMap (thenDomain arguments following) firstBody lastBody :=
  (carryFamily bodyMap).thenFamily nextMap

theorem preserves_then (before : Preserves arguments bodyMap source target) (next : Preserves following nextMap target final) :
    Preserves (thenDomain arguments following) (thenBody arguments bodyMap following nextMap) source final := by
  apply Map.equal_of_apply_eq
  intro degree point
  have firstValue := congrArg (fun map => map.apply point) before
  have nextValue := congrArg (fun map => map.apply (arguments.value.apply point, point.2)) next
  exact (congrArg (fun value => nextMap.value.apply (value, point.2)) firstValue).trans nextValue

theorem transportedArgument_then (argument : Map Ω (Sample first p).total) (clock : Map Ω (representable rank)) :
    transportedArgument (thenDomain arguments following) argument clock =
      transportedArgument following (transportedArgument arguments argument clock) clock := rfl

def identityDomain (domain : Fibrant.{u+1,u} A) (parameter : Map X A) (rank : Nat) :
    DomainMap domain domain parameter parameter (Map.identityMap X) rank :=
  constantDomain (FamilyMap.identityFamily (Sample domain parameter).projection)

def identityBody (domain : Fibrant.{u+1,u} A) (body : TypeForm domain.family.total) (parameter : Map X A)
    (rank : Nat) : DependentMap (identityDomain domain parameter rank) body body :=
  ⟨forget (Result domain body parameter) rank, fun _ => rfl⟩

theorem preserves_identity (sectionValue : Graph (.externalProduct first firstBody) p) :
    Preserves (identityDomain first p rank) (identityBody first firstBody p rank) sectionValue sectionValue :=
  Map.equal_of_apply_eq fun _ => rfl

end Cubes

section NativeCuts

open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsTerminalSpines (Cursor ExternalInput)

variable {A B Ω : Context.{u}} {domain : Fibrant.{u+1,u} A}

private theorem cut_names (body : Formed domain.family.total)
    {p q : Map Ω A}
    {first : ArgumentOver (Formed.product domain body).projection p}
    {next : ArgumentOver (Formed.product domain body).projection q}
    {left : ArgumentOver domain.family.projection p} {right : ArgumentOver domain.family.projection q}
    (functionNames : first.term.name = next.term.name) (argumentNames : left.term.name = right.term.name) :
    (cut body first left).term.name = (cut body next right).term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  have functionName := congrArg (fun map => map.apply point) functionNames
  have argumentName := congrArg (fun map => map.apply point) argumentNames
  cases body <;> exact DependentProduct.evaluate_eq functionName argumentName
    ((left.over point).trans (first.over point).symm) ((right.over point).trans (next.over point).symm)

variable {host : Host.{u}} {current : Scope.{u}} {head : RawTerm} {token : Nat}
  {body : TypeForm domain.family.total} {cursor : Cursor host current (.externalProduct domain body) head}
  (input : ExternalInput cursor token)

def originalGraph (cursor : Cursor host current (.externalProduct domain body) head) :
    Graph (.externalProduct domain body) cursor.sectionValue.parameter := Graph.ofSection cursor.sectionValue

theorem externalCut_named : input.result.term.name = (atArgument (originalGraph cursor) input.checked.term.name).value := by
  let function : ArgumentOver (TypeForm.externalProduct domain body).formed.projection cursor.sectionValue.parameter :=
    ⟨cursor.sectionValue.term, cursor.sectionValue.over⟩
  let argument : ArgumentOver domain.family.projection cursor.sectionValue.parameter := ⟨input.argumentAt, input.argumentAt_over⟩
  apply cut_names body.formed (first := function) (left := argument)
  · apply Map.equal_of_apply_eq
    intro d point
    exact congrArg cursor.sectionValue.term.name.apply (input.checked.over point).symm
  · rfl

/-- Both the original host token and the full native result over its selected argument are retained. -/
theorem externalCut_exact :
    host.external.term current.base token = some ⟨input.external, input.argument⟩ ∧
      RawTerm.elaborate host current (.externalApply head token) = some input.result.value ∧
      (input.checked.term.name.thenMap (opened (originalGraph cursor))).thenMap
        (resultForget domain body cursor.sectionValue.parameter) = input.result.term.name := by
  refine ⟨input.lexical, input.next.read, ?_⟩
  exact (congrArg input.checked.term.name.thenMap (opened_reads (originalGraph cursor))).trans
    ((externalCut_named input).trans (atArgument_opening (originalGraph cursor) input.checked.term.name)).symm

variable {nextHost : Host.{u}} {nextScope : Scope.{u}} {nextHead : RawTerm}
  {nextDomain : Fibrant.{u+1,u} B} {nextBody : TypeForm nextDomain.family.total}
  {nextCursor : Cursor nextHost nextScope (.externalProduct nextDomain nextBody) nextHead}
  {change : Map current.total nextScope.total} {rank : Nat}
  (arguments : DomainMap domain nextDomain cursor.sectionValue.parameter nextCursor.sectionValue.parameter change rank)
  (bodyMap : DependentMap arguments body nextBody) (nextInput : ExternalInput nextCursor token)
  (clock : Map current.total (representable rank))

/-- Reusing the same token gives actual lexical reads on both sides. The branch alignment is the
    equality of their selected native names under the supplied comparison, which is separate from spelling. -/
theorem externalPair_preserves (law : Preserves arguments bodyMap (originalGraph cursor) (originalGraph nextCursor))
    (selected : transportedArgument arguments input.checked.term.name clock = change.thenMap nextInput.checked.term.name) :
    let left := input.checked.term.name.thenMap (opened (originalGraph cursor))
    let right := nextInput.checked.term.name.thenMap (opened (originalGraph nextCursor))
    (probe left clock).thenMap bodyMap.value = change.thenMap right ∧
      left.thenMap (resultForget domain body cursor.sectionValue.parameter) = input.result.term.name ∧
      right.thenMap (resultForget nextDomain nextBody nextCursor.sectionValue.parameter) = nextInput.result.term.name ∧
      RawTerm.elaborate host current (.externalApply head token) = some input.result.value ∧
      RawTerm.elaborate nextHost nextScope (.externalApply nextHead token) = some nextInput.result.value :=
  ⟨(preserves_probe arguments bodyMap (originalGraph cursor) (originalGraph nextCursor) law input.checked.term.name clock).trans
      (congrArg (fun map => map.thenMap (opened (originalGraph nextCursor))) selected),
    (externalCut_exact input).2.2, (externalCut_exact nextInput).2.2, input.next.read, nextInput.next.read⟩

end NativeCuts

end
end NatCubical.Glue.Sections.SignatureNativeCoherentExternalProduct
