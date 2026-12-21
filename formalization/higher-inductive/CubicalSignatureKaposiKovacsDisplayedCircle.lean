import CubicalSignatureKaposiKovacsDisplayedRelativeIdentity
import CubicalSignatureKaposiKovacsDisplayedEndpointAdjustment

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCircle

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedUniverse
open SignatureKaposiKovacsDisplayedRules (Endpoints predicatesFor predicateArgumentsFor predicateCodeFor)
open SignatureKaposiKovacsDisplayedRelativeIdentity (memberPath proofInPrefix)
open SignatureKaposiKovacsDisplayedEndpointAdjustment (SectionEnds endpointPath)
open SignatureKaposiKovacsDisplayedIdentityFields (memberFormation)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureLargeFormations (Formed)
open BoundSides (CubeSub)

universe u

variable (scope : Scope.{u}) {host : Host.{u}}

private noncomputable abbrev pointType := TypeForm.decoded (genericCode scope)
private noncomputable abbrev pointScope := (scope.bind .universeType).bind (pointType scope)
private noncomputable abbrev pointProjection := baseProjection (pointType scope)

private noncomputable def sortAtPoint : Term (pointScope scope).total russellUniverse.{u} :=
  let named : Term (scope.bind .universeType).total (Formed.universeFamily scope.total).family.total :=
    Value.boundTerm (TypeAt.here (TypeForm.universeType (Γ := scope.total)))
  (SignatureLargeApplication.weakenTerm (pointProjection scope) named).follow ⟨fun value => value.2, fun _ _ => rfl⟩

private noncomputable def underlyingPoint : Term (pointScope scope).total
    (Russell.decodeFibrant (genericCode scope).name).family.total :=
  Value.boundTerm (TypeAt.here (pointType scope))

private noncomputable def pointAt : MemberAt (sortAtPoint scope).name :=
  SignatureLexical.member (pointProjection scope) (genericCode scope).name (underlyingPoint scope).name
    (Value.boundTerm_over (TypeAt.here (pointType scope)))

/-- The loop identity uses the actual checked point at each end. -/
noncomputable def loopIdentity : MemberIdentity (pointScope scope).total :=
  SignatureSurface.Binding.memberMeaning (pointAt scope) (pointAt scope)

def loopSyntax : RawType := .decode (.memberIdentity (.variable 1) (.variable 0) (.variable 0))
def circleSyntax : RawSignature := [.typeUniverse, .decode (.variable 0), loopSyntax]

private theorem reads_sort :
    RawTerm.code host (pointScope scope) (.variable 1) = some (sortAtPoint scope) := rfl

private theorem loop_checked (reflexive : host.identity.converts (sortAtPoint scope).name (sortAtPoint scope).name) :
    RawType.Derives host (pointScope scope) loopSyntax (memberFormation (loopIdentity scope)) := by
  apply RawType.Derives.decode
  have selected : host.identity.member (pointAt scope) = some (pointAt scope) :=
    (SignatureSurface.Host.member_eq_some host.identity _ _).mpr ⟨reflexive, by
      have identity : host.identity.sound reflexive = rfl := Subsingleton.elim _ _
      rw [identity]⟩
  have readsMember :
      (RawTerm.elaborate host (pointScope scope) (.variable 0)).bind (host.atMember (sortAtPoint scope)) =
        some (pointAt scope) := by
    have observed : (host.atMember (sortAtPoint scope))
        (Value.boundVariable (TypeAt.here (pointType scope))) = some (pointAt scope) := selected
    exact observed
  show RawTerm.code host (pointScope scope) (.memberIdentity (.variable 1) (.variable 0) (.variable 0)) =
    some (Term.named (loopIdentity scope).code)
  have computed := (RawTerm.member_identity_iff host (pointScope scope) (.variable 1) (.variable 0) (.variable 0)
    (.core (.code (Term.named (loopIdentity scope).code)))).mpr
      ⟨sortAtPoint scope, reads_sort scope, pointAt scope, pointAt scope, readsMember, readsMember, rfl⟩
  change (RawTerm.elaborate host (pointScope scope) (.memberIdentity (.variable 1) (.variable 0) (.variable 0))).bind
    Host.asCode = some (Term.named (loopIdentity scope).code)
  rw [computed]
  rfl

/-- The original displayed circle is indexed by all three formations
returned by the actual two-zone source checker. -/
noncomputable def checkedCircle (reflexive : host.identity.converts (loopIdentity scope).type (loopIdentity scope).type) :
    Fields host scope circleSyntax :=
  .extend .universeType (.typeUniverse scope)
    (.extend (pointType scope) (.decode (variable_exact (host := host) scope))
      (.extend (memberFormation (loopIdentity scope)) (loop_checked scope reflexive) (.empty _)))

theorem source_checks (reflexive : host.identity.converts (loopIdentity scope).type (loopIdentity scope).type) :
    checkSignature host scope circleSyntax = some (checkedCircle scope reflexive).finish :=
  (checkedCircle scope reflexive).checks

private theorem replayFields {context : Scope.{u}} {written : RawSignature} (fields : Fields host context written) :
    SignatureKaposiKovacsBinding.readback host context written = some fields := by
  induction fields with
  | empty => rfl
  | extend formation accepted tail ih =>
    have read := (RawType.elaborate_iff host).mpr accepted
    rw [SignatureKaposiKovacsBinding.readback]
    split
    · rename_i rejected
      cases read.symm.trans rejected
    · rename_i selected found
      have exactFormation := Option.some.inj (found.symm.trans read)
      subst selected
      rw [ih]
      rfl

theorem source_replays (reflexive : host.identity.converts (loopIdentity scope).type (loopIdentity scope).type) :
    SignatureKaposiKovacsBinding.readback host scope circleSyntax = some (checkedCircle scope reflexive) :=
  replayFields (checkedCircle scope reflexive)

section Display

variable {Δ : Context.{u}} (over : Map Δ scope.total)

private noncomputable abbrev Chosen := (pointDisplay scope over).total
private noncomputable abbrev erasePoint := fieldErase (pointDisplay scope over)
private noncomputable abbrev retainPredicate := fieldPrefix (pointDisplay scope over)
private noncomputable abbrev predicateBase := fieldCode scope over
private noncomputable abbrev Ambient := ((loopIdentity scope).ambient.reindex (erasePoint scope over)).family

private noncomputable def readInUniverse : Map (loopIdentity scope).ambient.family.total Russell.decoded.{u}.total :=
  (SignatureLexical.decodedMap (pointProjection scope) (genericCode scope).name).value.thenMap
    (Russell.decoded.reindexFamilyMap (genericCode scope).name).value

private noncomputable abbrev ambientForget :=
  SignatureKaposiKovacsDisplayedRelativeIdentity.ambientMap (erasePoint scope over) (loopIdentity scope).ambient

private noncomputable abbrev ambientValue := (ambientForget scope over).value.thenMap (readInUniverse scope)
private noncomputable abbrev predicateParameter := (Ambient scope over).projection.thenMap (retainPredicate scope over)

private theorem ambient_agrees {d : Nat} (cube : (Ambient scope over).total.At d) :
    ((ambientValue scope over).apply cube).1 =
      (predicateBase scope over).apply ((predicatesFor (predicateBase scope over)).family.projection.apply
        ((predicateParameter scope over).apply cube)) := by
  let map := SignatureLexical.decodedMap (pointProjection scope) (genericCode scope).name
  have base := congrArg (genericCode scope).name.apply (map.over ((ambientForget scope over).value.apply cube))
  have prefixEq := congrArg (fun change => (genericCode scope).name.apply (change.apply cube.1))
    (field_commutes (pointDisplay scope over))
  exact base.trans prefixEq.symm

private noncomputable def motiveArgument : Map (Ambient scope over).total
    (predicateArgumentsFor (predicateBase scope over)).family.total :=
  predicateArgument (predicateBase scope over) (predicateParameter scope over) (ambientValue scope over)
    (ambient_agrees scope over)

private noncomputable abbrev motiveCode :=
  (motiveArgument scope over).thenMap (predicateCodeFor (predicateBase scope over))

/-- The motive of the loop is the earlier predicate evaluated at
arbitrary elements of the sort, with the previously chosen point
and its displayed value kept in the parameter record. -/
noncomputable def loopMotive : Fibrant.{u+1,u} (Ambient scope over).total :=
  Russell.decodeFibrant (motiveCode scope over)

private noncomputable abbrev relativeLine := memberPath (erasePoint scope over) (loopIdentity scope)

private theorem endpoint_base (side : Bool) {d : Nat} (cube : (Chosen scope over).At d) :
    (((relativeLine scope over).endpoint side).apply cube).1 = cube :=
  ((relativeLine scope over).endpoint_at side cube).trans (restrict_weaken_close _ cube side)

private theorem raw_endpoint (side : Bool) {d : Nat} (cube : (Chosen scope over).At d) :
    (ambientValue scope over).apply (((relativeLine scope over).endpoint side).apply cube) =
      (readPoint scope over).apply cube.1 := by
  have endpoint :=
    SignatureKaposiKovacsDisplayedRelativeIdentity.endpoint_exact (erasePoint scope over)
      (loopIdentity scope).ambient (loopIdentity scope).line (fun _ => rfl) side cube
  have transported := congrArg (readInUniverse scope).apply endpoint
  refine transported.trans ?_
  have readOriginal := SignatureLexical.member_reads (pointProjection scope) (genericCode scope).name
    (underlyingPoint scope).name (Value.boundTerm_over (TypeAt.here (pointType scope)))
    ((erasePoint scope over).apply cube)
  cases side <;>
    exact congrArg (Russell.decoded.reindexFamilyMap (genericCode scope).name).value.apply readOriginal

theorem loop_endpoint_argument (side : Bool) {d : Nat} (cube : (Chosen scope over).At d) :
    (motiveArgument scope over).apply (((relativeLine scope over).endpoint side).apply cube) =
      (pointArgument scope over).apply cube.1 := by
  apply readPredicateArgument_injective (predicateBase scope over)
  · exact congrArg (retainPredicate scope over).apply (endpoint_base scope over side cube)
  · exact (predicateArgument_reads _ _ _ (ambient_agrees scope over) _).trans
      ((raw_endpoint scope over side cube).trans (pointArgument_reads scope over cube.1).symm)

private noncomputable def pointMethod : Map (Chosen scope over) Russell.decoded.{u}.total :=
  (Russell.decoded.reindexFamilyMap
    ((pointArgument scope over).thenMap (predicateCodeFor (predicateBase scope over)))).value

private theorem pointMethod_at (side : Bool) {d : Nat} (cube : (Chosen scope over).At d) :
    ((pointMethod scope over).apply cube).1 =
      (motiveCode scope over).apply (((relativeLine scope over).endpoint side).apply cube) :=
  (congrArg (predicateCodeFor (predicateBase scope over)).apply (loop_endpoint_argument scope over side cube)).symm

/-- Both endpoint methods are the actual earlier chosen point method.
The lift keeps its complete displayed value through the pullback. -/
noncomputable def loopEnds : Endpoints (relativeLine scope over) (loopMotive scope over) where
  lift side := liftMap (Russell.decoded.reindexLift (motiveCode scope over))
    ((relativeLine scope over).endpoint side) (pointMethod scope over) (pointMethod_at scope over side)
  projects _ _ := rfl

private noncomputable def loopDisplay :=
  SignatureKaposiKovacsDisplayedRelativeIdentity.memberField (erasePoint scope over) (loopIdentity scope)
    (loopMotive scope over) (loopEnds scope over)

/-- Assemble the entire displayed circle directly from the checked
raw sort, point and loop declarations. -/
noncomputable def displayedCircle (reflexive : host.identity.converts (loopIdentity scope).type (loopIdentity scope).type) :
    DisplayedFields (checkedCircle scope reflexive) over :=
  .extend (universeDisplay scope over) (.extend (pointDisplay scope over)
    (.extend (loopDisplay scope over) (.empty _)))

private theorem same_ends : (relativeLine scope over).endpoint false = (relativeLine scope over).endpoint true := by
  apply Map.equal_of_apply_eq
  intro d cube
  apply (SignatureKaposiKovacsDisplayedRelativeIdentity.ambientLift
    (erasePoint scope over) (loopIdentity scope).ambient).ext
  · exact (endpoint_base scope over false cube).trans (endpoint_base scope over true cube).symm
  · have exactSide := fun side => SignatureKaposiKovacsDisplayedRelativeIdentity.endpoint_exact
      (erasePoint scope over) (loopIdentity scope).ambient (loopIdentity scope).line (fun _ => rfl) side cube
    exact (exactSide false).trans (exactSide true).symm

private theorem same_lifts : (loopEnds scope over).lift false = (loopEnds scope over).lift true := by
  apply Map.equal_of_apply_eq
  intro d cube
  apply (Russell.decoded.reindexLift (motiveCode scope over)).ext
  · exact congrArg (fun map => map.apply cube) (same_ends scope over)
  · have readSide := fun side => (Russell.decoded.reindexLift (motiveCode scope over)).lift_value
      (((relativeLine scope over).endpoint side).apply cube) ((pointMethod scope over).apply cube)
      (pointMethod_at scope over side cube)
    exact (readSide false).trans (readSide true).symm

variable (sigma : SignatureKaposiKovacsDisplayedRules.Section (loopMotive scope over))

/-- The point rule requires a path from the section value at the
actual point to the chosen displayed point method. -/
noncomputable abbrev pointSectionLine :=
  endpointPath (relativeLine scope over) (loopMotive scope over) (loopEnds scope over) sigma false

private theorem paths_equal
    {Γ A B : Context.{u}} {projection : Map A B} {first next : PathLine Γ projection}
    (names : @first.line = @next.line) (ends : first.endpoint = next.endpoint) : first = next := by
  cases first with
  | mk first stable firstEnds firstAt =>
    cases next with
    | mk next stable' nextEnds nextAt =>
      cases names
      cases ends
      rfl

private theorem pointLine_equal :
    pointSectionLine scope over sigma =
      endpointPath (relativeLine scope over) (loopMotive scope over) (loopEnds scope over) sigma true := by
  apply paths_equal
  · funext d cube
    exact congrArg (fun map => (Ambient scope over).total.restrict (map.apply cube) CubeSub.weaken)
      (same_ends scope over)
  · funext side
    cases side
    · exact congrArg (fun endpoint => endpoint.thenMap sigma.value) (same_ends scope over)
    · exact same_lifts scope over

structure PointComputation where
  path : Map (Chosen scope over) (pointSectionLine scope over sigma).displayed.total
  atParameter : ∀ {d : Nat} (cube : (Chosen scope over).At d), (path.apply cube).1 = cube

private def movePath {Γ A B : Context.{u}} {projection : Map A B} {first next : PathLine Γ projection}
    (same : first = next) (map : Map Γ first.displayed.total) : Map Γ next.displayed.total := same ▸ map

private theorem movePath_at {Γ A B : Context.{u}} {projection : Map A B} {first next : PathLine Γ projection}
    (same : first = next) (map : Map Γ first.displayed.total) {d : Nat} (cube : Γ.At d) :
    ((movePath same map).apply cube).1 = (map.apply cube).1 := by
  cases same
  rfl

/-- One checked point computation supplies the two endpoint comparison
paths of the circle, because the checked loop has this very same
point and point method at its two ends. -/
noncomputable def pointBoundary (point : PointComputation scope over sigma) :
    SectionEnds (relativeLine scope over) (loopMotive scope over) (loopEnds scope over) sigma where
  path
    | false => point.path
    | true => movePath (pointLine_equal scope over sigma) point.path
  parameter side cube := by
    cases side
    · exact point.atParameter cube
    · exact (movePath_at (pointLine_equal scope over sigma) point.path cube).trans (point.atParameter cube)

/-- The loop computation compares the section's adjusted image of the
actual loop with the given displayed loop. It is a full coherence
family over the generated third field. -/
noncomputable def loopSectionFamily (point : PointComputation scope over sigma) :
    Fibrant.{u+1,u+1} (loopDisplay scope over).total :=
  let displayed := SignatureKaposiKovacsDisplayedRules.displayedIdentity
    (relativeLine scope over) (loopMotive scope over) (loopEnds scope over)
  let retained := displayed.family.reindexFamilyMap
    (proofInPrefix (erasePoint scope over) (loopIdentity scope))
  (pointBoundary scope over sigma point).coherence.reindex retained.value

end Display

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCircle
