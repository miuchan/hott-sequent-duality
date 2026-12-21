import CubicalSignatureNativeAlgebraMaps
import CubicalSignatureMixedGuardCompiler
import CubicalSignatureMixedFreeCoverCriterion
import CubicalSignatureInferredResultRealization
import CubicalPresheafNatElimination
import CubicalRussellCompositionPull
import CubicalSignatureCodeIdentityMapComposition

namespace NatCubical.Glue.Sections.SignatureNativeAlgebraExample

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature checkSignature)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsLargeGuardedFields
  (Graph BoundaryPolicy AcceptedLarge MatchingLine admitLarge admitLarge_replays universeGraph universeName)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureMixedGuardCompiler (Policy Accepted compile compile_large_exact)
open SignatureMixedFreeCoverCriterion (OnePoint)
open SignatureMixedFreeCoverCriterion.CheckedExample (emptyStage)
open SignatureNativeAlgebraMaps (UniverseField IdentityField)
open ConstructorIdentityIntegration
open SignatureKaposiKovacsTerminalFields (equivalence equivalence_transports)

noncomputable section

def host : Host.{0} where
  external := ⟨fun _ _ => none, fun _ _ => none⟩
  identity :=
    { lookup := fun _ _ => none
      names := fun _ _ _ => False
      lookup_exact := by simp
      converts := Eq
      decide := fun _ _ => Classical.propDecidable _
      sound := id }
  smallProduct := fun _ _ => none

abbrev parameter : Context.{0} := OnePoint.{1}

def start : Scope.{0} := .empty parameter

def afterFirst : Scope.{0} := start.bind .universeType

def afterSecond : Scope.{0} := afterFirst.bind .universeType

def writtenPath : RawType := .codeIdentity (.variable 1) (.variable 0)

def written : RawSignature := [.typeUniverse, .typeUniverse, writtenPath]

/-- Retain the code of each actual bound universe in the checked prefix. -/
def firstSection : Section afterSecond.total (TypeForm.universeType (Γ := start.total)) :=
  (Section.fresh (original := start) .universeType).weaken (baseProjection (scope := afterFirst) .universeType)

def secondSection : Section afterSecond.total (TypeForm.universeType (Γ := afterFirst.total)) :=
  Section.fresh (original := afterFirst) .universeType

private def codeProjection (Γ : Context.{0}) : Map (TypeForm.universeType (Γ := Γ)).formed.total russellUniverse.{0} :=
  ⟨fun cube => cube.2, fun _ _ => rfl⟩

def firstCode : Term afterSecond.total russellUniverse.{0} :=
  firstSection.term.follow (codeProjection start.total)

def secondCode : Term afterSecond.total russellUniverse.{0} :=
  secondSection.term.follow (codeProjection afterFirst.total)

def pathType : TypeForm afterSecond.total := .codeIdentity firstCode secondCode

theorem checkedFirstCode : RawTerm.code host afterSecond (.variable 1) = some firstCode := rfl

theorem checkedSecondCode : RawTerm.code host afterSecond (.variable 0) = some secondCode := rfl

theorem checkedPath : RawType.elaborate host afterSecond writtenPath = some pathType := by
  rw [writtenPath, RawType.elaborate, checkedFirstCode, checkedSecondCode]
  rfl

def finish : Scope.{0} := afterSecond.bind pathType

private def lexical : SignatureCompleteSignature.TypeHost.{0,0} RawTerm where
  term _ _ _ := none
  external _ _ := none

private def boundary (scope : Scope.{0}) (raw : RawType) : BoundaryPolicy.{0,0} host scope raw :=
  fun _ _ => ⟨PEmpty, PEmpty.elim⟩

private def policyFor {J : SortCategory.{1,1}} {S : DirectedStages.{1}}
    {C : DiagramChain.{1,1,1,1} S J} {SortLabel VarLabel Token : Type 1}
    {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
    (_stage : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq) :
    Policy.{0,0,1,0} (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token)
      host lexical id where
  boundaries scope _ raw := boundary scope raw
  ordinary _ _ _ := none

private def policy := policyFor emptyStage

private def firstAccepted : AcceptedLarge host start .typeUniverse (boundary start .typeUniverse) :=
  ⟨.universeType, rfl, trivial, fun address => address.elim⟩

private def secondAccepted : AcceptedLarge host afterFirst .typeUniverse (boundary afterFirst .typeUniverse) :=
  ⟨.universeType, rfl, trivial, fun address => address.elim⟩

private def pathAccepted : AcceptedLarge host afterSecond writtenPath (boundary afterSecond writtenPath) :=
  ⟨pathType, checkedPath, trivial, fun address => address.elim⟩

def accepted : Accepted.{0,0,1,0} host lexical id start emptyStage written :=
  .pushLarge firstAccepted (.pushLarge secondAccepted (.pushLarge pathAccepted ⟨finish, emptyStage, .empty finish emptyStage⟩))

/-- The real mixed compiler admits the two universes and the path
between their actually checked native names. -/
theorem admits : compile policy written start emptyStage = some accepted := by
  apply (compile_large_exact policy start emptyStage .typeUniverse _ trivial _).mpr
  refine ⟨firstAccepted, admitLarge_replays host start _ _ firstAccepted, _, ?_, rfl⟩
  apply (compile_large_exact policy afterFirst emptyStage .typeUniverse _ trivial _).mpr
  refine ⟨secondAccepted, admitLarge_replays host afterFirst _ _ secondAccepted, _, ?_, rfl⟩
  apply (compile_large_exact policy afterSecond emptyStage writtenPath [] trivial _).mpr
  exact ⟨pathAccepted, admitLarge_replays host afterSecond _ _ pathAccepted, _, rfl, rfl⟩

theorem native_checks : checkSignature host start written = some finish :=
  accepted.history.native_replays

def natCode : Map parameter russellUniverse.{0} :=
  SignatureInferredResultRealization.code PresheafNat.natKan parameter

def firstGraph : Graph (TypeForm.universeType (Γ := start.total)) (Map.identityMap parameter) :=
  universeGraph (Map.identityMap parameter) natCode

def secondGraph : Graph (TypeForm.universeType (Γ := afterFirst.total)) firstGraph.lift :=
  universeGraph firstGraph.lift natCode

theorem first_named : secondGraph.lift.thenMap firstCode.name = natCode := by
  have chart : secondGraph.lift.thenMap (baseProjection (scope := afterFirst) .universeType) = firstGraph.lift :=
    secondGraph.lift_over
  have original : firstGraph.lift.thenMap (Section.fresh (original := start) .universeType).term.name = firstGraph.value :=
    firstGraph.lift_value
  exact (congrArg (fun map : Map parameter afterFirst.total =>
    map.thenMap ((Section.fresh (original := start) .universeType).term.name.thenMap (codeProjection start.total))) chart).trans
    (congrArg (fun map => map.thenMap (codeProjection start.total)) original)

theorem second_named : secondGraph.lift.thenMap secondCode.name = natCode :=
  congrArg (fun map => map.thenMap (codeProjection afterFirst.total)) secondGraph.lift_value

/-- A signed constant line in the actual Nat Russell code. -/
def natLine : NamedLine parameter russellUniverse.{0} where
  value point := russellUniverse.restrict (natCode.apply point) CubeSub.weaken
  natural point sub := (restrict_weaken_lift _ (natCode.apply point) sub).trans
    (congrArg (fun value => russellUniverse.restrict value CubeSub.weaken) (natCode.natural point sub))
  endpoint _ := natCode
  end_at point side := restrict_weaken_close _ (natCode.apply point) side

def chosenLine : MatchingLine firstCode secondCode secondGraph.lift :=
  ⟨natLine, first_named.symm, second_named.symm⟩

def chosenGraph : Graph pathType secondGraph.lift := chosenLine.graph

/-- The interpretations assemble a literal substitution into the
checker-selected native final context. -/
def model : Map parameter finish.total := chosenGraph.lift

theorem model_path : model.thenMap (baseProjection pathType) = secondGraph.lift :=
  chosenGraph.lift_over

def identityField : IdentityField.{0} := ⟨parameter, natLine⟩

/-- Read the actual path at the checked binder and compare its model
graph with the supplied whole line. -/
theorem native_path_variable :
    RawTerm.elaborate host finish (.variable 0) = some (Section.fresh (original := afterSecond) pathType).value := rfl

theorem model_path_graph : model.thenMap (Graph.generic pathType).value = chosenGraph.value :=
  chosenGraph.lift_value

theorem model_path_line :
    (SignatureKaposiKovacsLargeGuardedFields.codeIdentityLine firstCode secondCode chosenGraph).line = natLine :=
  congrArg MatchingLine.line (SignatureKaposiKovacsLargeGuardedFields.codeIdentityLine_graph firstCode secondCode chosenLine)

private abbrev natFamily := Russell.decodeFibrant natCode
private abbrev localProjection := SignatureInferredResultRealization.projectionFamily PresheafNat.natKan parameter
private abbrev nativeAmbient := SignatureInferredResultRealization.ambient PresheafNat.naturals PresheafNat.natKan

private theorem nat_point_ext {d : Nat} {first next : natFamily.family.total.At d}
    (parameters : first.1 = next.1) (observes : localProjection.value.apply first = localProjection.value.apply next) :
    first = next := by
  apply (MemberInput.lifts (Γ := parameter) nativeAmbient).ext parameters
  exact Sigma.ext (Unit.ext _ _) (heq_of_eq observes)

private theorem local_forward_identity {d : Nat} (value : natFamily.family.total.At d)
    (startAt : value.1 = parameter.restrict (parameter.restrict value.1 CubeSub.weaken) (CubeSub.close false)) :
    natFamily.kan.lineForward (parameter.restrict value.1 CubeSub.weaken) value startAt = value := by
  apply nat_point_ext
  · exact (natFamily.kan.lineForward_at (parameter.restrict value.1 CubeSub.weaken) value startAt).trans (restrict_weaken_close _ value.1 true)
  · exact FamilyMap.Preserves.lineForward localProjection
      (SignatureInferredResultRealization.projection_preserves PresheafNat.natKan parameter)
        (parameter.restrict value.1 CubeSub.weaken) value startAt (Unit.ext _ _)

/-- The line chosen at the native identity field has genuinely
identity transport on the decoded discrete Nat family. -/
theorem transport_is_identity : identityField.transport.forward.value =
    Map.identityMap natFamily.family.total := by
  apply Map.equal_of_apply_eq
  intro d value
  let universal : Fibrant.{1,0} russellUniverse.{0} := ⟨Russell.decoded, Russell.decodedKan⟩
  let baseLine := parameter.restrict value.1 CubeSub.weaken
  have startAt : value.1 = parameter.restrict baseLine (CubeSub.close false) :=
    (restrict_weaken_close _ value.1 false).symm
  let lifted := natFamily.kan.lineForward baseLine value startAt
  have fixed : lifted = value := local_forward_identity value startAt
  let original := Russell.decoded.reindexFamilyMap natCode
  have outerAt : Russell.decoded.projection.apply (original.value.apply value) =
      russellUniverse.restrict (natCode.apply baseLine) (CubeSub.close false) :=
    (original.over value).trans ((congrArg natCode.apply startAt).trans (natCode.natural baseLine _).symm)
  have compared := FamilyMap.Preserves.lineForward original (universal.reindex_preserves natCode)
    baseLine value startAt outerAt
  have same := equivalence_transports natLine value
  have names : natLine.value value.1 = natCode.apply baseLine := natCode.natural value.1 CubeSub.weaken
  have projected :
      original.value.apply (identityField.transport.forward.value.apply value) =
        original.value.apply lifted :=
    (same.trans (Russell.decodedKan.lineForward_congr names _ _ _)).trans compared.symm
  apply (Russell.decoded.reindexLift natCode).ext
  · exact identityField.transport.forward.over value
  · exact projected.trans (congrArg original.value.apply fixed)

def firstUniverse : UniverseField.{0} := ⟨parameter, universeName firstGraph⟩

def secondUniverse : UniverseField.{0} := ⟨parameter, universeName secondGraph⟩

theorem signedFields (side : Bool) :
    identityField.endpoint side = if side then secondUniverse else firstUniverse := by
  cases side <;> rfl

/-- Every natural decoded fibre map over the identity is a coherent
algebra map of these two actual endpoint fields and their chosen path. -/
def allows (map : UniverseField.MapOver firstUniverse firstUniverse (Map.identityMap parameter)) :
    IdentityField.Square identityField identityField (Map.identityMap parameter) where
  lower := map
  upper := map
  commutes := by
    apply Map.equal_of_apply_eq
    intro d value
    exact (congrArg (fun fn => fn.apply (map.value.apply value)) transport_is_identity).trans
      (congrArg map.value.apply (congrArg (fun fn => fn.apply value) transport_is_identity)).symm

private def numeralMap (n : Nat) : Map parameter PresheafNat.naturals :=
  ⟨fun _ => n, fun _ _ => rfl⟩

private def movedPoint (act : Nat → Nat) {d : Nat} (point : natFamily.family.total.At d) :
    natFamily.family.total.At d :=
  (MemberInput.lifts (Γ := parameter) nativeAmbient).lift point.1
    ⟨(), act (localProjection.value.apply point)⟩ (Unit.ext _ _)

private theorem movedPoint_base (act : Nat → Nat) {d : Nat} (point : natFamily.family.total.At d) :
    (movedPoint act point).1 = point.1 :=
  (MemberInput.lifts (Γ := parameter) nativeAmbient).lift_parameter point.1
    ⟨(), act (localProjection.value.apply point)⟩ (Unit.ext _ _)

private theorem movedPoint_value (act : Nat → Nat) {d : Nat} (point : natFamily.family.total.At d) :
    localProjection.value.apply (movedPoint act point) = act (localProjection.value.apply point) :=
  congrArg (fun value : nativeAmbient.family.total.At d => value.2)
    ((MemberInput.lifts (Γ := parameter) nativeAmbient).lift_value point.1
      ⟨(), act (localProjection.value.apply point)⟩ (Unit.ext _ _))

/-- An arbitrary function on the discrete native fibre supplies a
natural fibre map on all cubes of the actual decoded universe. -/
def mapsNat (act : Nat → Nat) : UniverseField.MapOver firstUniverse firstUniverse (Map.identityMap parameter) where
  value := {
    apply := movedPoint act
    natural := fun point sub => by
      apply nat_point_ext
      · exact ((natFamily.family.projection.natural (movedPoint act point) sub).symm.trans
          (congrArg (fun base => parameter.restrict base sub) (movedPoint_base act point))).trans
            (movedPoint_base act (natFamily.family.total.restrict point sub)).symm
      · exact ((localProjection.value.natural (movedPoint act point) sub).symm.trans
          ((movedPoint_value act point).trans (congrArg act (localProjection.value.natural point sub)))).trans
            (movedPoint_value act (natFamily.family.total.restrict point sub)).symm }
  over := movedPoint_base act

theorem mapsNat_reads (act : Nat → Nat) {d : Nat} (point : natFamily.family.total.At d) :
    localProjection.value.apply ((mapsNat act).value.apply point) = act (localProjection.value.apply point) :=
  movedPoint_value act point

def arbitraryAlgebraMap (act : Nat → Nat) :
    IdentityField.Square identityField identityField (Map.identityMap parameter) :=
  allows (mapsNat act)

private def numeral (n : Nat) : natFamily.family.total.At 0 :=
  (SignatureInferredResultRealization.name PresheafNat.natKan (numeralMap n)).term.name.apply PUnit.unit

private theorem numeral_value (n : Nat) : localProjection.value.apply (numeral n) = n :=
  congrArg (fun map : Map parameter PresheafNat.naturals => map.apply (d := 0) PUnit.unit)
    (SignatureInferredResultRealization.forget_name PresheafNat.natKan (numeralMap n))

/-- This concrete algebra morphism collapses zero and one in the actual
decoded carrier. Hence the coherence square does admit noninvertible maps. -/
theorem constant_map_noninjective :
    ¬ Function.Injective (@(arbitraryAlgebraMap (fun _ => 0)).lower.value.apply 0) := by
  intro injective
  have same : (mapsNat (fun _ => 0)).value.apply (numeral 0) =
      (mapsNat (fun _ => 0)).value.apply (numeral 1) := by
    apply nat_point_ext
    · exact Subsingleton.elim (α := PUnit.{2}) _ _
    · exact (mapsNat_reads (fun _ => 0) (numeral 0)).trans (mapsNat_reads (fun _ => 0) (numeral 1)).symm
  have collapsed := congrArg localProjection.value.apply (injective same)
  exact Nat.zero_ne_one ((numeral_value 0).symm.trans (collapsed.trans (numeral_value 1)))

open SignatureAlgebraMapCubes (At readLine readLine_end nameLine name_readLine asParamRelative paramLine_ext)
open SignatureCodeIdentityMapCubes (Square constantSquare compose)

def mapCube (act : Nat → Nat) (rank : Nat) :
    Square (source := identityField) (target := identityField) (Map.identityMap parameter) rank :=
  constantSquare (arbitraryAlgebraMap act)

private theorem mapsNat_then (first next : Nat → Nat) :
    (mapsNat first).thenFamily (mapsNat next) = mapsNat (next ∘ first) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply nat_point_ext
  · exact Subsingleton.elim (α := PUnit.{2}) _ _
  · exact (mapsNat_reads next ((mapsNat first).value.apply point)).trans
      ((congrArg next (mapsNat_reads first point)).trans (mapsNat_reads (next ∘ first) point).symm)

private theorem native_path_determined {rank : Nat}
    {one two : At (source := identityField.endpoint false) (target := identityField.endpoint true)
      (Map.identityMap parameter) (rank+1)}
    (ends : SignatureAlgebraMapCubes.restrict one (CubeSub.close false : CubeSub (rank+1) rank) =
      SignatureAlgebraMapCubes.restrict two (CubeSub.close false)) : one = two := by
  have sameEnds := (readLine_end one false).trans ((congrArg asParamRelative ends).trans (readLine_end two false).symm)
  have sameLines : readLine one = readLine two := by
    apply paramLine_ext
    funext d point
    apply nat_point_ext
    · exact ((readLine one).lineAt point).trans ((readLine two).lineAt point).symm
    · have numbers := congrArg (fun map => localProjection.value.apply (map.value.apply point)) sameEnds
      exact (localProjection.value.natural ((readLine one).line point) (CubeSub.close false)).trans
        (numbers.trans (localProjection.value.natural ((readLine two).line point) (CubeSub.close false)).symm)
  exact (name_readLine one).symm.trans ((congrArg nameLine sameLines).trans (name_readLine two))

/-- The composition on the checked discrete instance realizes ordinary function composition
    on both actual fields and retains the whole canonical relative cube. -/
theorem mapCube_then (first next : Nat → Nat) (rank : Nat) :
    compose (mapCube first rank) (mapCube next rank) = mapCube (next ∘ first) rank := by
  let joined := compose (mapCube first rank) (mapCube next rank)
  let direct := mapCube (next ∘ first) rank
  have lower : joined.lower = direct.lower :=
    congrArg (SignatureAlgebraMapCubes.constant (rank := rank)) (mapsNat_then first next)
  have upper : joined.upper = direct.upper :=
    congrArg (SignatureAlgebraMapCubes.constant (rank := rank)) (mapsNat_then first next)
  refine Square.ext lower upper (native_path_determined ?_)
  exact joined.atFalse.trans ((congrArg (fun endpoint => SignatureAlgebraMapCubes.thenMap endpoint
    (SignatureAlgebraMapCubes.constant identityField.transport.forward)) lower).trans direct.atFalse.symm)

end

end NatCubical.Glue.Sections.SignatureNativeAlgebraExample
