import CubicalSignatureKaposiKovacsDisplayedRecursiveJ
import CubicalSignatureKaposiKovacsDisplayedRecursiveAtoms

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveJ

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt SectionAt)
open SignatureBasedJReplay (kernelCheck kernel_member_arguments)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement tryLiftAt)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedDerivedJ (displayedPointed relativePointedMap realizedMember_universal)
open SignatureKaposiKovacsDisplayedRules (Endpoints overLine memberProof)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (castTotal cast_section_name cast_reindex decoded_cast)
open BoundSides (CubeSub)
open BasedIdentity (PointedFamily)

universe u

noncomputable section

set_option maxHeartbeats 6000000

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {rawCode rawPoint rawEndpoint rawProof : RawTerm}
  (domain : CheckedCode host over rawCode)
  (point : LiftedMember over domain.code domain.witness host rawPoint)
  (endpoint : LiftedMember over domain.code domain.witness host rawEndpoint)

abbrev argumentCode := memberIdentityChecked domain point endpoint

variable (proof : LiftedMember over (argumentCode domain point endpoint).code
  (argumentCode domain point endpoint).witness host rawProof)

private def decodedAt : MemberAt (over.thenMap (argumentCode domain point endpoint).code.name) :=
  SignatureLexical.member over (argumentCode domain point endpoint).code.name (over.thenMap proof.member.term.name)
    (fun entry => proof.member.atParameter (over.apply entry))

private theorem same_original_proof :
    (memberInPrefix over (argumentCode domain point endpoint).code proof.member).thenMap
      (readRelativeMember over (argumentCode domain point endpoint).code) =
        (decodedAt domain point endpoint proof).term.name.thenMap
          (Russell.decoded.reindexFamilyMap (codeInPrefix domain point endpoint)).value := by
  let code := (argumentCode domain point endpoint).code.name
  let localName := (decodedAt domain point endpoint proof).term.name
  let decoded := (Russell.decoded.reindexFamilyMap code).value
  have ordinary : localName.thenMap (SignatureLexical.decodedMap over code).value = over.thenMap proof.member.term.name :=
    Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads over code _
      (fun parameter => proof.member.atParameter (over.apply parameter)) entry
  calc
    _ = (over.thenMap proof.member.term.name).thenMap decoded :=
      Map.equal_of_apply_eq fun entry => congrArg decoded.apply
        (memberInPrefix_original over (argumentCode domain point endpoint).code proof.member entry)
    _ = (localName.thenMap (SignatureLexical.decodedMap over code).value).thenMap decoded :=
      congrArg (fun name => name.thenMap decoded) ordinary.symm
    _ = _ := congrArg localName.thenMap (realizedMember_universal over code)

private theorem lift_family :
    (relativePredicate over (argumentCode domain point endpoint).code (argumentCode domain point endpoint).witness).reindex
        (memberInPrefix over (argumentCode domain point endpoint).code proof.member) =
      (smallIdentityFamily domain point endpoint).reindex (decodedAt domain point endpoint proof).term.name := by
  let code := argumentCode domain point endpoint
  let original := memberInPrefix over code.code proof.member
  let premises := readRelativeMember_parameter over code.code
  let displayed := (decodedAt domain point endpoint proof).term.name
  have originalAt : original.thenMap (relativeAmbient over code.code).family.projection = Map.identityMap P :=
    Map.equal_of_apply_eq fun entry => memberInPrefix_parameter over code.code proof.member entry
  have displayedAt : displayed.thenMap (decodedProof domain point endpoint).family.projection = Map.identityMap P :=
    Map.equal_of_apply_eq fun entry => (decodedAt domain point endpoint proof).atParameter entry
  have same := predicate_agreement code.witness code.witness
    (original.thenMap (relativeAmbient over code.code).family.projection) (Map.identityMap P)
    (original.thenMap (readRelativeMember over code.code))
    (displayed.thenMap (Russell.decoded.reindexFamilyMap (codeInPrefix domain point endpoint)).value)
    (congrArg (PredicateAt.ofWitness code.witness) originalAt)
    (same_original_proof domain point endpoint proof) (congrArg original.thenMap premises)
    (congrArg (fun name => name.thenMap (codeInPrefix domain point endpoint)) displayedAt)
  exact ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose _ _).trans
    ((congrArg Russell.decodeFibrant ((code.witness.apply_substitute original _ _ premises).symm.trans same)).trans
      (checked_predicate_decodes domain point endpoint (Map.identityMap P) displayed displayedAt))

private def intoCompact : Map P (smallIdentityFamily domain point endpoint).family.total :=
  let code := argumentCode domain point endpoint
  let prior := relativePredicate over code.code code.witness
  let original := memberInPrefix over code.code proof.member
  let chosen := (decodedAt domain point endpoint proof).term.name
  let located := SignatureKaposiKovacsDisplayedUniverse.liftMap (prior.family.reindexLift original)
    (Map.identityMap P) proof.lift (fun entry => congrArg (fun name => name.apply entry) proof.projects)
  let result : Map P ((smallIdentityFamily domain point endpoint).reindex chosen).family.total :=
    (lift_family domain point endpoint proof) ▸ located
  result.thenMap ((smallIdentityFamily domain point endpoint).family.reindexFamilyMap chosen).value

private theorem intoCompact_at :
    (intoCompact domain point endpoint proof).thenMap (smallIdentityFamily domain point endpoint).family.projection =
      (decodedAt domain point endpoint proof).term.name := by
  let code := argumentCode domain point endpoint
  let prior := relativePredicate over code.code code.witness
  let original := memberInPrefix over code.code proof.member
  let chosen := (decodedAt domain point endpoint proof).term.name
  let located := SignatureKaposiKovacsDisplayedUniverse.liftMap (prior.family.reindexLift original)
    (Map.identityMap P) proof.lift (fun entry => congrArg (fun name => name.apply entry) proof.projects)
  have transport {A B : Fibrant.{u+1,u} P} (same : A = B) (member : Map P A.family.total) :
      (show Map P B.family.total from same ▸ member).thenMap B.family.projection = member.thenMap A.family.projection := by
    cases same
    rfl
  have projected := transport (lift_family domain point endpoint proof) located
  apply Map.equal_of_apply_eq
  intro d entry
  let actual : Map P ((smallIdentityFamily domain point endpoint).reindex chosen).family.total :=
    (lift_family domain point endpoint proof) ▸ located
  exact (((smallIdentityFamily domain point endpoint).family.reindexFamilyMap chosen).over (actual.apply entry)).trans
    (congrArg chosen.apply (congrArg (fun name => name.apply entry) projected))

set_option maxHeartbeats 9000000 in
/-- Open the entire lifted proof supplied by the recursive reading.
The endpoints come from the same checked annotation and predicate. -/
def liftedArgument : Map P (displayedPointed domain point).based where
  apply entry :=
    let checked := (intoCompact domain point endpoint proof).apply entry
    let shown := (displayedProof domain point endpoint).apply checked
    { parameter := entry
      path := shown.2.value
      along := by
        have overLine := congrArg (relativeAmbient over domain.code).family.projection.apply shown.2.atLine
        have pathAt := shown.1.2.atLine
        have parameter : shown.1.1 = entry := by
          have native : checked.1.1 = entry := (congrArg (fun name => (name.apply entry).1)
            (intoCompact_at domain point endpoint proof)).trans ((decodedAt domain point endpoint proof).atParameter entry)
          have relative : ((relativeProof domain point endpoint).apply checked.1).1 = checked.1.1 := rfl
          exact (congrArg Sigma.fst (displayedProof_parameter domain point endpoint checked)).trans (relative.trans native)
        exact overLine.trans (pathAt.trans (congrArg (fun name => P.restrict name CubeSub.weaken) parameter))
      starts := by
        have native : checked.1.1 = entry := (congrArg (fun name => (name.apply entry).1)
          (intoCompact_at domain point endpoint proof)).trans ((decodedAt domain point endpoint proof).atParameter entry)
        exact (displayedProof_signed domain point endpoint checked false).trans (congrArg point.lift.apply native) }
  natural entry sub := PointedFamily.Based.equal rfl
    (congrArg (fun name : (overLine (relativeLine domain point endpoint) (predicate domain)
      (relativeEnds domain point endpoint)).displayed.total.At _ => name.2.value)
      (((intoCompact domain point endpoint proof).thenMap (displayedProof domain point endpoint)).natural entry sub))

theorem liftedArgument_parameter :
    (liftedArgument domain point endpoint proof).thenMap (parameterMap domain point) = Map.identityMap P :=
  Map.equal_of_apply_eq fun _ => rfl

private theorem originalProof_section :
    (decodedAt domain point endpoint proof).term.name.thenMap (originalProof domain point endpoint) =
      over.thenMap (memberProof (identity domain point endpoint) proof.member) := by
  let actual := identity domain point endpoint
  let encode := SmallDisplayedPaths.encodeMap actual.ambient actual.line
  have compare : originalProof domain point endpoint =
      (SignatureLexical.decodedMap over actual.code).value.thenMap ((castTotal actual.code_decodes).thenMap encode) := by
    have equality := cast_reindex over
      (((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose actual.code over).symm)
      actual.code_decodes
    exact (congrArg (fun value => value.thenMap encode) equality).trans
      (congrArg (fun value => value.thenMap ((castTotal actual.code_decodes).thenMap encode)) (decoded_cast over actual.code))
  rw [compare]
  have member : (decodedAt domain point endpoint proof).term.name.thenMap (SignatureLexical.decodedMap over actual.code).value =
      over.thenMap proof.member.term.name := Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads over actual.code
    (over.thenMap proof.member.term.name) (fun parameter => proof.member.atParameter (over.apply parameter)) entry
  exact (congrArg (fun name => name.thenMap ((castTotal actual.code_decodes).thenMap encode)) member).trans
    (congrArg (fun name => over.thenMap (name.thenMap encode)) (cast_section_name actual.code_decodes proof.member).symm)

abbrev nativeArguments :=
  let identity := identity domain point endpoint
  let decoded := cast (congrArg SectionAt identity.code_decodes) proof.member
  identity.arguments decoded.term.name decoded.atParameter

/-- The opened displayed input projects to the entire checked native
argument, including the path coordinate and the reached endpoint. -/
theorem liftedArgument_native :
    (liftedArgument domain point endpoint proof).thenMap (originalArguments domain point) =
      over.thenMap (nativeArguments domain point endpoint proof).identity := by
  apply Map.equal_of_apply_eq
  intro d entry
  refine PointedFamily.Based.equal ?_ ?_
  · exact ((nativeArguments domain point endpoint proof).parameter_at (over.apply entry)).symm
  · let compact := (intoCompact domain point endpoint proof).apply entry
    have read := displayedProof_native_cube domain point endpoint compact
    have selected := congrArg (fun name => name.apply entry) (intoCompact_at domain point endpoint proof)
    have original := congrArg (fun name => (name.apply entry).2.value) (originalProof_section domain point endpoint proof)
    exact read.trans ((congrArg (fun value => ((originalProof domain point endpoint).apply value).2.value) selected).trans original)

private theorem converted {type written : RawTerm} (desired : CheckedCode host over type)
    (original : Reading host over written) (lifted : LiftedMember over desired.code desired.witness host written) :
    host.identity.member original.ordinaryMember = some lifted.member := by
  have accepted := lifted.reads
  unfold Host.atMember at accepted
  rw [original.checked, Option.bind_some, original.erases] at accepted
  exact accepted

/-- Interpret the actual endpoint and path returned by the two
recursive member reads, in the full displayed based context. -/
def readLiftedCall {index : Nat} {rawMethod : RawTerm}
    (resultCode : CheckedCode host over (.variable index))
    (method : LiftedMember over resultCode.code resultCode.witness host rawMethod)
    (endpointRead : Reading host over rawEndpoint) (proofRead : Reading host over rawProof) :
    Option (ConstantCall domain point resultCode method rawEndpoint rawProof) := do
  let reached ← tryLiftAt domain endpointRead
  let path ← tryLiftAt (argumentCode domain point reached) proofRead
  let native := selected domain point resultCode method
  let checked ← (kernelCheck host.identity (sourcePoint domain point) rfl
    native.reading.data native.reading.body native.reading.converted
    (.member endpointRead.ordinaryCode endpointRead.ordinaryMember) (.member proofRead.ordinaryCode proofRead.ordinaryMember)).attach
  let arguments := kernel_member_arguments host.identity point.member native.reading.data native.reading.body native.reading.converted
    endpointRead.ordinaryMember proofRead.ordinaryMember reached.member (converted domain endpointRead reached)
    path.member (converted (argumentCode domain point reached) proofRead path) checked.property
  return ⟨_, Option.bind_eq_some_iff.mpr ⟨_, endpointRead.checked, endpointRead.erases⟩,
    _, Option.bind_eq_some_iff.mpr ⟨_, proofRead.checked, proofRead.erases⟩, checked.val, checked.property,
    liftedArgument domain point reached path, liftedArgument_parameter domain point reached path,
    (liftedArgument_native domain point reached path).trans
      (congrArg (fun name => over.thenMap name.identity) arguments.symm)⟩

abbrev argumentCompact := intoCompact domain point endpoint proof

theorem argument_compact_at :
    (argumentCompact domain point endpoint proof).thenMap (smallIdentityFamily domain point endpoint).family.projection =
      (decodedAt domain point endpoint proof).term.name :=
  intoCompact_at domain point endpoint proof

private theorem cast_keeps_payload {A B : Type u} (same : A = B) (old : A) :
    HEq (cast same old) old := by
  cases same
  rfl

private theorem casted_payload {X : Context.{u}} {a b : Fibrant.{u+1,u} X} (same : a = b)
    (value : Map X a.family.total) {d : Nat} (entry : X.At d) :
    HEq ((show Map X b.family.total from same ▸ value).apply entry).2 (value.apply entry).2 := by
  cases same
  rfl

private theorem reindex_transport_payload {X Y Z : Context.{u}}
    (first : Fibrant.{u+1,u} X) (last : Fibrant.{u+1,u} Y)
    (firstSite : Map Z X) (lastSite : Map Z Y)
    (same : first.reindex firstSite = last.reindex lastSite)
    (value : Map Z first.family.total)
    (over : ∀ {d} (entry : Z.At d), (value.apply entry).1 = firstSite.apply entry)
    {d : Nat} (entry : Z.At d) :
    let located := SignatureKaposiKovacsDisplayedUniverse.liftMap (first.family.reindexLift firstSite)
      (Map.identityMap Z) value over
    let retagged : Map Z (last.reindex lastSite).family.total := same ▸ located
    HEq ((retagged.thenMap (last.family.reindexFamilyMap lastSite).value).apply entry).2 (value.apply entry).2 := by
  let located := SignatureKaposiKovacsDisplayedUniverse.liftMap (first.family.reindexLift firstSite)
    (Map.identityMap Z) value over
  have retained : HEq (located.apply entry).2 (value.apply entry).2 :=
    cast_keeps_payload (congrArg first.family.fibre (over entry)) (value.apply entry).2
  exact (casted_payload same located entry).trans retained

/-- The compact lift retains the exact fibre used in the lexical proof. -/
theorem argument_compact_payload {d : Nat} (entry : P.At d) :
    HEq ((argumentCompact domain point endpoint proof).apply entry).2 (proof.lift.apply entry).2 := by
  let code := argumentCode domain point endpoint
  let prior := relativePredicate over code.code code.witness
  let original := memberInPrefix over code.code proof.member
  let chosen := (SignatureLexical.member over code.code.name (over.thenMap proof.member.term.name)
    (fun param => proof.member.atParameter (over.apply param))).term.name
  exact reindex_transport_payload prior (smallIdentityFamily domain point endpoint) original chosen
    (lift_family domain point endpoint proof) proof.lift
    (fun param => congrArg (fun name => name.apply param) proof.projects) entry

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveJ
