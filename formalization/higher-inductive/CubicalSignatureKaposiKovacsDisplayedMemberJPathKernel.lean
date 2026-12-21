import CubicalSignatureKaposiKovacsDisplayedMemberJDisplaySpecialization

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedNestedMemberMotiveExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Source tryLiftAt)
open SignatureKaposiKovacsDisplayedRecursiveJ (readLiftedCall liftedArgument ConstantCall argumentCode)
open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening)
open SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample (chosenPoint domainInMotive openedPoint)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host domain)

universe u

noncomputable section

section Extract

variable {H : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {type rawStart rawMethod endpoint proof : RawTerm} {index : Nat}
  {domain : CheckedCode H over type}
  {start : LiftedMember over domain.code domain.witness H rawStart}
  {resultCode : CheckedCode H over (.variable index)}
  {method : LiftedMember over resultCode.code resultCode.witness H rawMethod}
  {endpointRead : Reading H over endpoint} {proofRead : Reading H over proof}
  {reached : LiftedMember over domain.code domain.witness H endpoint}
  {call : ConstantCall domain start resultCode method endpoint proof}

theorem readLiftedCall_selected_argument
    (endpointFound : tryLiftAt domain endpointRead = some reached)
    (actual : readLiftedCall domain start resultCode method endpointRead proofRead = some call) :
    ∃ path : LiftedMember over (argumentCode domain start reached).code
        (argumentCode domain start reached).witness H proof,
      tryLiftAt (argumentCode domain start reached) proofRead = some path ∧
        call.argument = liftedArgument domain start reached path := by
  unfold readLiftedCall at actual
  simp only [Option.bind_eq_bind, endpointFound, Option.bind_some] at actual
  obtain ⟨path, found, remaining⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨checked, accepted, remainder⟩ := Option.bind_eq_some_iff.mp remaining
  exact ⟨path, found, (congrArg ConstantCall.argument (Option.some.inj remainder)).symm⟩

end Extract

private abbrev nextScope := opened domain chosenPoint
private abbrev nextErase := eraseOpening domain chosenPoint

theorem nested_call_argument :
    ∃ path : LiftedMember nextErase nestedProofType.code nestedProofType.witness host (.variable 0),
      tryLiftAt nestedProofType boundProof = some path ∧
        nestedCall.argument = liftedArgument domainInMotive innerStart openedPoint path :=
  readLiftedCall_selected_argument reached_reads nested_call_reads

def selectedBound : Source boundProof nestedProofType.code (Map.identityMap nextScope.total) :=
  ⟨bound_proof_native_type⟩

theorem selected_bound_member (path : LiftedMember nextErase nestedProofType.code nestedProofType.witness host (.variable 0)) :
    path.member = selectedBound.member := by
  have actual := path.reads
  unfold Host.atMember at actual
  rw (config := { transparency := .default }) [boundProof.checked, Option.bind_some, boundProof.erases] at actual
  exact Option.some.inj (actual.symm.trans selectedBound.converted)

private def localDecoded (member : SignatureSurface.MemberAt nestedProofType.code.name) :=
  SignatureLexical.member nextErase nestedProofType.code.name (nextErase.thenMap member.term.name)
    (fun entry => member.atParameter (nextErase.apply entry))

theorem selected_bound_decoding (path : LiftedMember nextErase nestedProofType.code nestedProofType.witness host (.variable 0)) :
    (localDecoded path.member).term.name = selectedProof :=
  (congrArg (fun member => (localDecoded member).term.name) (selected_bound_member path)).trans rfl

open SignatureKaposiKovacsDisplayedRecursiveJ (argumentCompact argument_compact_at)
open SignatureKaposiKovacsDisplayedSmallIdentity (smallIdentityFamily displayedProof)
open SignatureKaposiKovacsDisplayedProofMotive (displayedOpening)

abbrev KeptPath := LiftedMember nextErase nestedProofType.code nestedProofType.witness host (.variable 0)

theorem nested_selected_compact_at (path : KeptPath) :
    (argumentCompact domainInMotive innerStart openedPoint path).thenMap
      (smallIdentityFamily domainInMotive innerStart openedPoint).family.projection = selectedProof :=
  (argument_compact_at domainInMotive innerStart openedPoint path).trans (selected_bound_decoding path)


end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedNestedMemberMotiveExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMemberJPathSpecialization

open SignatureIdentityCompiler (Context)
open BoundSides (CubeSub)
open BasedIdentity (PointedFamily)
open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening displayedOpening)
open SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample (chosenPoint domainInMotive openedPoint)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host domain call)
open SignatureKaposiKovacsDisplayedDerivedJ (displayedPointed)
open SignatureKaposiKovacsDisplayedNestedMemberMotiveExample
  (KeptPath innerStart nestedCall nested_call_argument boundProof nestedProofType nested_selected_compact_at
    beforeLine afterLine oldFrame oldSelection targetLine relativeSelected backAmbient predicateProjection
    selectedProof oldPredicate nextPredicate predicate_reindex selected_cube selected_faces)
open SignatureKaposiKovacsDisplayedRecursiveJ (argumentCompact argument_compact_payload liftedArgument)
open SignatureKaposiKovacsDisplayedSmallIdentity (smallIdentityFamily displayedProof displayedProof_reads relativeProof)
open SignatureKaposiKovacsDisplayedMemberJDisplaySpecialization (memberDisplayedChange transport_compact_cube)
open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAt try_lift_payload)

universe u

noncomputable section

private def atParameter {X Y : Context.{u}} {family : Fibrant.{u+1,u} X}
    {line : PathLine Y family.family.projection} {d : Nat} {first next : Y.At d}
    (same : first = next) (member : SmallDisplayedPaths.Member family line first) :
    SmallDisplayedPaths.Member family line next :=
  same ▸ member

private theorem parameter_payload {X Y : Context.{u}} {family : Fibrant.{u+1,u} X}
    {line : PathLine Y family.family.projection} {d : Nat} {first next : Y.At d}
    (same : first = next) (member : SmallDisplayedPaths.Member family line first) :
    HEq (atParameter same member) member := by
  cases same
  rfl

private theorem parameter_cube {X Y : Context.{u}} {family : Fibrant.{u+1,u} X}
    {line : PathLine Y family.family.projection} {d : Nat} {first next : Y.At d}
    (same : first = next) (member : SmallDisplayedPaths.Member family line first) :
    (⟨line.line next, (atParameter same member).val⟩ : family.family.total.At (d+1)) =
      ⟨line.line first, member.val⟩ := by
  cases same
  rfl

private def selectedMember {X Y Z : Context.{u}} (family : Fibrant.{u+1,u} X)
    (line : PathLine Y family.family.projection) (selection : Map Z Y)
    {d : Nat} (entry : Z.At d) (sample : (SmallDisplayedPaths.fibrant family line).family.total.At d)
    (atSelection : sample.1 = selection.apply entry) :
    SmallDisplayedPaths.Member family (line.precompose selection) entry :=
  atParameter (line := line) atSelection sample.2

private theorem selected_member_payload {X Y Z : Context.{u}} (family : Fibrant.{u+1,u} X)
    (line : PathLine Y family.family.projection) (selection : Map Z Y)
    {d : Nat} (entry : Z.At d) (sample : (SmallDisplayedPaths.fibrant family line).family.total.At d)
    (atSelection : sample.1 = selection.apply entry) :
    HEq (selectedMember family line selection entry sample atSelection) sample.2 :=
  parameter_payload (line := line) atSelection sample.2

private theorem selected_member_cube {X Y Z : Context.{u}} (family : Fibrant.{u+1,u} X)
    (line : PathLine Y family.family.projection) (selection : Map Z Y)
    {d : Nat} (entry : Z.At d) (sample : (SmallDisplayedPaths.fibrant family line).family.total.At d)
    (atSelection : sample.1 = selection.apply entry) :
    (⟨(line.precompose selection).line entry, (selectedMember family line selection entry sample atSelection).val⟩ :
      family.family.total.At (d+1)) = ((SmallDisplayedPaths.encodeMap family line).apply sample).2.value :=
  parameter_cube (line := line) atSelection sample.2

private theorem decoded_cube {X Y : Context.{u}} (family : Fibrant.{u+1,u} X)
    (line : PathLine Y family.family.projection) {d : Nat} (value : line.displayed.total.At d) :
    ((SmallDisplayedPaths.encodeMap family line).apply ((SmallDisplayedPaths.decodeMap family line).apply value)).2.value =
      value.2.value :=
  congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode (family := family) value.2)

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead Reading)
open SignatureKaposiKovacsDisplayedBetaReading (Frame localMember)

section RetainedFrame

variable {H : Host.{u}} {scope : Scope.{u}} {Z : Context.{u}} {over : Map Z scope.total}
  {source : RawTerm} {native : CoreRead H scope source} (frame : Frame.{u,u+1} native over)

private abbrev frameSelection := (localMember native over).term.name
private abbrev frameLine := frame.line.precompose frameSelection

private theorem frame_parameter {d : Nat} (entry : Z.At d) :
    (frame.compactPath.apply entry).1 = frameSelection.apply entry :=
  congrArg (fun name => name.apply entry) frame.compact_projects

private def frameMember {d : Nat} (entry : Z.At d) :
    SmallDisplayedPaths.Member frame.motive (frameLine frame) entry :=
  selectedMember frame.motive frame.line frameSelection entry (frame.compactPath.apply entry) (frame_parameter frame entry)

private theorem frame_payload {d : Nat} (entry : Z.At d) :
    HEq (frameMember frame entry) (frame.reading.displayed.apply entry).2 :=
  (selected_member_payload frame.motive frame.line frameSelection entry (frame.compactPath.apply entry)
    (frame_parameter frame entry)).trans (frame.reading_payload entry).symm

private theorem frame_cube {d : Nat} (entry : Z.At d) :
    (⟨(frameLine frame).line entry, (frameMember frame entry).val⟩ : frame.motive.family.total.At (d+1)) =
      (frame.path.apply entry).2.value :=
  (selected_member_cube frame.motive frame.line frameSelection entry (frame.compactPath.apply entry)
    (frame_parameter frame entry)).trans (decoded_cube frame.motive frame.line (frame.path.apply entry))

end RetainedFrame

private abbrev E := displayedOpening domain chosenPoint
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedRecursiveJ (argumentCode)

private theorem argument_cube {H : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
    {type first next proof : RawTerm}
    (code : CheckedCode H over type) (start : LiftedMember over code.code code.witness H first)
    (finish : LiftedMember over code.code code.witness H next)
    (path : LiftedMember over (argumentCode code start finish).code (argumentCode code start finish).witness H proof)
    {d : Nat} (entry : P.At d) :
    ((liftedArgument code start finish path).apply entry).path =
      ((displayedProof code start finish).apply ((argumentCompact code start finish path).apply entry)).2.value :=
  rfl

open SignatureKaposiKovacsDisplayedSmallIdentity (relativeLine relativeEnds decodedProof predicate)
open SignatureKaposiKovacsDisplayedRules (overLine)

section SelectedArgument

variable {H : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {type first next proof : RawTerm}
  (code : CheckedCode H over type) (start : LiftedMember over code.code code.witness H first)
  (finish : LiftedMember over code.code code.witness H next)
  (path : LiftedMember over (argumentCode code start finish).code (argumentCode code start finish).witness H proof)
  (nativeRead : Map P (decodedProof code start finish).family.total)
  (picked : (argumentCompact code start finish path).thenMap (smallIdentityFamily code start finish).family.projection = nativeRead)

private abbrev argumentLine := overLine (relativeLine code start finish) (predicate code) (relativeEnds code start finish)
private abbrev pathSelection := nativeRead.thenMap (relativeProof code start finish)

private def argumentSample {d : Nat} (entry : P.At d) :
    (SmallDisplayedPaths.fibrant (predicate code) (argumentLine code start finish)).family.total.At d :=
  ((SmallDisplayedPaths.fibrant (predicate code) (argumentLine code start finish)).family.reindexFamilyMap
    (relativeProof code start finish)).value.apply ((argumentCompact code start finish path).apply entry)

include picked in
private theorem argument_selection {d : Nat} (entry : P.At d) :
    (argumentSample code start finish path entry).1 = (pathSelection code start finish nativeRead).apply entry :=
  congrArg (relativeProof code start finish).apply (congrArg (fun name => name.apply entry) picked)

private def argumentMember {d : Nat} (entry : P.At d) :
    SmallDisplayedPaths.Member (predicate code)
      ((argumentLine code start finish).precompose (pathSelection code start finish nativeRead)) entry :=
  selectedMember (predicate code) (argumentLine code start finish) (pathSelection code start finish nativeRead)
    entry (argumentSample code start finish path entry) (argument_selection code start finish path nativeRead picked entry)

private theorem reindex_keeps_payload {X Y Z V : Context.{u}} (family : Fibrant.{u+1,u} X)
    (line : PathLine Y family.family.projection) (pull : Map Z Y) (selection : Map V Y)
    {d : Nat} (entry : V.At d) (sample : ((SmallDisplayedPaths.fibrant family line).family.reindex pull).total.At d)
    (atSelection : pull.apply sample.1 = selection.apply entry) :
    HEq (selectedMember family line selection entry
      (((SmallDisplayedPaths.fibrant family line).family.reindexFamilyMap pull).value.apply sample) atSelection) sample.2 :=
  selected_member_payload family line selection entry
    (((SmallDisplayedPaths.fibrant family line).family.reindexFamilyMap pull).value.apply sample) atSelection

private abbrev argument_member_payload {d : Nat} (entry : P.At d) :=
  reindex_keeps_payload (predicate code) (argumentLine code start finish) (relativeProof code start finish)
    (pathSelection code start finish nativeRead) entry ((argumentCompact code start finish path).apply entry)
    (argument_selection code start finish path nativeRead picked entry)

private theorem argument_member_cube {d : Nat} (entry : P.At d) :
    (⟨((argumentLine code start finish).precompose (pathSelection code start finish nativeRead)).line entry,
        (argumentMember code start finish path nativeRead picked entry).val⟩ : (predicate code).family.total.At (d+1)) =
      ((liftedArgument code start finish path).apply entry).path := by
  let compact := (argumentCompact code start finish path).apply entry
  have shown := congrArg (fun (name : (argumentLine code start finish).displayed.total.At d) => name.2.value)
    (displayedProof_reads code start finish compact)
  exact (selected_member_cube (predicate code) (argumentLine code start finish) (pathSelection code start finish nativeRead)
    entry (argumentSample code start finish path entry) (argument_selection code start finish path nativeRead picked entry)).trans
    (shown.symm.trans (argument_cube code start finish path entry).symm)

end SelectedArgument

private theorem projection_agrees :
    memberDisplayedChange.values.value = predicateProjection.value := rfl

open SignatureKaposiKovacsDisplayedPathOverChange (ambientMap)

private theorem compare_retained_cubes {X Y Z : Context.{u}}
    (old : Fibrant.{u+1,u} X) (next : Fibrant.{u+1,u} Y) (ambient : Map Y X)
    (family : old.reindex ambient = next)
    (left : PathLine Z old.family.projection) (right : PathLine Z next.family.projection)
    (cubes : ∀ {d} (entry : Z.At d), ambient.apply (right.line entry) = left.line entry)
    (faces : ∀ {d} (entry : Z.At d) (side : Bool),
      (ambientMap old next ambient family).value.apply ((right.endpoint side).apply entry) =
        (left.endpoint side).apply entry)
    {d : Nat} (entry : Z.At d) (first : SmallDisplayedPaths.Member old left entry)
    (second : SmallDisplayedPaths.Member next right entry)
    {A B C : Type u} (shown : A) (lifted : B) (original : C)
    (firstPayload : HEq first original) (secondPayload : HEq second shown)
    (compactPayload : HEq shown lifted) (lexicalPayload : HEq lifted original)
    (firstCube : old.family.total.At (d+1)) (nextCube : next.family.total.At (d+1))
    (firstValue : ⟨left.line entry, first.val⟩ = firstCube)
    (nextValue : ⟨right.line entry, second.val⟩ = nextCube) :
    (ambientMap old next ambient family).value.apply nextCube = firstCube := by
  have same := firstPayload.trans ((secondPayload.trans (compactPayload.trans lexicalPayload)).symm)
  exact (congrArg (ambientMap old next ambient family).value.apply nextValue.symm).trans
    ((transport_compact_cube old next ambient family left right cubes faces entry first second same).trans firstValue)

open SignatureKaposiKovacsDisplayedSmallIdentity (relativeAmbient)
open SignatureKaposiKovacsDisplayedProofMotive (coreProof)

private theorem project_frame_argument {H : Host.{u}} {oldScope nextScope : Scope.{u}}
    {Z : Context.{u}} {oldErase : Map Z oldScope.total} {nextErase : Map Z nextScope.total}
    {oldSource : RawTerm} {oldNative : CoreRead H oldScope oldSource}
    (frame : Frame.{u,u+1} oldNative oldErase)
    {type first next proof : RawTerm} (code : CheckedCode H nextErase type)
    (start : LiftedMember nextErase code.code code.witness H first)
    (finish : LiftedMember nextErase code.code code.witness H next)
    (path : LiftedMember nextErase (argumentCode code start finish).code (argumentCode code start finish).witness H proof)
    (nativeRead : Map Z (decodedProof code start finish).family.total)
    (picked : (argumentCompact code start finish path).thenMap (smallIdentityFamily code start finish).family.projection = nativeRead)
    (ambient : Map (relativeAmbient nextErase code.code).family.total frame.site)
    (family : frame.motive.reindex ambient = predicate code)
    (cubes : ∀ {d} (entry : Z.At d),
      ambient.apply (((argumentLine code start finish).precompose (pathSelection code start finish nativeRead)).line entry) =
        (frameLine frame).line entry)
    (faces : ∀ {d} (entry : Z.At d) (side : Bool),
      (ambientMap frame.motive (predicate code) ambient family).value.apply
        ((((argumentLine code start finish).precompose (pathSelection code start finish nativeRead)).endpoint side).apply entry) =
          ((frameLine frame).endpoint side).apply entry)
    {d : Nat} (entry : Z.At d)
    (retained : HEq (path.lift.apply entry).2 (frame.reading.displayed.apply entry).2) :
    (ambientMap frame.motive (predicate code) ambient family).value.apply
      ((liftedArgument code start finish path).apply entry).path = (frame.path.apply entry).2.value :=
  compare_retained_cubes frame.motive (predicate code) ambient family (frameLine frame)
    ((argumentLine code start finish).precompose (pathSelection code start finish nativeRead)) cubes faces
    entry (frameMember frame entry) (argumentMember code start finish path nativeRead picked entry)
    ((argumentCompact code start finish path).apply entry).2 (path.lift.apply entry).2 (frame.reading.displayed.apply entry).2
    (frame_payload frame entry) (argument_member_payload code start finish path nativeRead picked entry)
    (argument_compact_payload code start finish path entry) retained
    (frame.path.apply entry).2.value ((liftedArgument code start finish path).apply entry).path
    (frame_cube frame entry) (argument_member_cube code start finish path nativeRead picked entry)

private theorem project_recorded_frame {H : Host.{u}} {scope : Scope.{u}} {Z : Context.{u}} {over : Map Z scope.total}
    {type first next proof : RawTerm} {oldNative : CoreRead H scope proof}
    (frame : Frame.{u,u+1} oldNative over) (code : CheckedCode H over type)
    (start : LiftedMember over code.code code.witness H first)
    (finish : LiftedMember over code.code code.witness H next)
    (path : LiftedMember over (argumentCode code start finish).code (argumentCode code start finish).witness H proof)
    (nativeRead : Map Z (decodedProof code start finish).family.total)
    (picked : (argumentCompact code start finish path).thenMap (smallIdentityFamily code start finish).family.projection = nativeRead)
    (ambient : Map (relativeAmbient over code.code).family.total frame.site)
    (family : frame.motive.reindex ambient = predicate code)
    (cubes : ∀ {d} (entry : Z.At d),
      ambient.apply (((argumentLine code start finish).precompose (pathSelection code start finish nativeRead)).line entry) =
        (frameLine frame).line entry)
    (faces : ∀ {d} (entry : Z.At d) (side : Bool),
      (ambientMap frame.motive (predicate code) ambient family).value.apply
        ((((argumentLine code start finish).precompose (pathSelection code start finish nativeRead)).endpoint side).apply entry) =
          ((frameLine frame).endpoint side).apply entry)
    (projection : Map (predicate code).family.total frame.motive.family.total)
    (compares : (ambientMap frame.motive (predicate code) ambient family).value = projection)
    (reading : Reading H over proof) (same : reading = frame.reading)
    (found : tryLiftAt (argumentCode code start finish) reading = some path)
    {d : Nat} (entry : Z.At d) (value : frame.motive.family.total.At (d+1))
    (cube : (frame.path.apply entry).2.value = value) :
    projection.apply ((liftedArgument code start finish path).apply entry).path = value := by
  subst reading
  subst projection
  exact (project_frame_argument frame code start finish path nativeRead picked ambient family cubes faces entry
    (try_lift_payload frame.reading (argumentCode code start finish) found entry)).trans cube

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev bound_frame_projection (path : KeptPath) :=
  project_recorded_frame
    (H := host) (scope := opened domain chosenPoint) (Z := E) (over := eraseOpening domain chosenPoint)
    (oldNative := coreProof domain chosenPoint) oldFrame domainInMotive innerStart openedPoint path
    selectedProof (nested_selected_compact_at path) backAmbient.value

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev bound_frame_families (path : KeptPath) :=
  bound_frame_projection path predicate_reindex

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev bound_frame_cubes (path : KeptPath) :=
  bound_frame_families path selected_cube

private abbrev bound_frame_faces (path : KeptPath) := bound_frame_cubes path selected_faces

open SignatureKaposiKovacsDisplayedProofMotive (proof_reading_whole)

private theorem frame_path_reads {d : Nat} (entry : E.At d) :
    (oldFrame.path.apply entry).2.value = entry.path :=
  ((congrArg (fun name => (name.apply entry).2.value) oldFrame.encoded_exact).symm).trans
    (proof_reading_whole domain chosenPoint entry)

private theorem bound_projection_reads :
    (ambientMap oldFrame.motive (predicate domainInMotive) backAmbient.value predicate_reindex).value =
      predicateProjection.value := rfl

private theorem bound_proof_replayed : boundProof = oldFrame.reading := rfl

private theorem displayed_frame_projection :
    (ambientMap oldFrame.motive (predicate domainInMotive) backAmbient.value predicate_reindex).value =
      memberDisplayedChange.values.value :=
  bound_projection_reads.trans projection_agrees.symm

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev bound_frame_display (path : KeptPath) :=
  bound_frame_faces path memberDisplayedChange.values.value displayed_frame_projection

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev bound_frame_read (path : KeptPath) :=
  bound_frame_display path boundProof bound_proof_replayed

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev bound_frame_kept (path : KeptPath) (kept : tryLiftAt nestedProofType boundProof = some path)
    {d : Nat} (entry : E.At d) :=
  bound_frame_read path kept (d := d) entry

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev bound_frame_cube {path : KeptPath}
    (kept : tryLiftAt nestedProofType boundProof = some path)
    {d : Nat} (entry : E.At d) :=
  bound_frame_kept path kept entry (oldFrame.path.apply entry).2.value rfl

abbrev lifted_path_at {path : KeptPath}
    (kept : tryLiftAt nestedProofType boundProof = some path)
    {d : Nat} (entry : E.At d) :=
  (bound_frame_cube kept entry).trans (frame_path_reads entry)

open BasedIdentity (PointedMap)

theorem based_transport_to_identity {X Y : Context.{u}}
    {first : PointedFamily.{u+1,u+1} X} {last : PointedFamily.{u+1,u+1} Y}
    {change : Map X Y} (ambient : PointedMap first last change)
    (argument : Map last.based first.based)
    (parameters : ∀ {d : Nat} (entry : last.based.At d), change.apply (argument.apply entry).parameter = entry.parameter)
    (paths : ∀ {d : Nat} (entry : last.based.At d), ambient.values.value.apply (argument.apply entry).path = entry.path) :
    argument.thenMap ambient.basedMap = Map.identityMap last.based := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact PointedFamily.Based.equal (parameters entry) (paths entry)

private theorem project_recorded_pointed {H : Host.{u}} {scope : Scope.{u}} {Z : Context.{u}} {over : Map Z scope.total}
    {type first next proof : RawTerm} {oldNative : CoreRead H scope proof}
    (frame : Frame.{u,u+1} oldNative over) (code : CheckedCode H over type)
    (start : LiftedMember over code.code code.witness H first)
    (finish : LiftedMember over code.code code.witness H next)
    (path : LiftedMember over (argumentCode code start finish).code (argumentCode code start finish).witness H proof)
    (nativeRead : Map Z (decodedProof code start finish).family.total)
    (picked : (argumentCompact code start finish path).thenMap (smallIdentityFamily code start finish).family.projection = nativeRead)
    (ambient : Map (relativeAmbient over code.code).family.total frame.site)
    (family : frame.motive.reindex ambient = predicate code)
    (cubes : ∀ {d} (entry : Z.At d),
      ambient.apply (((argumentLine code start finish).precompose (pathSelection code start finish nativeRead)).line entry) =
        (frameLine frame).line entry)
    (faces : ∀ {d} (entry : Z.At d) (side : Bool),
      (ambientMap frame.motive (predicate code) ambient family).value.apply
        ((((argumentLine code start finish).precompose (pathSelection code start finish nativeRead)).endpoint side).apply entry) =
          ((frameLine frame).endpoint side).apply entry)
    (target : Context.{u}) (carrier : frame.motive.family.total = target)
    (projection : Map (displayedPointed code start).total target)
    (compares : cast (congrArg (fun total => Map (displayedPointed code start).total total) carrier)
      (ambientMap frame.motive (predicate code) ambient family).value = projection)
    (input : Map Z (displayedPointed code start).based) (inputReads : input = liftedArgument code start finish path)
    (reading : Reading H over proof) (same : reading = frame.reading)
    (found : tryLiftAt (argumentCode code start finish) reading = some path)
    {d : Nat} (entry : Z.At d) (value : target.At (d+1))
    (cube : cast (congrArg (fun total => total.At (d+1)) carrier) (frame.path.apply entry).2.value = value) :
    projection.apply (input.apply entry).path = value := by
  cases carrier
  subst input
  exact project_recorded_frame frame code start finish path nativeRead picked ambient family cubes faces projection
    compares reading same found entry value cube

open SignatureKaposiKovacsDisplayedProofMotive (proofFrame)

private abbrev frame_carrier {H : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
    {source point : RawTerm} (code : CheckedCode H over source)
    (selected : LiftedMember over code.code code.witness H point) :
    (proofFrame code selected).motive.family.total = (displayedPointed code selected).total := rfl

/-- Use the actual selected argument in the original opened scope. -/
abbrev canonicalArgument (path : KeptPath) :=
  @liftedArgument host (opened domain chosenPoint) (displayedOpening domain chosenPoint) (eraseOpening domain chosenPoint)
    (.variable 3) (.variable 2) (.variable 1) (.variable 0) domainInMotive innerStart openedPoint path

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev canonical_frame (path : KeptPath) :=
  project_recorded_pointed (H := host) (scope := opened domain chosenPoint)
    (Z := displayedOpening domain chosenPoint) (over := eraseOpening domain chosenPoint)
    (oldNative := coreProof domain chosenPoint) oldFrame domainInMotive innerStart openedPoint path
      selectedProof (nested_selected_compact_at path) backAmbient.value

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev canonical_families (path : KeptPath) :=
  canonical_frame path predicate_reindex

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev canonical_cubes (path : KeptPath) :=
  canonical_families path selected_cube

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev canonical_faces (path : KeptPath) :=
  canonical_cubes path selected_faces

private theorem casted_frame_projection :
    cast (congrArg (fun total => Map (displayedPointed domainInMotive innerStart).total total)
      (frame_carrier domain chosenPoint))
      (ambientMap oldFrame.motive (predicate domainInMotive) backAmbient.value predicate_reindex).value =
        memberDisplayedChange.values.value :=
  (congrArg
    (cast (congrArg (fun total => Map (displayedPointed domainInMotive innerStart).total total)
      (frame_carrier domain chosenPoint))) displayed_frame_projection).trans rfl

private theorem casted_frame_cube {d : Nat} (entry : (displayedOpening domain chosenPoint).At d) :
    cast (congrArg (fun total => total.At (d+1)) (frame_carrier domain chosenPoint))
      (oldFrame.path.apply entry).2.value = entry.path :=
  (congrArg (cast (congrArg (fun total => total.At (d+1)) (frame_carrier domain chosenPoint)))
    (frame_path_reads entry)).trans rfl

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev canonical_display (path : KeptPath) :=
  canonical_faces path (displayedPointed domain chosenPoint).total (frame_carrier domain chosenPoint)
    memberDisplayedChange.values.value casted_frame_projection

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev canonical_read (path : KeptPath) :=
  canonical_display path (canonicalArgument path) rfl boundProof bound_proof_replayed

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private abbrev canonical_kept (path : KeptPath) (kept : tryLiftAt nestedProofType boundProof = some path)
    {d : Nat} (entry : (displayedOpening domain chosenPoint).At d) :=
  canonical_read path kept (d := d) entry

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- State the exact projected cube at the original pointed carrier. -/
abbrev canonical_lifted_path_at {path : KeptPath}
    (kept : tryLiftAt nestedProofType boundProof = some path) {d : Nat} (entry : (displayedOpening domain chosenPoint).At d) :=
  canonical_kept path kept entry entry.path (casted_frame_cube entry)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMemberJPathSpecialization
