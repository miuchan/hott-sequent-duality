import CubicalSignatureKaposiKovacsDisplayedIdentityCompatibility
import CubicalSignatureKaposiKovacsDisplayedGeneralMotiveJ

namespace NatCubical.Glue.Sections

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (tryLiftAt tryLiftAtCompatible tryLiftAt_eq_byCode tryLiftAtCompatible_eq_byCode tryLiftAtCompatible_exact)
open SignatureKaposiKovacsDisplayedRecursiveJ (argumentCode liftedArgument)
open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening)
open SignatureKaposiKovacsDisplayedScopedEvaluation (CompatibleMember)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}

theorem SignatureKaposiKovacsDisplayedScopedEvaluation.CompatibleMember.compatible_reads
    {type source : RawTerm} {domain : CheckedCode host over type} {member : Reading host over source}
    (accepted : CompatibleMember domain member) : tryLiftAtCompatible domain member = some accepted.lifted :=
  tryLiftAtCompatible_exact domain member accepted.converted accepted.display

theorem SignatureKaposiKovacsDisplayedScopedEvaluation.CompatibleMember.of_compatible_read
    {type source : RawTerm} {domain : CheckedCode host over type} {member : Reading host over source}
    {value : LiftedMember over domain.code domain.witness host source}
    (found : tryLiftAtCompatible domain member = some value) : ∃ accepted : CompatibleMember domain member, value = accepted.lifted :=
  CompatibleMember.of_read (((tryLiftAt_eq_byCode domain member).trans (tryLiftAtCompatible_eq_byCode domain member).symm).trans found)

private theorem compatible_unique {type source : RawTerm} {domain : CheckedCode host over type}
    {value : Reading host over source} (first next : CompatibleMember domain value) : first = next := by
  rcases first with ⟨⟨first⟩, firstDisplay⟩
  rcases next with ⟨⟨next⟩, nextDisplay⟩
  rfl

namespace SignatureKaposiKovacsDisplayedGeneralMotive

variable {type start endpoint proof : RawTerm} {domain : CheckedCode host over type}
  (point : LiftedMember over domain.code domain.witness host start)
  (reached : Reading host over endpoint) (path : Reading host over proof)

/-- A member proof is checked at the identity type formed from the chosen
    lifted endpoint. The two conditions specify the whole opened argument. -/
structure Arguments where
  endpoint : CompatibleMember domain reached
  proof : CompatibleMember (argumentCode domain point endpoint.lifted) path

private theorem arguments_unique (first next : Arguments point reached path) : first = next := by
  rcases first with ⟨firstEndpoint, firstProof⟩
  rcases next with ⟨nextEndpoint, nextProof⟩
  cases compatible_unique firstEndpoint nextEndpoint
  cases compatible_unique firstProof nextProof
  rfl

namespace Checked

variable {point reached path}
  {motive methodSource : RawTerm} {body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) motive}
  {method : Reading host over methodSource} (selected : Checked domain point body method)

set_option maxHeartbeats 1600000 in
/-- Inversion identifies the argument actually consumed by the displayed
    eliminator, including all its proof coordinates. -/
theorem readJCall_argument {result : Checked.JCall selected endpoint proof}
    (found : selected.readJCall reached path = some result) :
    ∃ args : Arguments point reached path,
      result.argument = liftedArgument domain point args.endpoint.lifted args.proof.lifted := by
  unfold Checked.readJCall at found
  simp only [Option.bind_eq_bind] at found
  obtain ⟨reachedLift, endpointRead, tail⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨endpointFits, rfl⟩ := CompatibleMember.of_compatible_read endpointRead
  obtain ⟨pathLift, pathRead, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨proofFits, rfl⟩ := CompatibleMember.of_compatible_read pathRead
  obtain ⟨native, _, computed⟩ := Option.bind_eq_some_iff.mp tail
  simp only [Option.pure_def] at computed
  let actual : Arguments point reached path := ⟨endpointFits, proofFits⟩
  refine ⟨actual, ?_⟩
  have output := congrArg (fun call : Checked.JCall selected endpoint proof => call.argument) (Option.some.inj computed)
  change liftedArgument domain point endpointFits.lifted proofFits.lifted = result.argument at output
  change result.argument = liftedArgument domain point endpointFits.lifted proofFits.lifted
  exact output.symm

set_option maxHeartbeats 1200000 in
theorem readJCall_isSome_iff : (selected.readJCall reached path).isSome ↔ Nonempty (Arguments point reached path) := by
  constructor
  · intro accepted
    obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨args, _⟩ := selected.readJCall_argument found
    exact ⟨args⟩
  · rintro ⟨args⟩
    have accepted := selected.read_j_accepts reached path (reached := args.endpoint.lifted) (path := args.proof.lifted)
      args.endpoint.compatible_reads args.proof.compatible_reads
    simpa only [Checked.readJ, Option.isSome_map] using accepted

private theorem calls_agree {first next : Checked.JCall selected endpoint proof}
    (same : first.argument = next.argument) : first = next := by
  rcases first with ⟨firstEndpoint, firstEndpointRead, firstProof, firstProofRead, firstResult, firstAccept, firstArgument, firstReads⟩
  rcases next with ⟨nextEndpoint, nextEndpointRead, nextProof, nextProofRead, nextResult, nextAccept, nextArgument, nextReads⟩
  cases Option.some.inj (firstEndpointRead.symm.trans nextEndpointRead)
  cases Option.some.inj (firstProofRead.symm.trans nextProofRead)
  cases Option.some.inj (firstAccept.symm.trans nextAccept)
  cases same
  rfl

/-- A checked native call replays exactly when its whole displayed
    substitution is the one specified by the two compatible inputs. -/
theorem readJCall_eq_some_iff (value : Checked.JCall selected endpoint proof) :
    selected.readJCall reached path = some value ↔
      ∃ args : Arguments point reached path,
        value.argument = liftedArgument domain point args.endpoint.lifted args.proof.lifted := by
  constructor
  · exact selected.readJCall_argument
  · rintro ⟨args, supplied⟩
    obtain ⟨actual, read⟩ := Option.isSome_iff_exists.mp (selected.readJCall_isSome_iff.mpr ⟨args⟩)
    obtain ⟨used, observed⟩ := selected.readJCall_argument read
    cases arguments_unique point reached path args used
    exact read.trans (congrArg some (selected.calls_agree (observed.trans supplied.symm)))

end Checked

variable {point reached path}
  {motive methodSource : RawTerm} {body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) motive}
  {method : Reading host over methodSource}

/-- The generic member-J rule accepts exactly when the actual method
    checks at reflexivity and both dependent arguments have compatible displays. -/
theorem readJ_isSome_iff : (readJ domain point body method reached path).isSome ↔
    Nonempty (Checked domain point body method) ∧ Nonempty (Arguments point reached path) := by
  constructor
  · intro accepted
    obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨selected, _, accepted⟩ := Option.bind_eq_some_iff.mp found
    refine ⟨⟨selected⟩, selected.readJCall_isSome_iff.mp ?_⟩
    have computed := Option.isSome_of_eq_some accepted
    simpa only [Checked.readJ, Option.isSome_map] using computed
  · rintro ⟨⟨selected⟩, ⟨args⟩⟩
    rw [read_j_replays _ _ _ _ _ _ selected]
    simpa only [Checked.readJ, Option.isSome_map] using (selected.readJCall_isSome_iff.mpr ⟨args⟩)

theorem readJ_eq_some_iff (value : Reading host over (.memberJ type start motive methodSource endpoint proof)) :
    readJ domain point body method reached path = some value ↔
      ∃ (selected : Checked domain point body method) (call : Checked.JCall selected endpoint proof)
        (args : Arguments point reached path),
        call.argument = liftedArgument domain point args.endpoint.lifted args.proof.lifted ∧ call.reading = value := by
  constructor
  · intro found
    obtain ⟨selected, _, continued⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨call, callRead, rfl⟩ := Option.map_eq_some_iff.mp continued
    obtain ⟨args, same⟩ := selected.readJCall_argument callRead
    exact ⟨selected, call, args, same, rfl⟩
  · rintro ⟨selected, call, args, same, rfl⟩
    rw [read_j_replays _ _ _ _ _ _ selected]
    unfold Checked.readJ
    rw [(selected.readJCall_eq_some_iff call).mpr ⟨args, same⟩]
    rfl

theorem readBeta_eq_some_iff (value : Reading host over (.memberBeta type start motive methodSource)) :
    readBeta domain point body method = some value ↔
      ∃ selected : Checked domain point body method, selected.beta = value := by
  constructor
  · intro accepted
    obtain ⟨selected, _, returns⟩ := Option.map_eq_some_iff.mp accepted
    exact ⟨selected, returns⟩
  · rintro ⟨selected, rfl⟩
    exact read_beta_replays _ _ _ _ selected

end SignatureKaposiKovacsDisplayedGeneralMotive

namespace SignatureKaposiKovacsDisplayedScopedEvaluation

open SignatureKaposiKovacsDisplayedGeneralMotive (Checked Arguments readJ readJ_isSome_iff readJ_eq_some_iff readBeta_eq_some_iff)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback readMemberBeta evaluate_member_beta_hook)

variable (reader : Reader host over) (readBody : BodyReader host)
  {type start motive methodSource endpoint proof : RawTerm} {domain : CheckedCode host over type}
  (center : Reading host over start) (method : Reading host over methodSource)
  (reached : Reading host over endpoint) (path : Reading host over proof)

/-- The scoped rule takes the motive from the actual opened reader. Its
    other conditions are typed comparisons at independently selected values. -/
theorem memberCalls_isSome_iff :
    (memberCalls reader readBody domain center method motive (fun _ => some reached) (fun _ => some path)).isSome ↔
      ∃ (point : CompatibleMember domain center)
        (body : CheckedCode host (scope := opened domain point.lifted) (eraseOpening domain point.lifted) motive),
        readBody (reader.openMember domain point.lifted) motive = some body ∧
          Nonempty (Checked domain point.lifted body method) ∧ Nonempty (Arguments point.lifted reached path) := by
  constructor
  · intro accepted
    obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp accepted
    unfold memberCalls at found
    simp only [Option.bind_eq_bind] at found
    obtain ⟨lifted, pointReads, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨point, rfl⟩ := CompatibleMember.of_compatible_read pointReads
    obtain ⟨body, openedReads, tail⟩ := Option.bind_eq_some_iff.mp found
    simp only [Option.bind_some] at tail
    exact ⟨point, body, openedReads, readJ_isSome_iff.mp (Option.isSome_of_eq_some tail)⟩
  · rintro ⟨point, body, openedReads, methodReads⟩
    unfold memberCalls
    simp only [Option.bind_eq_bind, point.compatible_reads, Option.bind_some, openedReads]
    exact readJ_isSome_iff.mpr methodReads

theorem memberCalls_eq_some_iff (value : Reading host over (.memberJ type start motive methodSource endpoint proof)) :
    memberCalls reader readBody domain center method motive (fun _ => some reached) (fun _ => some path) = some value ↔
      ∃ (point : CompatibleMember domain center)
        (body : CheckedCode host (scope := opened domain point.lifted) (eraseOpening domain point.lifted) motive),
        readBody (reader.openMember domain point.lifted) motive = some body ∧
          ∃ (selected : Checked domain point.lifted body method) (call : Checked.JCall selected endpoint proof)
            (args : Arguments point.lifted reached path),
            call.argument = liftedArgument domain point.lifted args.endpoint.lifted args.proof.lifted ∧ call.reading = value := by
  constructor
  · intro found
    unfold memberCalls at found
    simp only [Option.bind_eq_bind] at found
    obtain ⟨lifted, pointReads, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨point, rfl⟩ := CompatibleMember.of_compatible_read pointReads
    obtain ⟨body, openedReads, tail⟩ := Option.bind_eq_some_iff.mp found
    simp only [Option.bind_some] at tail
    exact ⟨point, body, openedReads, (readJ_eq_some_iff value).mp tail⟩
  · rintro ⟨point, body, openedReads, actual⟩
    unfold memberCalls
    simp only [Option.bind_eq_bind, point.compatible_reads, Option.bind_some, openedReads]
    exact (readJ_eq_some_iff value).mpr actual

theorem memberBetas_eq_some_iff (value : Reading host over (.memberBeta type start motive methodSource)) :
    memberBetas reader readBody domain center method motive = some value ↔
      ∃ (point : CompatibleMember domain center)
        (body : CheckedCode host (scope := opened domain point.lifted) (eraseOpening domain point.lifted) motive),
        readBody (reader.openMember domain point.lifted) motive = some body ∧
          ∃ selected : Checked domain point.lifted body method, selected.beta = value := by
  constructor
  · intro found
    unfold memberBetas at found
    simp only [Option.bind_eq_bind] at found
    obtain ⟨lifted, pointReads, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨point, rfl⟩ := CompatibleMember.of_compatible_read pointReads
    obtain ⟨body, openedReads, tail⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨point, body, openedReads, (readBeta_eq_some_iff value).mp tail⟩
  · rintro ⟨point, body, openedReads, selected⟩
    unfold memberBetas
    simp only [Option.bind_eq_bind, point.compatible_reads, Option.bind_some, openedReads]
    exact (readBeta_eq_some_iff value).mpr selected

section ScopedBeta

variable (depth : Nat)
  (point : CompatibleMember domain center)
  {body : CheckedCode host (scope := opened domain point.lifted) (eraseOpening domain point.lifted) motive}
  (selected : Checked domain point.lifted body method)

/-- When the earlier beta rule declines, the default scoped reader uses
    the full computation path from the checked arbitrary motive. -/
theorem readMember_memberBeta_succ
    (domainRead : readCode (depth+1) reader type = some domain)
    (centerRead : readMember (depth+1) reader start = some center)
    (methodRead : readMember (depth+1) reader methodSource = some method)
    (bodyRead : readCode depth (reader.openMember domain point.lifted) motive = some body)
    (prior : readMemberBeta reader.roots reader.codes domain center method motive = none) :
    readMember (depth+1) reader (.memberBeta type start motive methodSource) = some selected.beta := by
  let atBody : BodyReader host := fun opened source => readCode depth opened source
  have chosen := (memberBetas_eq_some_iff reader atBody center method selected.beta).mpr
    ⟨point, body, bodyRead, selected, rfl⟩
  exact congrArg (fun result => result.bind Readback.asMember)
    (evaluate_member_beta_hook reader.roots reader.codes reader.members (memberBetas reader atBody)
      (calls := memberCalls reader atBody) (codeRules := scopedRules reader atBody)
      domainRead centerRead methodRead prior chosen)

theorem evaluateRecovered_memberBeta_succ
    (domainRead : (evaluateRecovered (depth+1) reader type).bind Readback.asCode = some domain)
    (centerRead : (evaluateRecovered (depth+1) reader start).bind Readback.asMember = some center)
    (methodRead : (evaluateRecovered (depth+1) reader methodSource).bind Readback.asMember = some method)
    (bodyRead : (evaluateRecovered depth (reader.openMember domain point.lifted) motive).bind Readback.asCode = some body)
    (prior : readMemberBeta reader.roots reader.codes domain center method motive = none) :
    evaluateRecovered (depth+1) reader (.memberBeta type start motive methodSource) = some (.member selected.beta) := by
  let atBody : BodyReader host := fun opened source => (evaluateRecovered depth opened source).bind Readback.asCode
  have chosen := (memberBetas_eq_some_iff reader atBody center method selected.beta).mpr
    ⟨point, body, bodyRead, selected, rfl⟩
  exact evaluate_member_beta_hook reader.roots reader.codes reader.members (memberBetas reader atBody)
    (calls := memberCalls reader atBody) (codeRules := _) domainRead centerRead methodRead prior chosen

end ScopedBeta

end SignatureKaposiKovacsDisplayedScopedEvaluation

end
end NatCubical.Glue.Sections
