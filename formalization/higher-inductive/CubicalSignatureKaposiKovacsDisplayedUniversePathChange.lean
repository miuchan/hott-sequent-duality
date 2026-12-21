import CubicalSignatureKaposiKovacsDisplayedUniversePathCompatibility
import CubicalSignatureKaposiKovacsDisplayedCodeJPathSpecialization

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodePathField.DeclaredPath

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (Term)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedCodeWeakening (recheck recheck_name recheck_variable shift)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (PathInput openedErase)
open SignatureKaposiKovacsDisplayedVaryingJ (promotedPoint promoted_recheck readPointPredicate liftedEndpoint)
open SignatureKaposiKovacsDisplayedCodeJPathSpecialization (pointedMap based_equal value_map_reads erasure_square)
open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization (codePointedMap)

universe u

noncomputable section

section Variable

variable {host : Host.{u}} {initial next : Scope.{u}} {P Q : Context.{u}}
  {before : Map P initial.total} {after : Map Q next.total} {slot : Nat}
  (path : DeclaredPath (host := host) (over := before) (.variable slot))
  (weakening : ScopeWeakening initial next) (shown : Map Q P)
  (square : shown.thenMap before = after.thenMap weakening.map)

/-- Keep exactly the universe line read from the shifted lexical slot. -/
def weakenVariable :
    DeclaredPath (host := host) (over := after) (shift weakening.offset 0 (.variable slot)) := by
  change DeclaredPath (host := host) (over := after) (.variable (slot + weakening.offset))
  apply path.reindex weakening.map shown square
  have oldRead : (initial.locals[slot]?).bind Value.eraseCore = _ := path.checked
  obtain ⟨value, located, erased⟩ := Option.bind_eq_some_iff.mp oldRead
  change (next.locals[slot + weakening.offset]?).bind Value.eraseCore = _
  rw [weakening.locals, located, Option.map_some, Option.bind_some]
  exact eraseCore_weaken_path weakening.map value path.native erased

end Variable

section WholePath

variable {host : Host.{u}} {initial : Scope.{u}} {P : Context.{u}} {before : Map P initial.total}
  {startSource endSource proofSource : RawTerm}
  (start : CheckedCode host before startSource) (finish : CheckedCode host before endSource)
  (path : DeclaredPath (host := host) (over := before) proofSource)
  (low : host.identity.converts path.native.codeIdentity.first start.code.name)
  (high : host.identity.converts path.native.codeIdentity.next finish.code.name)
  (lowFace : path.face false = promotedPoint start)

theorem input_parameter {d : Nat} (point : P.At d) :
    ((path.toInput start finish low high lowFace).displayed.apply point).parameter = point := rfl

/-- Reading the universal predicate from the based substitution
    recovers the complete original cube. -/
theorem input_predicate_cube {d : Nat} (point : P.At d) :
    (readPointPredicate start).apply ((path.toInput start finish low high lowFace).displayed.apply point).path =
      path.cube point := rfl

end WholePath

section CheckedChange

variable {host : Host.{u}} {initial next : Scope.{u}} {P Q : Context.{u}}
  {before : Map P initial.total} {after : Map Q next.total}
  {startSource endSource proofSource nextStartSource nextEndSource nextProofSource : RawTerm}
  (start : CheckedCode host before startSource) (finish : CheckedCode host before endSource)
  (path : DeclaredPath (host := host) (over := before) proofSource)
  (native : Map next.total initial.total) (shown : Map Q P)
  (square : shown.thenMap before = after.thenMap native)
  (nextStart : CheckedCode host after nextStartSource) (nextFinish : CheckedCode host after nextEndSource)
  (startRead : recheck native shown square start nextStartSource = some nextStart)
  (endRead : recheck native shown square finish nextEndSource = some nextFinish)
  (proofRead : let line := path.native.substitute native
    (RawTerm.elaborate host next nextProofSource).bind Value.eraseCore =
      some (.codePath line.codeIdentity ⟨Term.named line.codeProof, fun _ => rfl⟩))

private abbrev nextPath := path.reindex native shown square proofRead

include startRead in
theorem reindex_lower_face (low : path.face false = promotedPoint start) :
    (nextPath path native shown square proofRead).face false = promotedPoint nextStart :=
  (congrArg shown.thenMap low).trans (promoted_recheck native shown square start nextStart startRead).symm

include endRead in
theorem reindex_upper_face (high : path.face true = promotedPoint finish) :
    (nextPath path native shown square proofRead).face true = promotedPoint nextFinish :=
  (congrArg shown.thenMap high).trans (promoted_recheck native shown square finish nextFinish endRead).symm

/-- Canonical based substitutions compare along the actual pointed
    map, with the same complete universal cube at every parameter. -/
theorem toInput_reindex_displayed
    (low : host.identity.converts path.native.codeIdentity.first start.code.name)
    (high : host.identity.converts path.native.codeIdentity.next finish.code.name)
    (lowFace : path.face false = promotedPoint start)
    (nextLow : host.identity.converts (nextPath path native shown square proofRead).native.codeIdentity.first nextStart.code.name)
    (nextHigh : host.identity.converts (nextPath path native shown square proofRead).native.codeIdentity.next nextFinish.code.name) :
    ((nextPath path native shown square proofRead).toInput nextStart nextFinish nextLow nextHigh
      (reindex_lower_face start path native shown square nextStart startRead proofRead lowFace)).displayed.thenMap
      (pointedMap start nextStart shown (promoted_recheck native shown square start nextStart startRead)).basedMap =
        shown.thenMap (path.toInput start finish low high lowFace).displayed := by
  apply Map.equal_of_apply_eq
  intro d point
  refine based_equal start ?_ ?_
  · rfl
  · let current := nextPath path native shown square proofRead
    let selected := current.toInput nextStart nextFinish nextLow nextHigh
      (reindex_lower_face start path native shown square nextStart startRead proofRead lowFace)
    have sameCube := congrArg (fun map => map.apply (selected.displayed.apply point).path)
      (value_map_reads start nextStart shown)
    exact sameCube.trans ((current.input_predicate_cube nextStart nextFinish nextLow nextHigh
      (reindex_lower_face start path native shown square nextStart startRead proofRead lowFace) point).trans
        (path.input_predicate_cube start finish low high lowFace (shown.apply point)).symm)

include startRead in
theorem reindex_erasure_square :
    (pointedMap start nextStart shown (promoted_recheck native shown square start nextStart startRead)).basedMap.thenMap
        (openedErase start) =
      (openedErase nextStart).thenMap (codePointedMap native start.code.name nextStart.code.name
        (recheck_name native shown square start nextStartSource startRead).symm).basedMap :=
  erasure_square start nextStart shown (promoted_recheck native shown square start nextStart startRead) native
    (recheck_name native shown square start nextStartSource startRead).symm square

include endRead in
/-- A compatible declared path persists under an exact recheck of
    both endpoint codes and the written proof. The host's native
    conversion must also be preserved by this substitution. -/
theorem checkInput_reindex (input : PathInput start finish proofSource)
    (accepted : path.checkInput start finish = some input)
    (preserves : ∀ {first next : Map initial.total russellUniverse.{u}},
      host.identity.converts first next → host.identity.converts (native.thenMap first) (native.thenMap next)) :
    ∃ moved : PathInput nextStart nextFinish nextProofSource,
      (path.reindex native shown square proofRead).checkInput nextStart nextFinish = some moved ∧
      (path.reindex native shown square proofRead).face false = promotedPoint nextStart ∧
      (path.reindex native shown square proofRead).face true = promotedPoint nextFinish ∧
      moved.displayed.thenMap (liftedEndpoint nextStart) = promotedPoint nextFinish ∧
      moved.displayed.thenMap
        (pointedMap start nextStart shown (promoted_recheck native shown square start nextStart startRead)).basedMap =
          shown.thenMap input.displayed := by
  obtain ⟨low, high, lowFace, highFace, rfl⟩ := (checkInput_eq_some_iff start finish path input).mp accepted
  let current := path.reindex native shown square proofRead
  have nextLow : host.identity.converts current.native.codeIdentity.first nextStart.code.name := by
    rw [recheck_name native shown square start nextStartSource startRead]
    exact preserves low
  have nextHigh : host.identity.converts current.native.codeIdentity.next nextFinish.code.name := by
    rw [recheck_name native shown square finish nextEndSource endRead]
    exact preserves high
  have first := reindex_lower_face start path native shown square nextStart startRead proofRead lowFace
  have last := reindex_upper_face finish path native shown square nextFinish endRead proofRead highFace
  refine ⟨current.toInput nextStart nextFinish nextLow nextHigh first,
    checkInput_replays nextStart current nextFinish nextLow nextHigh first last, first, last,
    toInput_upper nextStart current nextFinish nextLow nextHigh first last, ?_⟩
  exact toInput_reindex_displayed start finish path native shown square nextStart nextFinish startRead proofRead
    low high lowFace nextLow nextHigh

end CheckedChange

section CheckedWeakening

variable {host : Host.{u}} {initial next : Scope.{u}} {P Q : Context.{u}}
  {before : Map P initial.total} {after : Map Q next.total} {startSource endSource : RawTerm} {slot : Nat}
  (start : CheckedCode host before startSource) (finish : CheckedCode host before endSource)
  (path : DeclaredPath (host := host) (over := before) (.variable slot))
  (weakening : ScopeWeakening initial next) (shown : Map Q P)
  (square : shown.thenMap before = after.thenMap weakening.map)
  (input : PathInput start finish (.variable slot))
  (accepted : path.checkInput start finish = some input)
  (preserves : ∀ {first last : Map initial.total russellUniverse.{u}},
    host.identity.converts first last →
      host.identity.converts (weakening.map.thenMap first) (weakening.map.thenMap last))

include accepted preserves in
/-- For a stored variable proof the native proof recheck is automatic.
    The two endpoints are rechecked at the exact source shift. -/
theorem checkInput_weakenVariable
    (nextStart : CheckedCode host after (shift weakening.offset 0 startSource))
    (nextFinish : CheckedCode host after (shift weakening.offset 0 endSource))
    (startRead : recheck weakening.map shown square start _ = some nextStart)
    (endRead : recheck weakening.map shown square finish _ = some nextFinish) :
    ∃ moved : PathInput nextStart nextFinish (shift weakening.offset 0 (.variable slot)),
      (path.weakenVariable weakening shown square).checkInput nextStart nextFinish = some moved ∧
      (path.weakenVariable weakening shown square).face false = promotedPoint nextStart ∧
      (path.weakenVariable weakening shown square).face true = promotedPoint nextFinish ∧
      moved.displayed.thenMap (liftedEndpoint nextStart) = promotedPoint nextFinish ∧
      moved.displayed.thenMap
        (pointedMap start nextStart shown (promoted_recheck weakening.map shown square start nextStart startRead)).basedMap =
          shown.thenMap input.displayed := by
  have proofRead := (path.weakenVariable weakening shown square).checked
  exact checkInput_reindex start finish path weakening.map shown square nextStart nextFinish startRead endRead
    proofRead input accepted preserves


/-- When both endpoints are stored variables as well, the checked
    lexical weakening supplies all three shifted native readings. -/
theorem checkInput_weaken_variables {left right : Nat}
    (first : CheckedCode host before (.variable left))
    (last : CheckedCode host before (.variable right))
    (oldInput : PathInput first last (.variable slot))
    (oldAccepted : path.checkInput first last = some oldInput)
    (mapConversion : ∀ {first last : Map initial.total russellUniverse.{u}},
      host.identity.converts first last →
        host.identity.converts (weakening.map.thenMap first) (weakening.map.thenMap last)) :
    ∃ (nextFirst : CheckedCode host after (shift weakening.offset 0 (.variable left)))
      (nextLast : CheckedCode host after (shift weakening.offset 0 (.variable right)))
      (firstRead : recheck weakening.map shown square first _ = some nextFirst),
      recheck weakening.map shown square last _ = some nextLast ∧
      ∃ moved : PathInput nextFirst nextLast (shift weakening.offset 0 (.variable slot)),
        (path.weakenVariable weakening shown square).checkInput nextFirst nextLast = some moved ∧
        moved.displayed.thenMap (liftedEndpoint nextFirst) = promotedPoint nextLast ∧
        moved.displayed.thenMap
          (pointedMap first nextFirst shown (promoted_recheck weakening.map shown square first nextFirst firstRead)).basedMap =
            shown.thenMap oldInput.displayed := by
  obtain ⟨nextFirst, firstRead⟩ := Option.isSome_iff_exists.mp (recheck_variable shown weakening square first)
  obtain ⟨nextLast, lastRead⟩ := Option.isSome_iff_exists.mp (recheck_variable shown weakening square last)
  obtain ⟨moved, movedRead, _, _, upper, compared⟩ :=
    checkInput_weakenVariable first last path weakening shown square oldInput oldAccepted mapConversion
      nextFirst nextLast firstRead lastRead
  exact ⟨nextFirst, nextLast, firstRead, lastRead, moved, movedRead, upper, compared⟩

end CheckedWeakening

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodePathField.DeclaredPath
