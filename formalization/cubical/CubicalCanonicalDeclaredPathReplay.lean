import CubicalCanonicalUnitalReplay
import CubicalUnitalDeclaredPathReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open DependentPaths (endpointSite line)
open Lexical (checkedEndpoints)
open NativeCutProof (canonicalFormation_join_of_mixed canonicalFormation_join_underPremise canonicalFormation_join_trans
  canonicalFormation_join_unitalReading canonicalFormation_join_under_unitalReading canonicalFormation_normalizedPull_join)
open CanonicalFormationOrigin (NativeJoin emitted)
open RankedOriginCompletion (legacyCompiled_mixedJoin)
open CodeExposurePrincipalOrigin (presented)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

namespace CheckedUnitalPathPremises

variable {family : Expr .formation n (s.dimensionCount + 1)} {lower upper : CutSource s decls}
  {body : CutSource s.dimension decls.dimensionExtension}
  (premises : CheckedUnitalPathPremises host family lower upper body)

private abbrev selectedLine : SurfaceReading s.dimension := .ofDecorated premises.checked.line.term

private abbrev selectedCut (position : Dimension s.dimensionCount) :=
  Lexical.SubstitutionContext.singleDimension decls position

/-- At the visible Path head, the normalization wrapper is equivalent
to an introduction whose line carries that wrapper. The actual typed
beta cut can therefore use the normalized family chosen by the checker. -/
theorem application_reaches_literal_line_cut (position : Dimension s.dimensionCount) :
    ∃ read, eliminateUnital host (.pathApply (.pathAt family lower upper body) position) = some read ∧
      NativeJoin (emitted read) (emitted (premises.selectedLine.pull s (selectedCut (decls := decls) position).geometry.map)) := by
  let rawLine := premises.selectedLine
  let normalizedLine := unitalReading rawLine
  let data := line (checkedEndpoints premises.ambient.expected.form premises.checked.low premises.checked.high)
  let written := WrittenPosition.ofScoped s position
  let oldHead := premises.checked.result
  let newHead := SurfaceReading.ofDecorated (.pathAbstractAt premises.endpoints normalizedLine.term premises.checked.fits)
  let wrapped := unitalReading oldHead
  let form := rawLine.formation.unital
  let applied := SurfaceReading.ofDecorated (.pathApply form data wrapped.term written written.interpret rfl)
  have shape : wrapped.term.read.formation = .path form data := rfl
  have visible := SurfaceReading.pathApply_visible form data wrapped.term shape written
  have lineJoin := canonicalFormation_join_unitalReading rawLine
  have rebuilt : NativeJoin (emitted newHead) (emitted oldHead) :=
    canonicalFormation_join_underPremise lineJoin
      (fun proof => .pathAt (fun side => (premises.endpoints side).read.allowCuts) proof premises.checked.fits)
      (fun step => .pathBody (fun side => (premises.endpoints side).read.allowCuts) premises.checked.fits step)
  have aligned := canonicalFormation_join_trans (canonicalFormation_join_unitalReading oldHead) rebuilt.symm
  have application : NativeJoin (emitted applied)
      (emitted (.ofDecorated (ParameterDecorated.declaredPathRedex premises.endpoints normalizedLine.term premises.checked.fits written))) :=
    canonicalFormation_join_underPremise aligned
      (fun proof => .pathApply form data proof written.interpret)
      (fun step => .pathApply form data written.interpret step)
  have beta := canonicalFormation_join_of_mixed (legacyCompiled_mixedJoin
    (declaredPathBeta_compiled_replay premises.endpoints normalizedLine.term premises.checked.fits position decls))
  have normalized := canonicalFormation_join_under_unitalReading (canonicalFormation_join_trans application beta)
  have cut := canonicalFormation_normalizedPull_join (s := s) rawLine (selectedCut (decls := decls) position).geometry.code
  refine ⟨unitalReading applied, ?_, canonicalFormation_join_trans normalized cut⟩
  change ((eliminateUnital host (.pathAt family lower upper body)).bind (fun read => read.pathApplyScoped position)).map
    unitalReading = _
  rw [premises.introduction_accepted]
  exact congrArg (Option.map unitalReading) visible

include premises in
theorem beta_presentation (position : Dimension s.dimensionCount) :
    PresentationOptionReplay (eliminateUnital host (.pathApply (.pathAt family lower upper body) position))
      (eliminateUnital host (.cut (selectedCut (decls := decls) position) (.ascribeBuilt family body))) := by
  obtain ⟨_, leftAt, reaches⟩ := premises.application_reaches_literal_line_cut position
  have typed := eliminateUnital_ascription_accepted premises.formed premises.lineAt premises.checked.lineChecked
  let change := selectedCut (decls := decls) position
  have rightAt : eliminateUnital host (.cut change (.ascribeBuilt family body)) =
      some (unitalReading ((unitalReading premises.selectedLine).pull s change.geometry.map)) := by
    change ((eliminateUnital host (.ascribeBuilt family body)).map (fun read => read.pull s change.geometry.map)).map
      unitalReading = _
    rw [typed]
    rfl
  have cut := canonicalFormation_normalizedPull_join (s := s) premises.selectedLine change.geometry.code
  exact PresentationOptionReplay.of_checked_join leftAt rightAt (canonicalFormation_join_trans reaches cut.symm)

/-- The endpoint proof is transported through the beta comparison of
the original checked boundary. This retains the actual chosen endpoint
when normalization changes the family. -/
theorem endpoint_presentation (position : Dimension s.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped s position) side) {written : Expr .formation n s.dimensionCount}
    (endpointAt : Forms host s decls written ⟨⟨_, .pull premises.ambient.expected.form (endpointSite c side)⟩, none⟩) :
    PresentationOptionReplay (eliminateUnital host (.pathApply (.pathAt family lower upper body) position))
      (eliminateUnital host (.ascribeBuilt written (if side then upper else lower))) := by
  obtain ⟨_, leftAt, reaches⟩ := premises.application_reaches_literal_line_cut position
  have target := canonicalFormation_join_of_mixed (legacyCompiled_mixedJoin (premises.checkedEndpoint_replay position side atEnd))
  have beta := canonicalFormation_join_of_mixed (legacyCompiled_mixedJoin
    (declaredPathBeta_compiled_replay premises.endpoints premises.checked.line.term premises.checked.fits position decls))
  have selected := canonicalFormation_join_trans reaches (canonicalFormation_join_trans beta.symm target)
  have joined := canonicalFormation_join_trans selected
    (canonicalFormation_join_unitalReading (.ofDecorated (premises.selectedEndpoint side).term)).symm
  apply PresentationOptionReplay.of_checked_join leftAt _ joined
  cases side
  · exact eliminateUnital_ascription_accepted endpointAt premises.lowerAt premises.checked.lowChecked
  · exact eliminateUnital_ascription_accepted endpointAt premises.upperAt premises.checked.highChecked

end CheckedUnitalPathPremises

section Prepared

variable {family : Expr .formation n (s.dimensionCount + 1)} {lower upper : CutSource s decls}
  {body : CutSource s.dimension decls.dimensionExtension} (position : Dimension s.dimensionCount)

theorem CheckedUnitalPathPremises.of_accepted_application {result : SurfaceReading s}
    (accepted : eliminateUnital host (.pathApply (.pathAt family lower upper body) position) = some result) :
    Nonempty (CheckedUnitalPathPremises host family lower upper body) := by
  change ((eliminateUnital host (.pathAt family lower upper body)).bind (fun read => read.pathApplyScoped position)).map
    unitalReading = _ at accepted
  obtain ⟨_, app, _⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨_, introCheck, _⟩ := Option.bind_eq_some_iff.mp app
  exact CheckedUnitalPathPremises.of_accepted introCheck

private theorem preparedPathIntroduction_of_accepted {result : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host (scriptClass (.pathApply (.pathAt family lower upper body) position)) = some result) :
    Nonempty (CheckedUnitalPathPremises host (UniverseReduction.normalize family) (presented lower) (presented upper)
      (presented body)) := by
  let source : CutSource s decls := .pathApply (.pathAt family lower upper body) position
  obtain ⟨_, check, _⟩ := (eliminateCanonicalExposure_prepared_replay host source).recheck accepted
  exact CheckedUnitalPathPremises.of_accepted_application position check

theorem ReplayedPrincipalRoot.declaredPathBeta
    (legacy : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position)
      (.cut (Lexical.SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)))
    (prepared : CheckedUnitalPathPremises host (UniverseReduction.normalize family) (presented lower) (presented upper)
      (presented body)) :
    ReplayedPrincipalRoot host (.pathApply (.pathAt family lower upper body) position)
      (.cut (Lexical.SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)) :=
  ⟨legacy, prepared.beta_presentation position⟩

theorem ReplayedPrincipalRoot.declaredPathEndpoint (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped s position) side) {written : Expr .formation n s.dimensionCount}
    (legacy : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position)
      (.ascribeBuilt written (if side then upper else lower)))
    (prepared : CheckedUnitalPathPremises host (UniverseReduction.normalize family) (presented lower) (presented upper)
      (presented body))
    (expected : Forms host s decls (UniverseReduction.normalize written)
      ⟨⟨_, .pull prepared.ambient.expected.form (endpointSite c side)⟩, none⟩) :
    ReplayedPrincipalRoot host (.pathApply (.pathAt family lower upper body) position)
      (.ascribeBuilt written (if side then upper else lower)) := by
  refine ⟨legacy, ?_⟩
  have replay := prepared.endpoint_presentation position side atEnd expected
  cases side <;> exact replay

theorem CanonicalFormationOrigin.declaredPathBeta_of_accepted
    (legacy : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position)
      (.cut (Lexical.SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)))
    {result : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host (scriptClass (.pathApply (.pathAt family lower upper body) position)) = some result) :
    PrincipalStep host (scriptClass (.pathApply (.pathAt family lower upper body) position))
      (scriptClass (.cut (Lexical.SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body))) := by
  obtain ⟨prepared⟩ := preparedPathIntroduction_of_accepted position accepted
  exact principal_of_replayed_root (.root (ReplayedPrincipalRoot.declaredPathBeta position legacy prepared)) accepted

theorem CanonicalFormationOrigin.declaredPathEndpoint_of_accepted (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped s position) side) {written : Expr .formation n s.dimensionCount}
    (legacy : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position)
      (.ascribeBuilt written (if side then upper else lower)))
    (expected : ∀ picked : CheckedUnitalPathPremises host (UniverseReduction.normalize family)
      (presented lower) (presented upper) (presented body), Forms host s decls (UniverseReduction.normalize written)
        ⟨⟨_, .pull picked.ambient.expected.form (endpointSite c side)⟩, none⟩)
    {result : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host (scriptClass (.pathApply (.pathAt family lower upper body) position)) = some result) :
    PrincipalStep host (scriptClass (.pathApply (.pathAt family lower upper body) position))
      (scriptClass (.ascribeBuilt written (if side then upper else lower))) := by
  obtain ⟨prepared⟩ := preparedPathIntroduction_of_accepted position accepted
  exact principal_of_replayed_root
    (.root (ReplayedPrincipalRoot.declaredPathEndpoint position side atEnd legacy prepared (expected prepared))) accepted

end Prepared

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
