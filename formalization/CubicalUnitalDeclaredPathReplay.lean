import CubicalCodeExposurePrincipalOrigin

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open DependentPaths (Ambient endpointSite endpointPosition line siteMap scopedPosition)
open Lexical (checkedEndpoints)
open NativeCutProof (CompiledReadingConversion ofReading)
open RankedOriginCompletion (NativeJoin emitted legacyCompiled_mixedJoin)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

/-- The normalized checker selects its actual lower and upper
endpoints and its actual line at the written family. -/
structure CheckedUnitalPathPremises (host : Host)
    (family : Expr .formation n (s.dimensionCount + 1))
    (lower upper : CutSource s decls) (body : CutSource s.dimension decls.dimensionExtension) where
  ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)
  low : SurfaceReading s
  high : SurfaceReading s
  lineRead : SurfaceReading s.dimension
  formed : Forms host s.dimension decls.dimensionExtension family ambient
  lowerAt : eliminateUnital host lower = some low
  upperAt : eliminateUnital host upper = some high
  lineAt : eliminateUnital host body = some lineRead
  checked : CutBoundary.PathPremises host.lexical ambient.expected.form low high lineRead

structure UnitalDeclaredPathPremises (host : Host)
    (family : Expr .formation n (s.dimensionCount + 1))
    (lower upper : CutSource s decls) (body : CutSource s.dimension decls.dimensionExtension)
    extends CheckedUnitalPathPremises host family lower upper body where
  familyFixed : ambient.expected.form.unital = ambient.expected.form

/-- The successful normalized introduction contains its actual formed
family, endpoint, line and boundary checks. -/
theorem CheckedUnitalPathPremises.of_accepted
    {family : Expr .formation n (s.dimensionCount + 1)} {lower upper : CutSource s decls}
    {body : CutSource s.dimension decls.dimensionExtension} {result : SurfaceReading s}
    (accepted : eliminateUnital host (.pathAt family lower upper body) = some result) :
    Nonempty (CheckedUnitalPathPremises host family lower upper body) := by
  change eliminateWith host unitalReading (.pathAt family lower upper body) = _ at accepted
  simp only [eliminateWith] at accepted
  change ((do
    let formed ← infer host s.dimension decls.dimensionExtension family
    let first ← eliminateUnital host lower
    let next ← eliminateUnital host upper
    let line ← eliminateUnital host body
    CutBoundary.path host.lexical formed.expected.form first next line) : Option _).map unitalReading = _ at accepted
  obtain ⟨_,found,_⟩ := Option.map_eq_some_iff.mp accepted
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨ambient,familyAt,low,lowerAt,high,upperAt,lineRead,lineAt,localAt⟩ := found
  obtain ⟨checked,_⟩ := (CutBoundary.path_exact _ _ _ _ _ _).mp localAt
  have formed := (infer_iff _ _ _ _ _).mp familyAt
  exact ⟨⟨ambient, low, high, lineRead, formed, lowerAt, upperAt, lineAt, checked⟩⟩

theorem UnitalDeclaredPathPremises.of_accepted
    {family : Expr .formation n (s.dimensionCount + 1)} {lower upper : CutSource s decls}
    {body : CutSource s.dimension decls.dimensionExtension} {result : SurfaceReading s}
    (accepted : eliminateUnital host (.pathAt family lower upper body) = some result)
    (fixed : ∀ {formed}, Forms host s.dimension decls.dimensionExtension family formed →
      formed.expected.form.unital = formed.expected.form) :
    Nonempty (UnitalDeclaredPathPremises host family lower upper body) := by
  obtain ⟨checked⟩ := CheckedUnitalPathPremises.of_accepted accepted
  exact ⟨⟨checked, fixed checked.formed⟩⟩

theorem declaredPathComputation_in_writtenReplay {first next : NativeCutProof s}
    (move : NativeCutProof.ContextualPrincipalComputation first next) :
    NativeCutProof.ContextualComputation NativeCutProof.writtenReplayNativeRoots first next :=
  NativeCutProof.withIdentityErasure_iff_compatible.mp (.inl
    (NativeCutProof.repairedBoundary_in_specialized
      (NativeCutProof.boundaryComputation_in_repaired (NativeCutProof.boundaryComputation_of_principal move))))

theorem eliminateUnital_ascription_accepted {goal : Lexical.TypeReading c}
    {term : CutSource s decls} {written : Expr .formation n s.dimensionCount}
    (formed : Forms host s decls written goal)
    {raw : SurfaceReading s} (accepted : eliminateUnital host term = some raw)
    {picked : SurfaceAt s goal.expected.form}
    (selected : raw.coerce host.lexical.conversions goal.expected.form = some picked) :
    eliminateUnital host (.ascribeBuilt written term) = some (unitalReading (.ofDecorated picked.term)) := by
  change eliminateWith host unitalReading (.ascribeBuilt written term) = _
  simp only [eliminateWith]
  change ((do
    let goal ← infer host s decls written
    let read ← eliminateUnital host term
    let chosen ← read.coerce host.lexical.conversions goal.expected.form
    return SurfaceReading.ofDecorated chosen.term) : Option _).map unitalReading = _
  rw [formed.accepts,accepted]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [selected]
  rfl

/-- An actual typed dimension cut supplies the native beta witness for
any choice of checked line and endpoint proofs. -/
theorem declaredPathBeta_compiled_replay {ambient : Ambient c} {value : Section ambient}
    {ends : DependentPaths.Endpoints ambient} (endpoints : ∀ side, ParameterDecorated s (ends side))
    (body : ParameterDecorated s.dimension value) (fits : DependentPaths.BoundaryMatches value ends)
    (position : Dimension s.dimensionCount) (variables : VariableDeclarations s) :
    CompiledReadingConversion
      (.ofDecorated (ParameterDecorated.declaredPathRedex endpoints body fits (WrittenPosition.ofScoped s position)))
      ((SurfaceReading.ofDecorated body).pull s (siteMap (scopedPosition s position))) := by
  let ctx := Lexical.SubstitutionContext.singleDimension variables position
  let cut := NativeCutProof.computedPathCut body.read ctx.geometry.code
  let source := SurfaceReading.ofDecorated (ParameterDecorated.declaredPathRedex endpoints body fits (WrittenPosition.ofScoped s position))
  have start : ofReading source = NativeCutProof.declaredPathRedex (fun side => (endpoints side).read)
      body.read fits (scopedPosition s position) := by
    change NativeCutProof.declaredPathRedex (fun side => (endpoints side).read) body.read fits
      (WrittenPosition.ofScoped s position).interpret = _
    rw [WrittenPosition.interpret_scoped]
  have beta : NativeCutProof.DeclaredPathRoot (ofReading source) cut := by
    rw [start]
    exact .beta (fun side => (endpoints side).read) body.read fits _ ctx.geometry.code
  have discharged : NativeCutProof.Step cut (ofReading ((SurfaceReading.ofDecorated body).pull s (siteMap (scopedPosition s position)))) := by
    have target : ofReading ((SurfaceReading.ofDecorated body).pull s (siteMap (scopedPosition s position))) =
        ⟨_, _, (body.read.eliminateAlong s ctx.geometry.map).allowCuts⟩ :=
      congrArg (fun proof => NativeCutProof.mk _ _ proof.allowCuts)
        (NativeJudgement.eliminateDecoratedAlong_read body.read s ctx.geometry.map)
    rw [target]
    exact .atProof (.contract ctx.geometry.code body.read)
  exact .more (.inl (declaredPathComputation_in_writtenReplay beta.contextual)) (.single (.inl (.inl discharged)))

namespace CheckedUnitalPathPremises

variable {family : Expr .formation n (s.dimensionCount + 1)} {lower upper : CutSource s decls}
  {body : CutSource s.dimension decls.dimensionExtension}
  (premises : CheckedUnitalPathPremises host family lower upper body)

def endpoints : ∀ side,
    ParameterDecorated s ((checkedEndpoints premises.ambient.expected.form premises.checked.low premises.checked.high) side)
  | false => premises.checked.low.term
  | true => premises.checked.high.term

def selectedEndpoint (side : Bool) :
    SurfaceAt s (.pull premises.ambient.expected.form (endpointSite c side)) :=
  match side with
  | false => premises.checked.low
  | true => premises.checked.high

abbrev bareRedex (position : Dimension s.dimensionCount) : SurfaceReading s :=
  .ofDecorated (ParameterDecorated.declaredPathRedex premises.endpoints premises.checked.line.term
    premises.checked.fits (WrittenPosition.ofScoped s position))

theorem introduction_accepted :
    eliminateUnital host (.pathAt family lower upper body) = some (unitalReading premises.checked.result) := by
  change eliminateWith host unitalReading (.pathAt family lower upper body) = _
  simp only [eliminateWith]
  change ((do
    let form ← infer host s.dimension decls.dimensionExtension family
    let first ← eliminateUnital host lower
    let next ← eliminateUnital host upper
    let line ← eliminateUnital host body
    CutBoundary.path host.lexical form.expected.form first next line) : Option _).map unitalReading = _
  rw [premises.formed.accepts,premises.lowerAt,premises.upperAt,premises.lineAt]
  exact congrArg (Option.map unitalReading)
    ((CutBoundary.path_exact _ _ _ _ _ _).mpr ⟨premises.checked,rfl⟩)

theorem checkedEndpoint_replay (position : Dimension s.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped s position) side) :
    CompiledReadingConversion (premises.bareRedex position) (.ofDecorated (premises.selectedEndpoint side).term) := by
  let boundary := fun side => (premises.endpoints side).read
  let lineTerm := premises.checked.line.term.read
  let fit := premises.checked.fits
  let written := WrittenPosition.ofScoped s position
  have start : ofReading (premises.bareRedex position) =
      NativeCutProof.declaredPathRedex boundary lineTerm fit (endpointPosition c side) := by
    change NativeCutProof.declaredPathRedex boundary lineTerm fit written.interpret = _
    rw [(Geometry.atEndpoint_iff written side).mp atEnd]
  have expected : (boundary side).formation = .pull lineTerm.formation (endpointSite c side) := by
    change (boundary side).formation = .pull premises.checked.line.term.read.formation (endpointSite c side)
    rw [premises.checked.line.formation]
    cases side
    · exact premises.checked.low.formation
    · exact premises.checked.high.formation
  have move : NativeCutProof.DeclaredPathRoot (ofReading (premises.bareRedex position))
      (ofReading (.ofDecorated (premises.selectedEndpoint side).term)) := by
    rw [start]
    cases side
    · exact .endpoint boundary lineTerm fit false expected
    · exact .endpoint boundary lineTerm fit true expected
  exact .single (.inl (declaredPathComputation_in_writtenReplay move.contextual))

end CheckedUnitalPathPremises

namespace UnitalDeclaredPathPremises

variable {family : Expr .formation n (s.dimensionCount + 1)} {lower upper : CutSource s decls}
  {body : CutSource s.dimension decls.dimensionExtension}
  (premises : UnitalDeclaredPathPremises host family lower upper body)

private theorem fixed_wrapper {site : Telescope c n} {read : SurfaceReading site}
    (fixed : read.formation.unital = read.formation) : CompiledReadingConversion (unitalReading read) read := by
  have literal : read.term.read.allowCuts.formation = read.formation :=
    eq_of_heq (InferredMember.mk.inj (NativeCutProof.ofReading_inferred_exact read)).2.2
  have erase : NativeCutProof.IdentityErasure (ofReading (unitalReading read)) (ofReading read) := by
    change NativeCutProof.IdentityErasure
      ⟨_,_,.convert read.formation.unital (FibrantIso.identity read.type) read.term.read.allowCuts⟩
      ⟨_,_,read.term.read.allowCuts⟩
    rw [fixed,← literal]
    exact .erase read.term.read.allowCuts
  exact .single (.inl (NativeCutProof.withIdentityErasure_iff_compatible.mp (.inr erase.contextual)))

private theorem fixed_selected_line :
    premises.checked.line.term.read.formation.unital = premises.checked.line.term.read.formation := by
  rw [premises.checked.line.formation]
  exact premises.familyFixed

private theorem path_applicationFrame {ambient : Ambient c} (form : Derivation _ ambient)
    (data : PathLine c ambient.family.projection) (position : WrittenPosition s)
    {first next : Section (data.fibrant ambient.kan)}
    {left : ParameterDecorated s first} {right : ParameterDecorated s next}
    (move : CompiledReadingConversion (SurfaceReading.ofDecorated left) (SurfaceReading.ofDecorated right)) :
    CompiledReadingConversion
      (SurfaceReading.ofDecorated (.pathApply form data left position position.interpret rfl))
      (SurfaceReading.ofDecorated (.pathApply form data right position position.interpret rfl)) := by
  have same : first = next := eq_of_heq (InferredMember.mk.inj move.preserves_inferred).2.1
  subst next
  exact NativeCutProof.symmetricConversion_underPremise move
    (fun proof => NativeJudgement.pathApply form data proof position.interpret)
    (fun step => .pathApply form data position.interpret step)

private theorem application_rechecks (position : Dimension s.dimensionCount) :
    ∃ actual, eliminateUnital host (.pathApply (.pathAt family lower upper body) position) = some (unitalReading actual) ∧
      CompiledReadingConversion actual (premises.toCheckedUnitalPathPremises.bareRedex position) := by
  let bodyForm := premises.checked.line.term.read.formation
  let data := line (checkedEndpoints premises.ambient.expected.form premises.checked.low premises.checked.high)
  let written := WrittenPosition.ofScoped s position
  let introRead := premises.checked.result
  let wrapped := unitalReading introRead
  have fixed : introRead.formation.unital = introRead.formation := by
    change Derivation.path bodyForm.unital data = Derivation.path bodyForm data
    rw [premises.fixed_selected_line]
  have shape : wrapped.term.read.formation = .path bodyForm data := fixed
  let actual := SurfaceReading.ofDecorated (.pathApply bodyForm data wrapped.term written written.interpret rfl)
  have chosen : wrapped.pathApplyScoped position = some actual :=
    SurfaceReading.pathApply_visible bodyForm data wrapped.term shape written
  have erased : CompiledReadingConversion actual (premises.toCheckedUnitalPathPremises.bareRedex position) :=
    path_applicationFrame bodyForm data written (fixed_wrapper fixed)
  refine ⟨actual,?_,erased⟩
  change eliminateWith host unitalReading (.pathApply (.pathAt family lower upper body) position) = _
  simp only [eliminateWith]
  change ((eliminateUnital host (.pathAt family lower upper body)).bind (fun read => read.pathApplyScoped position)).map
    unitalReading = _
  rw [premises.toCheckedUnitalPathPremises.introduction_accepted]
  exact congrArg (Option.map unitalReading) chosen

/-- The endpoint branch of an actual normalized declared Path
returns the independently checked endpoint annotation at the same
pulled family, reusing its selected endpoint section. -/
theorem endpoint_replays (position : Dimension s.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped s position) side)
    {written : Expr .formation n s.dimensionCount}
    (endpointAt : Forms host s decls written
      ⟨⟨_, .pull premises.ambient.expected.form (endpointSite c side)⟩, none⟩) :
    ∃ before after,
      eliminateUnital host (.pathApply (.pathAt family lower upper body) position) = some before ∧
      eliminateUnital host (.ascribeBuilt written (if side then upper else lower)) = some after ∧
      NativeJoin (emitted before) (emitted after) := by
  obtain ⟨actual, accepted, erased⟩ := premises.application_rechecks position
  have target := premises.toCheckedUnitalPathPremises.checkedEndpoint_replay position side atEnd
  have replay := unitalReading_preserves_completedMixedJoin (legacyCompiled_mixedJoin (erased.trans target))
  refine ⟨_,_,accepted,?_,replay⟩
  cases side
  · exact eliminateUnital_ascription_accepted endpointAt premises.lowerAt premises.checked.lowChecked
  · exact eliminateUnital_ascription_accepted endpointAt premises.upperAt premises.checked.highChecked

private theorem checkedBeta_replay (position : Dimension s.dimensionCount) :
    CompiledReadingConversion (premises.toCheckedUnitalPathPremises.bareRedex position)
      ((SurfaceReading.ofDecorated premises.checked.line.term).pull s (siteMap (scopedPosition s position))) :=
  declaredPathBeta_compiled_replay premises.toCheckedUnitalPathPremises.endpoints premises.checked.line.term
    premises.checked.fits position decls

include premises in
/-- The beta branch uses the checked line of the declared Path at
any written signed position. Re-ascribing the line before the
dimension cut adds only an erasable fixed-family identity. -/
theorem beta_replays (position : Dimension s.dimensionCount) :
    ∃ before after,
      eliminateUnital host (.pathApply (.pathAt family lower upper body) position) = some before ∧
      eliminateUnital host (.cut (Lexical.SubstitutionContext.singleDimension decls position)
        (.ascribeBuilt family body)) = some after ∧
      NativeJoin (emitted before) (emitted after) := by
  obtain ⟨actual,accepted,erases⟩ := premises.application_rechecks position
  let ctx := Lexical.SubstitutionContext.singleDimension decls position
  let lineRead := SurfaceReading.ofDecorated premises.checked.line.term
  let rechecked := unitalReading lineRead
  let residual := rechecked.pull s ctx.geometry.map
  have lineFixed : lineRead.formation.unital = lineRead.formation := premises.fixed_selected_line
  have inserted := ((fixed_wrapper lineFixed).pull s ctx.geometry.code).reverse
  have whole := erases.trans ((premises.checkedBeta_replay position).trans inserted)
  refine ⟨_,unitalReading residual,accepted,?_,
    unitalReading_preserves_completedMixedJoin (legacyCompiled_mixedJoin whole)⟩
  have typed : eliminateUnital host (.ascribeBuilt family body) = some rechecked :=
    eliminateUnital_ascription_accepted premises.formed premises.lineAt premises.checked.lineChecked
  change eliminateWith host unitalReading (.cut ctx (.ascribeBuilt family body)) = _
  simp only [eliminateWith]
  change ((eliminateUnital host (.ascribeBuilt family body)).map
    (fun read => read.pull s ctx.geometry.map)).map unitalReading = _
  rw [typed]
  rfl

end UnitalDeclaredPathPremises

namespace CodeExposurePrincipalOrigin

open OriginCompletion (canonicalCompiler)

private theorem compiler_prepared_fixed (written : CutSource s decls)
    (stable : canonicalUnitalClass (scriptClass (presented written)) = scriptClass (presented written)) :
    eliminateCanonicalExposure host (scriptClass written) = eliminateUnital host (presented written) := by
  rw [compiler_presents, canonicalCompiler, stable]
  rfl

private theorem compiler_prepared_cutFree (written : CutSource s decls) (free : written.SourceCutFree) :
    eliminateCanonicalExposure host (scriptClass written) = eliminateUnital host (presented written) :=
  compiler_prepared_fixed written ((presented_cutFree written).mpr free).canonicalUnital_eq

variable {family : Expr .formation n (s.dimensionCount + 1)} {lower upper : CutSource s decls}
  {body : CutSource s.dimension decls.dimensionExtension}
  (checked : UnitalDeclaredPathPremises host (UniverseReduction.normalize family)
    (presented lower) (presented upper) (presented body))
  (lowFree : lower.SourceCutFree) (highFree : upper.SourceCutFree) (lineFree : body.SourceCutFree)

include checked lowFree highFree lineFree in
/-- The shared graph keeps the actual declared Path beta edge after
code presentation and annotation normalization. Its signed dimension
substitution is the original written one. -/
theorem declaredPathBeta (position : Dimension s.dimensionCount)
    (legacy : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position)
      (.cut (Lexical.SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body))) :
    PrincipalStep host
      (scriptClass (.pathApply (.pathAt family lower upper body) position))
      (scriptClass (.cut (Lexical.SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body))) := by
  let before : CutSource s decls := .pathApply (.pathAt family lower upper body) position
  let next : CutSource s decls :=
    .cut (Lexical.SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)
  have preparedLine : (presented (.ascribeBuilt family body)).SourceCutFree :=
    (presented_cutFree _).mpr lineFree
  have targetNormal : canonicalUnitalClass (scriptClass (presented next)) = scriptClass (presented next) :=
    canonicalUnital_single_nondegenerate_cut preparedLine (by
      rintro ⟨_,same⟩
      change s.dimensionCount + 1 = s.dimensionCount at same
      omega)
  obtain ⟨left,right,sourceAt,targetAt,joins⟩ := checked.beta_replays position
  exact ⟨⟨before,next,.root legacy,rfl,rfl⟩,left,right,
    (compiler_prepared_cutFree before ⟨lowFree,highFree,lineFree⟩).trans sourceAt,
    (compiler_prepared_fixed next targetNormal).trans targetAt,joins⟩

include lowFree highFree lineFree in
/-- The endpoint edge is certified in the same graph. The prepared
endpoint type must be the actual pulled family used for the boundary
test, so it reuses the chosen endpoint section. -/
theorem declaredPathEndpoint (position : Dimension s.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped s position) side)
    {written : Expr .formation n s.dimensionCount}
    (legacy : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position)
      (.ascribeBuilt written (if side then upper else lower)))
    (prepared : Forms host s decls (UniverseReduction.normalize written)
      ⟨⟨_, .pull checked.ambient.expected.form (endpointSite c side)⟩, none⟩) :
    PrincipalStep host
      (scriptClass (.pathApply (.pathAt family lower upper body) position))
      (scriptClass (.ascribeBuilt written (if side then upper else lower))) := by
  let before : CutSource s decls := .pathApply (.pathAt family lower upper body) position
  let next : CutSource s decls := .ascribeBuilt written (if side then upper else lower)
  have endpointFree : next.SourceCutFree := by cases side <;> assumption
  obtain ⟨left,right,sourceAt,targetAt,joins⟩ := checked.endpoint_replays position side atEnd prepared
  have literal : presented next = .ascribeBuilt (UniverseReduction.normalize written)
      (if side then presented upper else presented lower) := by cases side <;> rfl
  exact ⟨⟨before,next,.root legacy,rfl,rfl⟩,left,right,
    (compiler_prepared_cutFree before ⟨lowFree,highFree,lineFree⟩).trans sourceAt,
    (compiler_prepared_cutFree next endpointFree).trans (literal.symm ▸ targetAt),joins⟩

end CodeExposurePrincipalOrigin

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
