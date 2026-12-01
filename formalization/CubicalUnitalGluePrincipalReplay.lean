import CubicalCodeExposurePrincipalOrigin

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open CutBoundary (GluePremises)
open NativeCutProof (CompiledReadingConversion ofReading)
open RankedOriginCompletion (NativeJoin emitted legacyCompiled_mixedJoin)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}
  {formed : DependentGlue.Formation c}

private theorem erase_same_unital_wrapper {read : SurfaceReading s} (fixed : read.formation.unital = read.formation) :
    CompiledReadingConversion (unitalReading read) read := by
  have literal : read.term.read.allowCuts.formation = read.formation :=
    eq_of_heq (InferredMember.mk.inj (NativeCutProof.ofReading_inferred_exact read)).2.2
  have erase : NativeCutProof.IdentityErasure (ofReading (unitalReading read)) (ofReading read) := by
    change NativeCutProof.IdentityErasure
      ⟨_, _, .convert read.formation.unital (FibrantIso.identity read.type) read.term.read.allowCuts⟩
      ⟨_, _, read.term.read.allowCuts⟩
    rw [fixed, ← literal]
    exact .erase read.term.read.allowCuts
  exact .single (.inl (NativeCutProof.withIdentityErasure_iff_compatible.mp (.inr erase.contextual)))

private theorem boundaryBeta_compiled {first next : SurfaceReading s}
    (move : NativeCutProof.GlueBeta (ofReading first) (ofReading next)) : CompiledReadingConversion first next := by
  exact .single (.inl (NativeCutProof.withIdentityErasure_iff_compatible.mp
    (.inl (NativeCutProof.repairedBoundary_in_specialized (NativeCutProof.boundaryComputation_in_repaired move.contextual)))))

private theorem canonicalJoin_trans {first middle next : NativeCutProof.CompletedMixedProof s}
    (left : NativeJoin first middle) (right : NativeJoin middle next) : NativeJoin first next := by
  obtain ⟨a, fromFirst, fromMiddle⟩ := left
  obtain ⟨b, fromMiddle', fromNext⟩ := right
  obtain ⟨common, t₁, t₂⟩ := NativeCutProof.completedMixed_confluent fromMiddle fromMiddle'
  exact ⟨common, fromFirst.trans t₁, fromNext.trans t₂⟩

private theorem checked_ascription_at {type : Small c} {form : Derivation c type}
    {term : CutSource s decls} {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨type, form⟩)}
    (expected : Forms host s decls written ⟨⟨type, form⟩, metadata⟩)
    {raw : SurfaceReading s} (accepted : eliminateUnital host term = some raw)
    {picked : SurfaceAt s form} (selected : raw.coerce host.lexical.conversions form = some picked) :
    eliminateUnital host (.ascribeBuilt written term) = some (unitalReading (.ofDecorated picked.term)) := by
  change eliminateWith host unitalReading (.ascribeBuilt written term) = _
  simp only [eliminateWith]
  change ((do
    let formed ← infer host s decls written
    let raw ← eliminateUnital host term
    let selected ← raw.coerce host.lexical.conversions formed.expected.form
    return SurfaceReading.ofDecorated selected.term) : Option (SurfaceReading s)).map unitalReading = _
  rw [expected.accepts, accepted]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [selected]
  rfl

section NormalizedGlue

variable {base : CutSource s decls} {part : CutSource (.face s formed.input.face) (decls.faceExtension formed.input.face)}
  {whole : SurfaceReading s} {localPart : SurfaceReading (.face s formed.input.face)}
  (boundary : GluePremises host.lexical formed whole localPart)

include boundary in
private theorem checked_glue_introduction (baseAt : eliminateUnital host base = some whole)
    (partAt : eliminateUnital host part = some localPart) :
    eliminateUnital host (.glue formed base part) = some (unitalReading boundary.result) := by
  change eliminateWith host unitalReading (.glue formed base part) = _
  simp only [eliminateWith]
  change ((do
    let whole ← eliminateUnital host base
    let localPart ← eliminateUnital host part
    CutBoundary.glue host.lexical formed whole localPart) : Option (SurfaceReading s)).map unitalReading = _
  rw [baseAt, partAt]
  have chosen := (CutBoundary.glue_exact host.lexical formed whole localPart boundary.result).mpr ⟨boundary, rfl⟩
  simp only [Option.bind_eq_bind, Option.bind_some, chosen, Option.map_some]

private noncomputable def unitalUnglued : SurfaceReading s := .ofDecorated (.unglue formed (unitalReading boundary.result).term)

include boundary in
private theorem checked_unital_unglue (baseAt : eliminateUnital host base = some whole)
    (partAt : eliminateUnital host part = some localPart) (fixed : formed.tree.unital = formed.tree) :
    eliminateUnital host (.unglue (.glue formed base part)) = some (unitalReading (unitalUnglued boundary)) := by
  have visible : (unitalReading boundary.result).unglue = some (unitalUnglued boundary) :=
    SurfaceReading.unglue_visible formed (unitalReading boundary.result).term fixed
  change eliminateWith host unitalReading (.unglue (.glue formed base part)) = _
  rw [eliminateWith]
  change ((eliminateUnital host (.glue formed base part)).bind SurfaceReading.unglue).map unitalReading = _
  rw [checked_glue_introduction boundary baseAt partAt]
  exact congrArg (Option.map unitalReading) visible

include boundary in
private theorem unitalUnglued_beta (fixed : formed.tree.unital = formed.tree) :
    CompiledReadingConversion (unitalUnglued boundary) (SurfaceReading.ofDecorated boundary.whole.term) := by
  have remove := erase_same_unital_wrapper (read := boundary.result) fixed
  have inside : CompiledReadingConversion (unitalUnglued boundary) boundary.unglued :=
    NativeCutProof.symmetricConversion_underPremise remove (NativeJudgement.unglue formed) (fun step => .unglue formed step)
  have beta : NativeCutProof.GlueBeta (ofReading boundary.unglued) (ofReading (.ofDecorated boundary.whole.term)) :=
    .checked formed boundary.whole.term.read boundary.localPart.term.read boundary.fits boundary.whole.formation
  exact inside.trans (boundaryBeta_compiled beta)

include boundary in
/-- The normalized compiler reuses the exact base conversion of the
checked Glue introduction to compile its ascribed principal reduct. -/
theorem eliminateUnital_unglueGlue (baseAt : eliminateUnital host base = some whole)
    (partAt : eliminateUnital host part = some localPart) (fixed : formed.tree.unital = formed.tree)
    {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨formed.input.base, formed.base⟩)}
    (expected : Forms host s decls written ⟨⟨formed.input.base, formed.base⟩, metadata⟩) :
    ∃ before after,
      eliminateUnital host (.unglue (.glue formed base part)) = some before ∧
      eliminateUnital host (.ascribeBuilt written base) = some after ∧ NativeJoin (emitted before) (emitted after) :=
  ⟨_, _, checked_unital_unglue boundary baseAt partAt fixed, checked_ascription_at expected baseAt boundary.baseChecked,
    unitalReading_preserves_completedMixedJoin (legacyCompiled_mixedJoin (unitalUnglued_beta boundary fixed))⟩

end NormalizedGlue

/-- For the bare-base variant, the normalized base really has the
selected literal formation and the actual query returns identity. -/
theorem eliminateUnital_unglueGlueIdentity
    {base : CutSource s decls} {part : CutSource (.face s formed.input.face) (decls.faceExtension formed.input.face)}
    {whole : SurfaceAt s formed.base} {localPart : SurfaceReading (.face s formed.input.face)}
    (boundary : GluePremises host.lexical formed (.ofDecorated whole.term) localPart)
    (baseAt : eliminateUnital host base = some (.ofDecorated whole.term))
    (partAt : eliminateUnital host part = some localPart) (fixed : formed.tree.unital = formed.tree)
    (identity : host.lexical.conversions.query whole.term.read.formation formed.base = some (FibrantIso.identity formed.input.base)) :
    ∃ before after, eliminateUnital host (.unglue (.glue formed base part)) = some before ∧
      eliminateUnital host base = some after ∧ NativeJoin (emitted before) (emitted after) := by
  let read : SurfaceReading s := .ofDecorated whole.term
  let identityBase : SurfaceAt s formed.base := ⟨_, .convert formed.base (FibrantIso.identity formed.input.base) whole.term, rfl⟩
  have checked : read.coerce host.lexical.conversions formed.base = some identityBase :=
    (read.coerce_exact _ _ identityBase).mpr ⟨_, identity, rfl⟩
  have chosen : boundary.whole = identityBase := Option.some.inj (boundary.baseChecked.symm.trans checked)
  have erases : NativeCutProof.IdentityErasure (ofReading (.ofDecorated boundary.whole.term)) (ofReading read) := by
    rw [chosen]
    have exactForm : whole.term.read.allowCuts.formation = formed.base := by
      rw [← whole.term.read.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate, whole.formation]
    let wrapper (goal : Derivation c formed.input.base) : NativeCutProof s :=
      ⟨_, _, .convert goal (FibrantIso.identity _) whole.term.read.allowCuts⟩
    change NativeCutProof.IdentityErasure (wrapper formed.base) (ofReading read)
    have actual : NativeCutProof.IdentityErasure (wrapper whole.term.read.allowCuts.formation) (ofReading read) :=
      .erase whole.term.read.allowCuts
    exact exactForm ▸ actual
  have removes : CompiledReadingConversion (.ofDecorated boundary.whole.term) read :=
    .single (.inl (NativeCutProof.withIdentityErasure_iff_compatible.mp (.inr erases.contextual)))
  have replay := unitalReading_preserves_completedMixedJoin (legacyCompiled_mixedJoin ((unitalUnglued_beta boundary fixed).trans removes))
  have finalWrapper := legacyCompiled_mixedJoin (erase_same_unital_wrapper (eliminateUnital_formation_fixed baseAt))
  exact ⟨_, read, checked_unital_unglue boundary baseAt partAt fixed, baseAt, canonicalJoin_trans replay finalWrapper⟩

/-- Recover the actual normalized whole and face premises, including
the selected boundary, from successful compilation of the Glue redex. -/
theorem eliminateUnital_unglueGlue_premises
    {base : CutSource s decls} {part : CutSource (.face s formed.input.face) (decls.faceExtension formed.input.face)}
    {result : SurfaceReading s} (accepted : eliminateUnital host (.unglue (.glue formed base part)) = some result) :
    ∃ whole localPart, eliminateUnital host base = some whole ∧ eliminateUnital host part = some localPart ∧
      Nonempty (GluePremises host.lexical formed whole localPart) := by
  change eliminateWith host unitalReading (.unglue (.glue formed base part)) = _ at accepted
  rw [eliminateWith] at accepted
  change ((eliminateUnital host (.glue formed base part)).bind SurfaceReading.unglue).map unitalReading = _ at accepted
  obtain ⟨_, readAt, _⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨glued, glueAt, _⟩ := Option.bind_eq_some_iff.mp readAt
  change eliminateWith host unitalReading (.glue formed base part) = some glued at glueAt
  rw [eliminateWith] at glueAt
  change ((eliminateUnital host base).bind (fun whole => (eliminateUnital host part).bind
    (fun localPart => CutBoundary.glue host.lexical formed whole localPart))).map unitalReading = _ at glueAt
  obtain ⟨before, resultAt, _⟩ := Option.map_eq_some_iff.mp glueAt
  obtain ⟨whole, wholeAt, partialChecked⟩ := Option.bind_eq_some_iff.mp resultAt
  obtain ⟨localPart, partAt, checked⟩ := Option.bind_eq_some_iff.mp partialChecked
  obtain ⟨boundary, _⟩ := (CutBoundary.glue_exact host.lexical formed whole localPart before).mp checked
  exact ⟨whole, localPart, wholeAt, partAt, ⟨boundary⟩⟩

/-- If both normalized observations agree with their original operands
and the registry respects unital keys, the actual original Glue
boundary test rechecks with exactly its original two sections. -/
theorem gluePremises_unital_of_sameObservation
    {whole nextWhole : SurfaceReading s} {part nextPart : SurfaceReading (.face s formed.input.face)}
    (legacy : GluePremises host.lexical formed whole part) (stable : host.lexical.conversions.RespectsUnital)
    (wholeObservation : whole.inferredMember.unital = nextWhole.inferredMember.unital)
    (partObservation : part.inferredMember.unital = nextPart.inferredMember.unital) :
    ∃ normalized : GluePremises host.lexical formed nextWhole nextPart,
      legacy.whole.member = normalized.whole.member ∧ legacy.localPart.member = normalized.localPart.member := by
  obtain ⟨nextBase, choseBase, sameBase, _⟩ := SurfaceReading.coerce_of_unital_eq stable wholeObservation legacy.baseChecked
  obtain ⟨nextSide, choseSide, sameSide, _⟩ := SurfaceReading.coerce_of_unital_eq stable partObservation legacy.partChecked
  have fits : DependentGlue.Compatible formed.input nextBase.member nextSide.member := by
    rw [← sameBase, ← sameSide]
    exact legacy.fits
  exact ⟨⟨nextBase, nextSide, choseBase, choseSide, legacy.boundary, legacy.offered, fits⟩, sameBase, sameSide⟩

namespace CodeExposurePrincipalOrigin

open OriginCompletion (canonicalCompiler)

private theorem glueCompiler_cutFree (written : CutSource s decls) (free : written.SourceCutFree) :
    eliminateCanonicalExposure host (scriptClass written) = eliminateUnital host (presented written) := by
  rw [compiler_presents, canonicalCompiler, ((presented_cutFree written).mpr free).canonicalUnital_eq]
  rfl

/-- Checked Glue beta is a principal edge of the joint graph with cut
equations, annotation normalization and checked code exposure. Both
ends use that graph's actual canonical compiler. -/
theorem unglueGlue
    {base : CutSource s decls} {part : CutSource (.face s formed.input.face) (decls.faceExtension formed.input.face)}
    {oldWhole whole : SurfaceReading s} {oldPart localPart : SurfaceReading (.face s formed.input.face)}
    (legacy : GluePremises host.lexical formed oldWhole oldPart)
    (oldBaseAt : Derives host base oldWhole) (oldPartAt : Derives host part oldPart)
    (normalized : GluePremises host.lexical formed whole localPart)
    (baseAt : eliminateUnital host (presented base) = some whole)
    (partAt : eliminateUnital host (presented part) = some localPart)
    (fixed : formed.tree.unital = formed.tree)
    {written : Expr .formation n s.dimensionCount}
    {metadata nextMetadata : Option (ExpectedType.StandardPathHead ⟨formed.input.base, formed.base⟩)}
    (expected : Forms host s decls written ⟨⟨formed.input.base, formed.base⟩, metadata⟩)
    (prepared : Forms host s decls (UniverseReduction.normalize written) ⟨⟨formed.input.base, formed.base⟩, nextMetadata⟩)
    (baseFree : base.SourceCutFree) (partFree : part.SourceCutFree) :
    PrincipalStep host (scriptClass (.unglue (.glue formed base part))) (scriptClass (.ascribeBuilt written base)) := by
  let first := CutSource.unglue (.glue formed base part)
  let next := CutSource.ascribeBuilt written base
  obtain ⟨before, after, firstAt, nextAt, joins⟩ := eliminateUnital_unglueGlue normalized baseAt partAt fixed prepared
  exact ⟨⟨first, next, .root (.unglue legacy expected oldBaseAt oldPartAt), rfl, rfl⟩, before, after,
    (glueCompiler_cutFree first ⟨baseFree, partFree⟩).trans firstAt,
    (glueCompiler_cutFree next baseFree).trans nextAt, joins⟩

/-- The identity Glue branch enters the same graph when the original
and normalized base each pass their actual literal identity query. -/
theorem unglueGlueIdentity
    {base : CutSource s decls} {part : CutSource (.face s formed.input.face) (decls.faceExtension formed.input.face)}
    {oldWhole whole : SurfaceAt s formed.base} {oldPart localPart : SurfaceReading (.face s formed.input.face)}
    (legacy : GluePremises host.lexical formed (.ofDecorated oldWhole.term) oldPart)
    (oldBaseAt : Derives host base (.ofDecorated oldWhole.term)) (oldPartAt : Derives host part oldPart)
    (oldIdentity : host.lexical.conversions.query oldWhole.term.read.formation formed.base = some (FibrantIso.identity formed.input.base))
    (normalized : GluePremises host.lexical formed (.ofDecorated whole.term) localPart)
    (baseAt : eliminateUnital host (presented base) = some (.ofDecorated whole.term))
    (partAt : eliminateUnital host (presented part) = some localPart)
    (identity : host.lexical.conversions.query whole.term.read.formation formed.base = some (FibrantIso.identity formed.input.base))
    (fixed : formed.tree.unital = formed.tree) (baseFree : base.SourceCutFree) (partFree : part.SourceCutFree) :
    PrincipalStep host (scriptClass (.unglue (.glue formed base part))) (scriptClass base) := by
  let first := CutSource.unglue (.glue formed base part)
  obtain ⟨before, after, firstAt, nextAt, joins⟩ := eliminateUnital_unglueGlueIdentity normalized baseAt partAt fixed identity
  exact ⟨⟨first, base, .root (.unglueIdentity legacy oldBaseAt oldPartAt oldIdentity), rfl, rfl⟩, before, after,
    (glueCompiler_cutFree first ⟨baseFree, partFree⟩).trans firstAt,
    (glueCompiler_cutFree base baseFree).trans nextAt, joins⟩

/-- An accepted canonical Glue redex itself supplies the necessary
normalized premises; the written reduct retains the original ascription. -/
theorem unglueGlue_of_accepted
    {base : CutSource s decls} {part : CutSource (.face s formed.input.face) (decls.faceExtension formed.input.face)}
    {oldWhole : SurfaceReading s} {oldPart : SurfaceReading (.face s formed.input.face)}
    (legacy : GluePremises host.lexical formed oldWhole oldPart)
    (oldBaseAt : Derives host base oldWhole) (oldPartAt : Derives host part oldPart)
    (fixed : formed.tree.unital = formed.tree)
    {written : Expr .formation n s.dimensionCount}
    {metadata nextMetadata : Option (ExpectedType.StandardPathHead ⟨formed.input.base, formed.base⟩)}
    (expected : Forms host s decls written ⟨⟨formed.input.base, formed.base⟩, metadata⟩)
    (prepared : Forms host s decls (UniverseReduction.normalize written) ⟨⟨formed.input.base, formed.base⟩, nextMetadata⟩)
    (baseFree : base.SourceCutFree) (partFree : part.SourceCutFree) {result : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host (scriptClass (.unglue (.glue formed base part))) = some result) :
    PrincipalStep host (scriptClass (.unglue (.glue formed base part))) (scriptClass (.ascribeBuilt written base)) := by
  let first := CutSource.unglue (.glue formed base part)
  change eliminateCanonicalExposure host (scriptClass first) = some result at accepted
  rw [glueCompiler_cutFree first ⟨baseFree, partFree⟩] at accepted
  change eliminateUnital host (.unglue (.glue formed (presented base) (presented part))) = some result at accepted
  obtain ⟨_, _, baseAt, partAt, ⟨normalized⟩⟩ := eliminateUnital_unglueGlue_premises accepted
  exact unglueGlue legacy oldBaseAt oldPartAt normalized baseAt partAt fixed expected prepared baseFree partFree

end CodeExposurePrincipalOrigin

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
