import CubicalNativeCanonicalFormationReplay
import CubicalUnitalKanPrincipalReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation UnitalPullStep)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath ReductionJoin)
open DependentPaths (Ambient Interval siteMap)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

noncomputable def canonicalIdentityWrapper (proof : NativeCutProof s) : NativeCutProof s :=
  ⟨_, _, .convert proof.proof.formation.unital (FibrantIso.identity proof.type) proof.proof⟩

private theorem wrapper_ofReading (read : SurfaceReading s) : canonicalIdentityWrapper (ofReading read) = ofReading (unitalReading read) := by
  have literal : read.term.read.allowCuts.formation = read.formation :=
    eq_of_heq (InferredMember.mk.inj (ofReading_inferred_exact read)).2.2
  change NativeCutProof.mk _ _ (.convert read.term.read.allowCuts.formation.unital (FibrantIso.identity _) read.term.read.allowCuts) =
    NativeCutProof.mk _ _ (.convert read.formation.unital (FibrantIso.identity _) read.term.read.allowCuts)
  rw [literal]

private theorem ordinary_identity_in_original {first next : NativeCutProof s} (move : IdentityErasure first next) :
    NativeWithCutSpecialization first next := by
  apply nativeWithCutSpecialization_iff_compatible.mpr
  exact move.contextual.weakenRoots (larger := cutSpecializationPackedRoots)
    (fun edge => .inl (.inl (.inr (.inl (.inl (.inl (.inl (.inl (.inr edge)))))))))

/-- An old native conversion to a representative at its exact unital
formation supplies an old conversion for the canonical identity wrapper.
The argument uses the same typed conversion frame on both proofs. -/
private theorem wrapper_conservative_of_fixedRepresentative {first next : NativeCutProof s}
    (conversion : SymmetricConversion NativeWithCutSpecialization first next)
    (fixed : next.proof.formation.unital = next.proof.formation) :
    SymmetricConversion NativeWithCutSpecialization (canonicalIdentityWrapper first) first := by
  have joined := completedMixed_join_iff_original.mpr conversion
  have observed := completedMixedJoin_preserves_unital joined
  cases first with
  | mk A value proof =>
    cases next with
    | mk B result witness =>
      obtain ⟨types, values, forms⟩ := InferredMember.mk.inj observed
      change A = B at types
      subst B
      have member : value = result := eq_of_heq values
      subst result
      have sameForm : proof.formation.unital = witness.formation :=
        (eq_of_heq forms : proof.formation.unital = witness.formation.unital).trans fixed
      let wrap (child : NativeJudgement true s value) :=
        NativeJudgement.convert proof.formation.unital (FibrantIso.identity A) child
      have moved := completedMixed_join_iff_original.mp (completedMixedJoin_underPremise joined wrap (fun edge =>
        .convert proof.formation.unital (FibrantIso.identity A) edge))
      have erase : IdentityErasure ⟨_, _, wrap witness⟩ ⟨_, _, witness⟩ := by
        unfold wrap
        rw [sameForm]
        exact .erase witness
      exact moved.trans ((ReductionPath.single (.inl (ordinary_identity_in_original erase))).trans conversion.reverse)

/-- The canonical identity-erasure rule is conservative on every old
conversion class with a representative already at an exact unital
formation. No assumption that the erased premise itself is fixed is needed. -/
theorem CanonicalFormationIdentity.conservative_of_fixedRepresentative {first next representative : NativeCutProof s}
    (erase : CanonicalFormationIdentity first next) (conversion : SymmetricConversion NativeWithCutSpecialization next representative)
    (fixed : representative.proof.formation.unital = representative.proof.formation) :
    SymmetricConversion NativeWithCutSpecialization first next := by
  cases erase with
  | erase proof => exact wrapper_conservative_of_fixedRepresentative conversion fixed

private theorem original_supplied_normalizes {A : Small c} (form : Derivation c A) (member : Section A) :
    SymmetricConversion NativeWithCutSpecialization
      (⟨A, member, .supplied form member⟩ : NativeCutProof s) ⟨A, member, .supplied form.unital member⟩ :=
  SymmetricConversion.of_path ((supplied_reaches_unital_quote (s := s) form member).lift id (fun edge =>
    .single (.inl (.inl (.inl (.inl edge.contextual))))))

private theorem wrapper_conservative_of_suppliedRepresentative {first : NativeCutProof s} {A : Small c}
    (form : Derivation c A) (member : Section A)
    (conversion : SymmetricConversion NativeWithCutSpecialization first ⟨A, member, .supplied form member⟩) :
    SymmetricConversion NativeWithCutSpecialization (canonicalIdentityWrapper first) first := by
  exact wrapper_conservative_of_fixedRepresentative (conversion.trans (original_supplied_normalizes form member))
    (UnitalPullStep.unital_idempotent form)

/-- A concrete sufficient condition available for arbitrary supplied
formations, including those with genuine adjacent pull redexes. -/
theorem CanonicalFormationIdentity.conservative_of_suppliedRepresentative {first next : NativeCutProof s} {A : Small c}
    (erase : CanonicalFormationIdentity first next) (form : Derivation c A) (member : Section A)
    (conversion : SymmetricConversion NativeWithCutSpecialization next ⟨A, member, .supplied form member⟩) :
    SymmetricConversion NativeWithCutSpecialization first next := by
  cases erase with
  | erase proof => exact wrapper_conservative_of_suppliedRepresentative form member conversion

private theorem reading_wrapper_conservative_of_supplied {read : SurfaceReading s} {A : Small c}
    (form : Derivation c A) (value : Section A)
    (conversion : SymmetricConversion NativeWithCutSpecialization (ofReading read) ⟨A, value, .supplied form value⟩) :
    SymmetricConversion NativeWithCutSpecialization (ofReading (unitalReading read)) (ofReading read) := by
  rw [← wrapper_ofReading]
  exact wrapper_conservative_of_suppliedRepresentative form value conversion

/-- A computed Path β redex with a supplied line has an actual
conservative certificate. Its selected formation may have a genuine
unital pullback contraction before the canonical identity wrapper. -/
theorem computedPath_supplied_canonicalWrapper_conservative {ambient : Ambient c} {value : Section ambient}
    (form : Derivation _ ambient) (position : Map c Interval)
    (code : MixedSubstitution.Code c s.dimension (siteMap position)) :
    let body : NativeJudgement false s.dimension value := .supplied form value
    let before := computedPathRedex body position
    SymmetricConversion NativeWithCutSpecialization (canonicalIdentityWrapper before) before := by
  intro body before
  let cut := computedPathCut body code
  let result : NativeCutProof s := ⟨_, value.pull (siteMap position), .supplied (.pull form (siteMap position)) (value.pull (siteMap position))⟩
  have beta : ComputedPathBeta before cut := .contract body position code
  have step := beta.compatible.weakenRoots (larger := specializedBoundaryRoots)
    (fun edge => .inl (.inl (.inl (.inl (.inl edge)))))
  have fusion := step.weakenRoots (larger := nativeFusionRoots) (fun edge => .inl (.inl edge))
  have old : NativeWithCutSpecialization before cut := .inl (.inl (.inl (.inl (.inl (.inl (.inr fusion))))))
  have structureCut : Step cut result := .atProof (.contract code body)
  have execute : NativeWithCutSpecialization cut result := .inl (.inl (.inl (.inl (.inl (.inl (.inl structureCut))))))
  exact wrapper_conservative_of_suppliedRepresentative (.pull form (siteMap position)) (value.pull (siteMap position))
    (.more (.inl old) (.single (.inl execute)))

private theorem cut_transport_of_old_conversion {old : Presheaf.{0}} {k : Nat} {source : Telescope old k}
    {first next : SurfaceReading source} {change : Map c old} (code : MixedSubstitution.Code c source change)
    (conversion : SymmetricConversion NativeWithCutSpecialization (ofReading first) (ofReading next)) :
    SymmetricConversion NativeWithCutSpecialization (ofReading (first.pull s change)) (ofReading (next.pull s change)) := by
  have joined := completedMixedJoin_structuralSpecialization (completedMixed_join_iff_original.mpr conversion) s code
  rw [structuralSpecialization_ofReading, structuralSpecialization_ofReading] at joined
  exact completedMixed_join_iff_original.mp joined

/-- Both actual normalization wrappers of a typed pull are old-native
conservative when its chosen original proof has an old conversion to
a supplied section. In particular this discharges the Kan intermediate
without new native rules for that actual wall class. -/
theorem normalizedPull_oldConversion_of_suppliedRepresentative {old : Presheaf.{0}} {k : Nat}
    {source : Telescope old k} (read : SurfaceReading source) {A : Small old} (form : Derivation old A) (value : Section A)
    (conversion : SymmetricConversion NativeWithCutSpecialization (ofReading read) ⟨A, value, .supplied form value⟩)
    {change : Map c old} (code : MixedSubstitution.Code c source change) :
    SymmetricConversion NativeWithCutSpecialization
      (ofReading (unitalReading ((unitalReading read).pull s change))) (ofReading (read.pull s change)) := by
  let supplied : SurfaceReading source := .ofDecorated (.given form value)
  have readToSupplied : SymmetricConversion NativeWithCutSpecialization (ofReading read) (ofReading supplied) := conversion
  have normalizedToRead := reading_wrapper_conservative_of_supplied form value conversion
  have moved := cut_transport_of_old_conversion (s := s) code normalizedToRead
  have literalToSupplied := cut_transport_of_old_conversion (s := s) code readToSupplied
  have suppliedPulled : ofReading (supplied.pull s change) = ⟨_, _, .supplied (.pull form change) (value.pull change)⟩ := by
    rw [← structuralSpecialization_ofReading]
    rfl
  have actualToSupplied := moved.trans literalToSupplied
  rw [suppliedPulled] at actualToSupplied
  have outer := reading_wrapper_conservative_of_supplied (.pull form change) (value.pull change) actualToSupplied
  exact outer.trans moved

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)
open CutBoundary (FullWall KanOperands KanPremises upperWallCut)
open RankedOriginCompletion (NativeJoin emitted)
open NativeCutProof (ofReading NativeWithCutSpecialization SymmetricConversion)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}
  {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)}

/-- When the actual normalized whole-wall input is a supplied section
and the recorded wall query preserves it by identity, both normalizing
wrappers of its upper cut are conservative over the original native
conversion. The supplied premise itself may have a nonfixed formation. -/
theorem selectedKanUpperCut_oldJoin_of_suppliedIdentity
    {arity : Nat} {cap : SurfaceReading s} {guards : Fin arity → WrittenFace s}
    {sides : ∀ i, SurfaceReading (.dimension (.face s (guards i).interpret.face))}
    (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, sides⟩) (index : Fin arity)
    (full : FullWall (guards index))
    (value : Section (ambient.expected.type.reindex (guards index).interpret.includeInterval))
    (suppliedWall : sides index = unitalReading
      (.ofDecorated (.given (.pull ambient.expected.form (guards index).interpret.includeInterval) value)))
    (identity : host.lexical.conversions.query
      (FormationCompiler.Derivation.pull ambient.expected.form (guards index).interpret.includeInterval).unital
      (.pull ambient.expected.form (guards index).interpret.includeInterval) = some (FibrantIso.identity _)) :
    let wall := SurfaceReading.ofDecorated (boundary.walls index).term
    let cut := upperWallCut decls (guards index) full
    NativeJoin (emitted (wall.pull s cut.geometry.map))
      (emitted (unitalReading ((unitalReading wall).pull s cut.geometry.map))) := by
  intro wall cut
  let form := FormationCompiler.Derivation.pull ambient.expected.form (guards index).interpret.includeInterval
  let localScope := (.dimension (.face s (guards index).interpret.face) : Telescope _ n)
  let original : SurfaceReading localScope := .ofDecorated (.given form value)
  let checked : SurfaceAt localScope form := ⟨_, .convert form (FibrantIso.identity _) (unitalReading original).term, rfl⟩
  have offered : (sides index).coerce host.lexical.conversions form = some checked := by
    rw [suppliedWall]
    exact ((unitalReading original).coerce_exact _ _ checked).mpr ⟨_, identity, rfl⟩
  have chosen : boundary.walls index = checked := Option.some.inj ((boundary.wallsChecked index).symm.trans offered)
  have plain := NativeCutProof.reading_wrapper_conservative_of_supplied (s := localScope) (read := original) form value (.refl _)
  let framed (proof : NativeJudgement true localScope value) := NativeJudgement.convert form (FibrantIso.identity _) proof
  have lifted := NativeCutProof.completedMixed_join_iff_original.mp
    (NativeCutProof.completedMixedJoin_underPremise (NativeCutProof.completedMixed_join_iff_original.mpr plain) framed
      (fun step => .convert form (FibrantIso.identity _) step))
  have erase : NativeCutProof.IdentityErasure ⟨_, _, framed original.term.read.allowCuts⟩ (ofReading original) := by
    unfold framed
    exact .erase original.term.read.allowCuts
  have checkedToSupplied : SymmetricConversion NativeWithCutSpecialization (ofReading wall) (ofReading original) := by
    change SymmetricConversion NativeWithCutSpecialization (ofReading (.ofDecorated (boundary.walls index).term)) _
    rw [chosen]
    exact lifted.trans (.single (.inl (NativeCutProof.ordinary_identity_in_original erase)))
  have both := NativeCutProof.normalizedPull_oldConversion_of_suppliedRepresentative (s := s) wall form value checkedToSupplied
    cut.geometry.code
  exact NativeCutProof.completedMixed_join_iff_original.mpr both.reverse

open CutBoundary (fullWallTarget upperWallFrame)
open DependentPaths (endpointSite)

/-- Actual normalized Kan β at a selected supplied wall preserves the
original native conversion without an additional middle-cut hypothesis. -/
theorem eliminateUnital_kanFull_of_suppliedIdentity {arity : Nat} {family : Expr .formation n (s.dimensionCount + 1)}
    {capCode : CutSource s decls} {guards : Fin arity → WrittenFace s}
    {walls : ∀ i, CutSource (.dimension (.face s (guards i).interpret.face))
      (decls.faceExtension (guards i).interpret.face).dimensionExtension}
    {sides : ∀ i, SurfaceReading (.dimension (.face s (guards i).interpret.face))}
    (familyAt : Forms host s.dimension decls.dimensionExtension family ambient)
    (capAt : eliminateUnital host capCode = some cap) (wallsAt : ∀ i, eliminateUnital host (walls i) = some (sides i))
    (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, sides⟩)
    (index : Fin arity) (full : FullWall (guards index))
    {wallType : Expr .formation n (s.dimensionCount + 1)} {upperType : Expr .formation n s.dimensionCount}
    {wallMetadata upperMetadata}
    (wallTypeAt : Forms host (.dimension (.face s (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension wallType
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallMetadata⟩)
    (upperTypeAt : Forms host s decls upperType ⟨⟨_, .pull ambient.expected.form (endpointSite c true)⟩, upperMetadata⟩)
    (offered : host.lexical.conversions.query
      (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval) (upperWallCut decls (guards index) full).geometry.map)
      (.pull ambient.expected.form (endpointSite c true)) =
      some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso)
    (stable : host.lexical.conversions.RespectsUnital)
    (value : Section (ambient.expected.type.reindex (guards index).interpret.includeInterval))
    (suppliedWall : sides index = unitalReading
      (.ofDecorated (.given (.pull ambient.expected.form (guards index).interpret.includeInterval) value)))
    (identity : host.lexical.conversions.query
      (FormationCompiler.Derivation.pull ambient.expected.form (guards index).interpret.includeInterval).unital
      (.pull ambient.expected.form (guards index).interpret.includeInterval) = some (FibrantIso.identity _)) :
    ∃ left right, eliminateUnital host (.compose family capCode guards walls) = some left ∧
      eliminateUnital host (fullWallTarget (guards index) full (walls index) wallType upperType) = some right ∧
      left.inferredMember = right.inferredMember ∧ NativeJoin (emitted left) (emitted right) := by
  have originalJoin := selectedKanUpperCut_oldJoin_of_suppliedIdentity (decls := decls) boundary index full value suppliedWall identity
  obtain ⟨left, right, leftAt, rightAt, observed, compare⟩ := eliminateUnital_kanFull_of_cutJoin
    familyAt capAt wallsAt boundary index full wallTypeAt upperTypeAt offered stable
  exact ⟨left, right, leftAt, rightAt, observed, compare originalJoin⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
