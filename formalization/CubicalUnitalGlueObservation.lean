import CubicalCanonicalGluePrincipalReplay
import CubicalCanonicalObservedReduction
import CubicalUnitalDeclaredPathReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation UnitalPullStep)
open CutBoundary (GluePremises)
open CodeExposurePrincipalOrigin (presented)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}
  {formed : DependentGlue.Formation c} {base : CutSource s decls}
  {part : CutSource (.face s formed.input.face) (decls.faceExtension formed.input.face)}
  {whole : SurfaceReading s} {localPart : SurfaceReading (.face s formed.input.face)}

/-- The actual normalized unglue head has the same Glue input and
extension as the checked introduction. Only its two annotations are
normalized. The selected base section therefore survives unchanged. -/
theorem eliminateUnital_unglue_observes_base (boundary : GluePremises host.lexical formed whole localPart)
    (baseAt : eliminateUnital host base = some whole) (partAt : eliminateUnital host part = some localPart) :
    ∃ read, eliminateUnital host (.unglue (.glue formed base part)) = some read ∧
      read.inferredMember = (SurfaceReading.ofDecorated boundary.whole.term).inferredMember.unital := by
  let normalized : DependentGlue.Formation c := {formed with base := formed.base.unital, part := formed.part.unital}
  let checked := unitalReading boundary.result
  let applied := SurfaceReading.ofDecorated (.unglue normalized checked.term)
  have shape : checked.term.read.formation = normalized.tree := rfl
  have selected := SurfaceReading.unglue_visible normalized checked.term shape
  have introAt : eliminateUnital host (.glue formed base part) = some checked := by
    change ((eliminateUnital host base).bind (fun baseRead => (eliminateUnital host part).bind
      (fun partRead => CutBoundary.glue host.lexical formed baseRead partRead))).map unitalReading = _
    rw [baseAt, partAt]
    rw [Option.bind_some, Option.bind_some]
    exact congrArg (Option.map unitalReading) ((CutBoundary.glue_exact _ _ _ _ _).mpr ⟨boundary, rfl⟩)
  refine ⟨unitalReading applied, ?_, ?_⟩
  · change ((eliminateUnital host (.glue formed base part)).bind SurfaceReading.unglue).map unitalReading = _
    rw [introAt, Option.bind_some]
    exact congrArg (Option.map unitalReading) selected
  · rw [unitalReading_inferred]
    have beta : applied.member = boundary.whole.member :=
      section_eq_of_member (DependentGlue.unglue_beta formed.input formed.extension _ _ boundary.fits)
    change InferredMember.mk _ applied.member formed.base.unital.unital =
      InferredMember.mk _ boundary.whole.member boundary.whole.term.read.formation.unital
    rw [beta, boundary.whole.formation, UnitalPullStep.unital_idempotent]
    rfl

theorem eliminateUnital_unglue_ascribed_observation (boundary : GluePremises host.lexical formed whole localPart)
    (baseAt : eliminateUnital host base = some whole) (partAt : eliminateUnital host part = some localPart)
    {written : Expr .formation n s.dimensionCount} {metadata : Option (ExpectedType.StandardPathHead ⟨formed.input.base, formed.base⟩)}
    (expected : Forms host s decls written ⟨⟨formed.input.base, formed.base⟩, metadata⟩) :
    ∃ left right, eliminateUnital host (.unglue (.glue formed base part)) = some left ∧
      eliminateUnital host (.ascribeBuilt written base) = some right ∧ left.inferredMember = right.inferredMember := by
  obtain ⟨read, before, observed⟩ := eliminateUnital_unglue_observes_base boundary baseAt partAt
  exact ⟨read, _, before, eliminateUnital_ascription_accepted expected baseAt boundary.baseChecked,
    observed.trans (unitalReading_inferred (.ofDecorated boundary.whole.term)).symm⟩

/-- The bare branch keeps the same actual base section when the
original identity query is replayed at normalized source keys. -/
theorem eliminateUnital_unglue_identity_observation (boundary : GluePremises host.lexical formed whole localPart)
    (baseAt : eliminateUnital host base = some whole) (partAt : eliminateUnital host part = some localPart)
    {oldBase : SurfaceAt s formed.base} (stable : host.lexical.conversions.RespectsUnital)
    (identity : host.lexical.conversions.query oldBase.term.read.formation formed.base = some (FibrantIso.identity formed.input.base))
    (observed : whole.inferredMember.unital = (SurfaceReading.ofDecorated oldBase.term).inferredMember.unital) :
    ∃ left, eliminateUnital host (.unglue (.glue formed base part)) = some left ∧ left.inferredMember = whole.inferredMember := by
  obtain ⟨left, before, kept⟩ := eliminateUnital_unglue_observes_base boundary baseAt partAt
  refine ⟨left, before, ?_⟩
  cases whole with
  | mk A value proof =>
    obtain ⟨sameType, _, sameGoal⟩ := InferredMember.mk.inj observed
    change A = formed.input.base at sameType
    subst A
    have query : host.lexical.conversions.query proof.read.formation formed.base = some (FibrantIso.identity formed.input.base) :=
      (stable.replay (eq_of_heq sameGoal) rfl).trans identity
    let chosen : SurfaceAt s formed.base := ⟨_, .convert formed.base (FibrantIso.identity formed.input.base) proof, rfl⟩
    have checked : (SurfaceReading.ofDecorated proof).coerce host.lexical.conversions formed.base = some chosen :=
      ((SurfaceReading.ofDecorated proof).coerce_exact _ _ chosen).mpr ⟨_, query, rfl⟩
    have selected : boundary.whole = chosen := Option.some.inj (boundary.baseChecked.symm.trans checked)
    rw [selected] at kept
    have sameValue : chosen.member = value := section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)
    change left.inferredMember = InferredMember.mk _ chosen.member formed.base.unital at kept
    rw [sameValue] at kept
    have goal : formed.base.unital = proof.read.formation := by
      rw [← oldBase.formation, ← (eq_of_heq sameGoal : proof.read.formation.unital = oldBase.term.read.formation.unital)]
      exact eliminateUnital_formation_fixed baseAt
    rw [goal] at kept
    exact kept

theorem ReplayedPrincipalRoot.unglue_ascribed_of_accepted
    {written : Expr .formation n s.dimensionCount} {metadata : Option (ExpectedType.StandardPathHead ⟨formed.input.base, formed.base⟩)}
    (legacy : PrincipalRoot host (.unglue (.glue formed base part)) (.ascribeBuilt written base))
    (expected : Forms host s decls (UniverseReduction.normalize written) ⟨⟨formed.input.base, formed.base⟩, metadata⟩)
    {read : SurfaceReading s}
    (accepted : eliminateUnital host (presented (.unglue (.glue formed base part))) = some read) :
    ReplayedPrincipalRoot host (.unglue (.glue formed base part)) (.ascribeBuilt written base) := by
  obtain ⟨_, _, baseAt, partAt, ⟨boundary⟩⟩ := eliminateUnital_unglueGlue_premises accepted
  obtain ⟨_, _, leftAt, rightAt, same⟩ := eliminateUnital_unglue_ascribed_observation boundary baseAt partAt expected
  exact ⟨legacy, PresentationOptionReplay.of_checked_join leftAt rightAt
    (NativeCutProof.PresentationReadingReplay.of_inferred_eq same).2⟩

theorem ReplayedPrincipalRoot.unglue_bare_of_accepted
    {oldBase : SurfaceAt s formed.base}
    (legacy : PrincipalRoot host (.unglue (.glue formed base part)) base)
    (stable : host.lexical.conversions.RespectsUnital)
    (identity : host.lexical.conversions.query oldBase.term.read.formation formed.base = some (FibrantIso.identity formed.input.base))
    (agrees : ∀ {actual}, eliminateUnital host (presented base) = some actual →
      actual.inferredMember.unital = (SurfaceReading.ofDecorated oldBase.term).inferredMember.unital)
    {read : SurfaceReading s}
    (accepted : eliminateUnital host (presented (.unglue (.glue formed base part))) = some read) :
    ReplayedPrincipalRoot host (.unglue (.glue formed base part)) base := by
  obtain ⟨_, _, baseAt, partAt, ⟨boundary⟩⟩ := eliminateUnital_unglueGlue_premises accepted
  obtain ⟨_, leftAt, same⟩ := eliminateUnital_unglue_identity_observation boundary baseAt partAt stable identity (agrees baseAt)
  exact ⟨legacy, PresentationOptionReplay.of_checked_join leftAt baseAt
    (NativeCutProof.PresentationReadingReplay.of_inferred_eq same).2⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
