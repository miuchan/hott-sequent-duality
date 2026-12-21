import CubicalCanonicalUnitalReplay
import CubicalUnitalGluePrincipalReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (GluePremises)
open CodeExposurePrincipalOrigin (presented)
open NativeCutProof (canonicalFormation_join_of_mixed)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}
  {formed : DependentGlue.Formation c} {base : CutSource s decls}
  {part : CutSource (.face s formed.input.face) (decls.faceExtension formed.input.face)}

/-- Acceptance of the full canonical redex recovers its actual
prepared Glue boundary, including the checked base and face section. -/
theorem preparedGlueBoundary_of_accepted {read : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host (scriptClass (.unglue (.glue formed base part))) = some read) :
    ∃ whole localPart,
      eliminateUnital host (presented base) = some whole ∧ eliminateUnital host (presented part) = some localPart ∧
      Nonempty (GluePremises host.lexical formed whole localPart) := by
  let source : CutSource s decls := .unglue (.glue formed base part)
  obtain ⟨_, checked, _⟩ := (eliminateCanonicalExposure_prepared_replay host source).recheck accepted
  exact eliminateUnital_unglueGlue_premises checked

theorem ReplayedPrincipalRoot.unglue
    {written : Expr .formation n s.dimensionCount} {metadata : Option (ExpectedType.StandardPathHead ⟨formed.input.base, formed.base⟩)}
    (legacy : PrincipalRoot host (.unglue (.glue formed base part)) (.ascribeBuilt written base))
    (fixed : formed.tree.unital = formed.tree)
    (expected : Forms host s decls (UniverseReduction.normalize written) ⟨⟨formed.input.base, formed.base⟩, metadata⟩)
    {read : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host (scriptClass (.unglue (.glue formed base part))) = some read) :
    ReplayedPrincipalRoot host (.unglue (.glue formed base part)) (.ascribeBuilt written base) := by
  obtain ⟨_, _, baseAt, partAt, ⟨boundary⟩⟩ := preparedGlueBoundary_of_accepted accepted
  obtain ⟨_, _, firstAt, nextAt, joins⟩ := eliminateUnital_unglueGlue boundary baseAt partAt fixed expected
  exact ReplayedPrincipalRoot.of_prepared_join legacy firstAt nextAt (canonicalFormation_join_of_mixed joins)

private theorem fixed_glue_base (fixed : formed.tree.unital = formed.tree) : formed.base.unital = formed.base := by
  change FormationCompiler.Derivation.glue formed.base.unital formed.part.unital formed.extension =
    FormationCompiler.Derivation.glue formed.base formed.part formed.extension at fixed
  injection fixed

/-- The original identity query is replayed on the actual normalized
base. Its proof at that formation is recovered from the observation,
and the face section is read from the accepted canonical redex. -/
theorem ReplayedPrincipalRoot.unglueIdentity
    {oldBase : SurfaceAt s formed.base}
    (legacy : PrincipalRoot host (.unglue (.glue formed base part)) base)
    (fixed : formed.tree.unital = formed.tree) (stable : host.lexical.conversions.RespectsUnital)
    (identity : host.lexical.conversions.query oldBase.term.read.formation formed.base = some (FibrantIso.identity formed.input.base))
    (observed : (eliminateUnital host (presented base)).map SurfaceReading.inferredMember =
      some (SurfaceReading.ofDecorated oldBase.term).inferredMember.unital)
    {read : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host (scriptClass (.unglue (.glue formed base part))) = some read) :
    ReplayedPrincipalRoot host (.unglue (.glue formed base part)) base := by
  obtain ⟨whole, _, baseAt, partAt, ⟨boundary⟩⟩ := preparedGlueBoundary_of_accepted accepted
  rw [baseAt] at observed
  have exactObs := Option.some.inj observed
  have same : whole.inferredMember = InferredMember.mk formed.input.base oldBase.member formed.base := by
    change whole.inferredMember = InferredMember.mk formed.input.base oldBase.member oldBase.term.read.formation.unital at exactObs
    rw [oldBase.formation, fixed_glue_base fixed] at exactObs
    exact exactObs
  cases whole with
  | mk A value proof =>
    obtain ⟨types, _, shapes⟩ := InferredMember.mk.inj same
    change A = formed.input.base at types
    subst A
    have form : proof.read.formation = formed.base := eq_of_heq shapes
    let checked : SurfaceAt s formed.base := ⟨value, proof, form⟩
    have query : host.lexical.conversions.query proof.read.formation formed.base = some (FibrantIso.identity formed.input.base) := by
      rw [← stable.replay (congrArg FormationCompiler.Derivation.unital (oldBase.formation.trans form.symm)) rfl]
      exact identity
    obtain ⟨_, _, firstAt, nextAt, joins⟩ := eliminateUnital_unglueGlueIdentity (whole := checked) boundary baseAt partAt fixed query
    exact ReplayedPrincipalRoot.of_prepared_join legacy firstAt nextAt (canonicalFormation_join_of_mixed joins)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
