import CubicalNativeUnitalRepresentatives

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open SimpleFunctions (ReductionJoin ReductionPath)
open DependentPaths (Ambient Endpoints BoundaryMatches computedEndpoints endpointPosition endpointSite siteMap)
open Russell.UATransport (intervalProduct)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

private def forgetDimension (context : Presheaf.{0}) : Map (intervalProduct context) context :=
  ⟨Prod.fst, fun _ _ => rfl⟩

private theorem original_structural {first next : NativeCutProof s} (step : Step first next) : NativeWithCutSpecialization first next :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl step))))))

private theorem original_structuralPath {first next : NativeCutProof s} (path : ReductionPath Step first next) :
    SymmetricConversion NativeWithCutSpecialization first next :=
  path.lift id (fun step => .single (.inl (original_structural step)))

private theorem original_unit {proof : NativeCutProof s} (code : MixedSubstitution.Code c s (Map.identityMap c)) :
    NativeWithCutSpecialization (proof.underSubstitution s code) proof :=
  .inl (.inl (.inl (.inl (.inl (.inr (LiteralNativeUnitalCut.eraseIdentity proof code).compatible)))))

private theorem original_declaredPath {first next : NativeCutProof s} (move : DeclaredPathRoot first next) :
    NativeWithCutSpecialization first next := by
  have step := (declaredPathPackedRoots.compatible move move.preserves_inferredMember).weakenRoots
    (larger := specializedBoundaryRoots) (fun edge => .inl (.inl (.inl (.inr edge))))
  have base := step.weakenRoots (larger := nativeFusionRoots) (fun edge => .inl (.inl edge))
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inr base))))))

private theorem original_of_join {first next : NativeCutProof s} (joined : ReductionJoin NativeWithCutSpecialization first next) :
    SymmetricConversion NativeWithCutSpecialization first next := by
  obtain ⟨_, left, right⟩ := joined
  exact (SymmetricConversion.of_path left).trans (SymmetricConversion.of_path right).reverse

private theorem stageConstantEndpoint_oldConversion (proof : NativeCutProof s) (side : Bool) :
    SymmetricConversion NativeWithCutSpecialization proof
      (proof.stagedStructuralSpecialization s.dimension s (forgetDimension c) (endpointSite c side)) := by
  let first := MixedSubstitution.Code.factor s (forgetDimension c)
  let next := MixedSubstitution.Code.factor s.dimension (endpointSite c side)
  let unit := MixedSubstitution.Code.factor s (Map.identityMap c)
  have composition : (endpointSite c side).thenMap (forgetDimension c) = Map.identityMap c :=
    Map.equal_of_apply_eq fun _ => rfl
  have staged := nativeComposite_structural_join_all proof s.dimension s first next
  rw [composition] at staged
  have toIdentity := original_structuralPath (proof.structuralSpecialization_reaches s unit)
  have fromUnit : SymmetricConversion NativeWithCutSpecialization proof (proof.underSubstitution s unit) :=
    .single (.inr (original_unit unit))
  exact fromUnit.trans (toIdentity.trans (original_of_join staged).reverse)

private theorem specialized_requotes {old : Presheaf.{0}} {k : Nat} {source : Telescope old k}
    (proof : NativeCutProof source) (change : Map c old) :
    packedCutFree (proof.structuralSpecialization s change).proof.normalizeCuts = proof.structuralSpecialization s change := by
  change NativeCutProof.mk _ _ (proof.proof.normalizeCuts.eliminateAlong s change).allowCuts.normalizeCuts.allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]
  rfl

/-- The old native rules already relate every proof to a supplied
representative. Use a supplied constant line in a declared Path, with
its endpoints given by the actual twice-specialized original proof.
The endpoint rule reads that proof while beta reads the supplied line. -/
theorem oldConversion_has_suppliedRepresentative (proof : NativeCutProof s) :
    ∃ (A : ScheduledRussellProducts.Small c) (form : Derivation c A) (value : Section A),
      SymmetricConversion NativeWithCutSpecialization proof ⟨A, value, .supplied form value⟩ := by
  let first := forgetDimension c
  let lifted := proof.structuralSpecialization s.dimension first
  let family : Ambient c := proof.type.reindex first
  let value : Section family := proof.member.pull first
  let formed : Derivation (intervalProduct c) family := .pull proof.proof.formation first
  let ends := computedEndpoints value
  let body : NativeJudgement false s.dimension value := .supplied formed value
  let boundary (side : Bool) : NativeJudgement false s (ends side) :=
    (lifted.structuralSpecialization s (endpointSite c side)).proof.normalizeCuts
  let fit : BoundaryMatches value ends := fun _ => rfl
  let position := endpointPosition c false
  let code := MixedSubstitution.Code.factor s.dimension (siteMap position)
  let redex := declaredPathRedex boundary body fit position
  let selected : NativeCutProof s := packedCutFree (boundary false)
  let cut := computedPathCut body code
  have selectedForm : (boundary false).formation = .pull body.formation (endpointSite c false) := by
    have original : lifted.proof.formation = formed :=
      eq_of_heq (InferredMember.mk.inj (proof.structuralSpecialization_inferred s.dimension first)).2.2
    have restriction : (lifted.structuralSpecialization s (endpointSite c false)).proof.formation =
        .pull lifted.proof.formation (endpointSite c false) :=
      eq_of_heq (InferredMember.mk.inj (lifted.structuralSpecialization_inferred s (endpointSite c false))).2.2
    change (lifted.structuralSpecialization s (endpointSite c false)).proof.normalizeCuts.formation = _
    rw [NativeJudgement.normalizeCuts_formation, restriction, original]
    rfl
  have endpoint : DeclaredPathRoot redex selected := .endpoint boundary body fit false selectedForm
  have beta : DeclaredPathRoot redex cut := .beta boundary body fit position code
  have implements : selected = proof.stagedStructuralSpecialization s.dimension s first (endpointSite c false) :=
    specialized_requotes lifted (endpointSite c false)
  have sameOld := stageConstantEndpoint_oldConversion proof false
  change SymmetricConversion NativeWithCutSpecialization proof
    (proof.stagedStructuralSpecialization s.dimension s first (endpointSite c false)) at sameOld
  rw [← implements] at sameOld
  let resultForm := Derivation.pull formed (siteMap position)
  let resultValue := value.pull (siteMap position)
  let result : NativeCutProof s := ⟨_, resultValue, .supplied resultForm resultValue⟩
  have execute : Step cut result := .atProof (.contract code body)
  exact ⟨_, resultForm, resultValue, sameOld.trans (.more (.inr (original_declaredPath endpoint))
    (.more (.inl (original_declaredPath beta)) (.single (.inl (original_structural execute)))))⟩

/-- Unpack the supplied representative at the literal original type
and section, using the preservation proved for the old signed rules. -/
theorem oldConversion_has_exact_suppliedRepresentative (proof : NativeCutProof s) :
    ∃ form : Derivation c proof.type,
      SymmetricConversion NativeWithCutSpecialization proof ⟨proof.type, proof.member, .supplied form proof.member⟩ := by
  obtain ⟨A, form, value, conversion⟩ := oldConversion_has_suppliedRepresentative proof
  have observed := completedMixedJoin_preserves_unital (completedMixed_join_iff_original.mpr conversion)
  obtain ⟨typeEq, valueHEq, _⟩ := InferredMember.mk.inj observed
  change proof.type = A at typeEq
  subst A
  have valueEq : proof.member = value := eq_of_heq valueHEq
  subst value
  exact ⟨form, conversion⟩

/-- The old typed conversion reaches the canonical supplied reading
of the whole unital observation, by the actual endpoint/beta witness
followed by its finite formation retagging. -/
theorem oldConversion_to_quoteUnitalLeaf (proof : NativeCutProof s) :
    SymmetricConversion NativeWithCutSpecialization proof (quoteUnitalLeaf proof.inferredMember s) := by
  obtain ⟨A, form, value, conversion⟩ := oldConversion_has_suppliedRepresentative proof
  let supplied : NativeCutProof s := ⟨A, value, .supplied form value⟩
  have observed := completedMixedJoin_preserves_unital (completedMixed_join_iff_original.mpr conversion)
  have sameQuote : quoteUnitalLeaf proof.inferredMember s = quoteUnitalLeaf supplied.inferredMember s :=
    quoteUnitalLeaf_preserves observed
  have actual : ReductionPath NativeWithCutSpecialization supplied (quoteUnitalLeaf supplied.inferredMember s) :=
    (supplied_reaches_unital_quote (s := s) form value).lift id
      (fun edge => .single (.inl (.inl (.inl (.inl edge.contextual)))))
  rw [sameQuote]
  exact conversion.trans (SymmetricConversion.of_path actual)

/-- Equality of the complete unital observation characterizes finite
symmetric conversion of actual original native proofs. This is a
statement about signed paths of the existing directed rules. -/
theorem symmetricCutSpecialization_iff_unital {first next : NativeCutProof s} :
    SymmetricConversion NativeWithCutSpecialization first next ↔
      first.inferredMember.unital = next.inferredMember.unital := by
  constructor
  · intro move
    exact completedMixedJoin_preserves_unital (completedMixed_join_iff_original.mpr move)
  · intro same
    have quoted := quoteUnitalLeaf_preserves (s := s) same
    have left := oldConversion_to_quoteUnitalLeaf first
    have right := oldConversion_to_quoteUnitalLeaf next
    rw [quoted] at left
    exact left.trans right.reverse

/-- Every canonical formation wrapper erasure has a witness in the
original native symmetric conversion. -/
theorem CanonicalFormationIdentity.conservative {first next : NativeCutProof s}
    (erase : CanonicalFormationIdentity first next) : SymmetricConversion NativeWithCutSpecialization first next :=
  symmetricCutSpecialization_iff_unital.mpr erase.preserves_unital

/-- The extension's compatible canonical wrapper rules add no equations
to the original finite symmetric conversion, without a rank hypothesis. -/
theorem nativeWithCanonicalFormation_conversion_iff_original {first next : NativeCutProof s} :
    SymmetricConversion NativeWithCanonicalFormation first next ↔ SymmetricConversion NativeWithCutSpecialization first next := by
  constructor
  · intro path
    apply symmetricCutSpecialization_iff_unital.mpr
    have observed {before after : NativeCutProof s} (path : SymmetricConversion NativeWithCanonicalFormation before after) :
        before.inferredMember.unital = after.inferredMember.unital := by
      induction path with
      | refl => rfl
      | more step _ tail =>
        exact (step.elim nativeWithCanonicalFormation_preserves_unital
          (fun backwards => (nativeWithCanonicalFormation_preserves_unital backwards).symm)).trans tail
    exact observed path
  · intro path
    have retain {before after : NativeCutProof s} (move : NativeWithCutSpecialization before after) :
        NativeWithCanonicalFormation before after := .inl (.inl (.inl (.inl move)))
    exact path.lift id (fun step => .single (step.imp retain retain))

/-- The presentation completion reflects precisely the old native
conversion, with no change to the criterion of full unital inference. -/
theorem canonicalFormation_join_iff_original {first next : NativeCutProof s} :
    ReductionJoin CanonicalFormationStep (canonicalFormationClass first) (canonicalFormationClass next) ↔
      SymmetricConversion NativeWithCutSpecialization first next :=
  canonicalFormation_join_iff_conversion.trans nativeWithCanonicalFormation_conversion_iff_original

theorem canonicalFormation_join_iff_unital {first next : NativeCutProof s} :
    ReductionJoin CanonicalFormationStep (canonicalFormationClass first) (canonicalFormationClass next) ↔
      first.inferredMember.unital = next.inferredMember.unital :=
  canonicalFormation_join_iff_original.trans symmetricCutSpecialization_iff_unital

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
