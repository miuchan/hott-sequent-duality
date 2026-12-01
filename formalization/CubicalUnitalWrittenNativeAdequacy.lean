import CubicalNativeMixedCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open NativeCutProof (NativeWithCutSpecialization ofReading CompletedMixedStep completedMixed
  completedMixed_join_iff_original)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
  {host : Host}

private theorem completedMixed_of_nativeJoin {first next : NativeCutProof s}
    (joined : ReductionJoin NativeWithCutSpecialization first next) :
    ReductionJoin CompletedMixedStep (completedMixed first) (completedMixed next) := by
  obtain ⟨_, left, right⟩ := joined
  exact completedMixed_join_iff_original.mpr
    ((NativeCutProof.SymmetricConversion.of_path left).trans (NativeCutProof.SymmetricConversion.of_path right).reverse)

/-- The source checker inserts a genuine identity conversion to the
normalized formation. Mixed native joins can be transported under
this conversion, with the actual target formation and section fixed. -/
theorem unitalReading_preserves_completedMixedJoin {first next : SurfaceReading s}
    (joined : ReductionJoin CompletedMixedStep (completedMixed (ofReading first)) (completedMixed (ofReading next))) :
    ReductionJoin CompletedMixedStep (completedMixed (ofReading (unitalReading first)))
      (completedMixed (ofReading (unitalReading next))) := by
  have observed := NativeCutProof.completedMixedJoin_preserves_unital joined
  rw [NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact] at observed
  cases first with
  | mk leftType leftValue leftTerm =>
    cases next with
    | mk rightType rightValue rightTerm =>
      change InferredMember.mk leftType leftValue leftTerm.read.formation.unital =
        InferredMember.mk rightType rightValue rightTerm.read.formation.unital at observed
      obtain ⟨typeEq, valueHEq, formationHEq⟩ := InferredMember.mk.inj observed
      subst rightType
      have valueEq := eq_of_heq valueHEq
      subst rightValue
      have formationEq := eq_of_heq formationHEq
      change ReductionJoin CompletedMixedStep
        (completedMixed ⟨_, _, .convert leftTerm.read.formation.unital (FibrantIso.identity leftType) leftTerm.read.allowCuts⟩)
        (completedMixed ⟨_, _, .convert rightTerm.read.formation.unital (FibrantIso.identity leftType) rightTerm.read.allowCuts⟩)
      rw [← formationEq]
      exact NativeCutProof.completedMixedJoin_underPremise joined
        (NativeJudgement.convert leftTerm.read.formation.unital (FibrantIso.identity leftType))
        (fun edge => .convert leftTerm.read.formation.unital (FibrantIso.identity leftType) edge)

private theorem mixedIdentityErasure {first next : NativeCutProof s} (deletion : NativeCutProof.IdentityErasure first next) :
    NativeWithCutSpecialization first next := by
  apply NativeCutProof.nativeWithCutSpecialization_iff_compatible.mpr
  exact deletion.contextual.weakenRoots (larger := NativeCutProof.cutSpecializationPackedRoots)
    (fun edge => .inl (.inl (.inr (.inl (.inl (.inl (.inl (.inl (.inr edge)))))))))

private theorem native_sameFormIdentity {read : SurfaceReading s} (fixed : read.formation.unital = read.formation) :
    NativeWithCutSpecialization (ofReading (unitalReading read)) (ofReading read) := by
  apply mixedIdentityErasure
  have literal : read.term.read.allowCuts.formation = read.formation :=
    eq_of_heq (InferredMember.mk.inj (NativeCutProof.ofReading_inferred_exact read)).2.2
  change NativeCutProof.IdentityErasure
    ⟨_, _, .convert read.formation.unital (FibrantIso.identity read.type) read.term.read.allowCuts⟩
    ⟨_, _, read.term.read.allowCuts⟩
  rw [fixed, ← literal]
  exact .erase read.term.read.allowCuts

private theorem sameForm_of_accepted {written : CutSource s decls} {read : SurfaceReading s}
    (accepted : eliminateUnital host written = some read) : read.formation.unital = read.formation := by
  have observed := eliminateUnital_exact host written
  rw [accepted] at observed
  have exactObserved : observeUnital host written = some read.inferredMember := observed.symm
  have normalized := observeUnital_fixed host written
  rw [exactObserved] at normalized
  exact eq_of_heq (InferredMember.mk.inj (Option.some.inj normalized)).2.2

private theorem eliminateUnital_cut_result (change : Lexical.SubstitutionContext)
    {written : CutSource change.source change.sourceDecls} {read : SurfaceReading change.source}
    (accepted : eliminateUnital host written = some read) :
    eliminateUnital host (.cut change written) = some (unitalReading (read.pull change.target change.geometry.map)) := by
  change eliminateWith host unitalReading (.cut change written) = some _
  simp only [eliminateWith]
  change ((eliminateUnital host written).map (fun read => read.pull change.target change.geometry.map)).map
    unitalReading = _
  rw [accepted]
  rfl

/-- The bare identity cut in the normalized-premise checker
replays to a native mixed join of the two actual emitted proofs. -/
theorem eliminateUnital_identityCut_mixedJoin {written : CutSource s decls} {read : SurfaceReading s}
    (accepted : eliminateUnital host written = some read) :
    ∃ output, eliminateUnital host (.cut (identityCutContext decls) written) = some output ∧
      ReductionJoin CompletedMixedStep (completedMixed (ofReading output)) (completedMixed (ofReading read)) := by
  let staged := read.pull s (Map.identityMap c)
  have joined := NativeCutProof.nativeIdentity_structural_join_all read.term.read (identityCutContext decls).geometry.code
  change ReductionJoin NativeWithCutSpecialization (ofReading read)
    ((ofReading read).structuralSpecialization s (Map.identityMap c)) at joined
  rw [NativeCutProof.structuralSpecialization_ofReading] at joined
  have native := unitalReading_preserves_completedMixedJoin (completedMixed_of_nativeJoin joined)
  have erase := native_sameFormIdentity (sameForm_of_accepted accepted)
  refine ⟨unitalReading staged, eliminateUnital_cut_result (identityCutContext decls) accepted, ?_⟩
  exact completedMixed_join_iff_original.mpr ((completedMixed_join_iff_original.mp native).reverse.trans (.single (.inl erase)))

/-- The same exact native comparison continues through an enclosing
mixed cut, using the actual typed substitution and compiler output. -/
theorem eliminateUnital_cut_preserves_completedMixedJoin (change : Lexical.SubstitutionContext)
    {first next : CutSource change.source change.sourceDecls} {left right : SurfaceReading change.source}
    (leftAccepted : eliminateUnital host first = some left) (rightAccepted : eliminateUnital host next = some right)
    (joined : ReductionJoin CompletedMixedStep (completedMixed (ofReading left)) (completedMixed (ofReading right))) :
    ∃ outLeft outRight, eliminateUnital host (.cut change first) = some outLeft ∧
      eliminateUnital host (.cut change next) = some outRight ∧
      ReductionJoin CompletedMixedStep (completedMixed (ofReading outLeft)) (completedMixed (ofReading outRight)) := by
  have moved := NativeCutProof.completedMixedJoin_structuralSpecialization joined change.target change.geometry.code
  rw [NativeCutProof.structuralSpecialization_ofReading, NativeCutProof.structuralSpecialization_ofReading] at moved
  exact ⟨_, _, eliminateUnital_cut_result change leftAccepted, eliminateUnital_cut_result change rightAccepted,
    unitalReading_preserves_completedMixedJoin moved⟩

/-- In the compiler that checks every intermediate premise, two
adjacent cuts replay when insertion of the normalized intermediate
formation preserves its native conversion class. -/
theorem eliminateUnital_fusion_of_middleJoin (first : Lexical.SubstitutionContext)
    {written : LexicalSubstitution first.m first.target.dimensionCount n s.dimensionCount}
    (geometry : LexicalSubstitution.Geometry first.target s written)
    {body : CutSource first.source first.sourceDecls} {read : SurfaceReading first.source}
    (accepted : eliminateUnital host body = some read)
    (middleJoin : ReductionJoin CompletedMixedStep
      (completedMixed (ofReading (unitalReading (read.pull first.target first.geometry.map))))
      (completedMixed (ofReading (read.pull first.target first.geometry.map)))) :
    ∃ staged fused,
      eliminateUnital host (.cut (first.next s decls geometry) (.cut first body)) = some staged ∧
      eliminateUnital host (.cut (first.thenDo s decls geometry) body) = some fused ∧
      ReductionJoin CompletedMixedStep (completedMixed (ofReading staged)) (completedMixed (ofReading fused)) := by
  have stagedToRaw := NativeCutProof.completedMixedJoin_structuralSpecialization middleJoin s geometry.code
  rw [NativeCutProof.structuralSpecialization_ofReading, NativeCutProof.structuralSpecialization_ofReading] at stagedToRaw
  have rawToFused := NativeCutProof.nativeComposite_structural_join_all (ofReading read) first.target s
    first.geometry.code geometry.code
  unfold NativeCutProof.stagedStructuralSpecialization at rawToFused
  rw [NativeCutProof.structuralSpecialization_ofReading, NativeCutProof.structuralSpecialization_ofReading,
    NativeCutProof.structuralSpecialization_ofReading] at rawToFused
  have combined := completedMixed_join_iff_original.mpr
    ((completedMixed_join_iff_original.mp stagedToRaw).trans
      (completedMixed_join_iff_original.mp (completedMixed_of_nativeJoin rawToFused)))
  exact ⟨_, _, eliminateUnital_cut_result (first.next s decls geometry) (eliminateUnital_cut_result first accepted),
    eliminateUnital_cut_result (first.thenDo s decls geometry) accepted,
    unitalReading_preserves_completedMixedJoin combined⟩

theorem eliminateUnital_fusion_of_fixed_middle (first : Lexical.SubstitutionContext)
    {written : LexicalSubstitution first.m first.target.dimensionCount n s.dimensionCount}
    (geometry : LexicalSubstitution.Geometry first.target s written)
    {body : CutSource first.source first.sourceDecls} {read : SurfaceReading first.source}
    (accepted : eliminateUnital host body = some read)
    (fixed : (read.pull first.target first.geometry.map).formation.unital =
      (read.pull first.target first.geometry.map).formation) :
    ∃ staged fused,
      eliminateUnital host (.cut (first.next s decls geometry) (.cut first body)) = some staged ∧
      eliminateUnital host (.cut (first.thenDo s decls geometry) body) = some fused ∧
      ReductionJoin CompletedMixedStep (completedMixed (ofReading staged)) (completedMixed (ofReading fused)) :=
  eliminateUnital_fusion_of_middleJoin first geometry accepted
    (completedMixed_of_nativeJoin ⟨_, .single (native_sameFormIdentity fixed), .refl _⟩)

/-- A name remains visible beneath any number of explicit cuts. -/
private def nameUnderCuts : {site : Presheaf.{0}} → {count : Nat} → {scope : Telescope site count} →
    {declarations : VariableDeclarations scope} → CutSource scope declarations → Option Nat
  | _, _, _, _, .cut _ body => nameUnderCuts body
  | _, _, _, _, .name label => some label
  | _, _, _, _, _ => none

private theorem ScriptEquivalent.nameUnderCuts_eq {first next : CutSource s decls} (same : ScriptEquivalent first next) :
    nameUnderCuts first = nameUnderCuts next := by
  induction same with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | cut _ _ _ _ _ term => exact term
  | _ => rfl

private theorem ContextStep.nameUnderCuts_eq {first next : CutSource s decls} (step : ContextStep unitalCutRoots first next) :
    nameUnderCuts first = nameUnderCuts next := by
  induction step with
  | root moved =>
    have cutEquation : UnitalCutShape _ _ := moved
    cases cutEquation <;> rfl
  | cut _ _ ih => exact ih
  | _ => rfl

private def classNameUnderCuts : ScriptClass s decls → Option Nat :=
  Quotient.lift nameUnderCuts (fun _ _ same => same.nameUnderCuts_eq)

private theorem classStep_nameUnderCuts_eq {first next : ScriptClass s decls}
    (step : QuotientScriptStep unitalCutRoots first next) : classNameUnderCuts first = classNameUnderCuts next := by
  obtain ⟨_, _, moved, rfl, rfl⟩ := step
  exact moved.nameUnderCuts_eq

private def UnitalScriptClass.nameUnderCuts : UnitalScriptClass s decls → Option Nat :=
  Quotient.lift classNameUnderCuts (fun _ _ path => by
    induction path with
    | refl => rfl
    | more edge _ rest =>
      exact (edge.elim classStep_nameUnderCuts_eq (fun reversed => (classStep_nameUnderCuts_eq reversed).symm)).trans rest)

theorem unitalScriptClass_distinguishes_names {first next : Nat} (different : first ≠ next) :
    unitalScriptClass (.name first : CutSource s decls) ≠ unitalScriptClass (.name next) := by
  intro same
  have label := congrArg UnitalScriptClass.nameUnderCuts same
  exact different (Option.some.inj label)

open NamedReflection (identityPayloadHost numeralRead)

/-- Normalizing every written premise still forgets a difference
between two accepted names. Their proof payloads differ by an actual
identity conversion, which the native calculus can delete. -/
theorem unitalCompiler_nameJoin_not_scriptEq (scope : Telescope c n) (declarations : VariableDeclarations scope) :
    let first : CutSource scope declarations := .name 0
    let next : CutSource scope declarations := .name 1
    ∃ left right, eliminateUnital identityPayloadHost first = some left ∧
      eliminateUnital identityPayloadHost next = some right ∧
      ReductionJoin CompletedMixedStep (completedMixed (ofReading left)) (completedMixed (ofReading right)) ∧
      unitalScriptClass first ≠ unitalScriptClass next := by
  intro first next
  let plain := numeralRead scope 7
  obtain ⟨aliased, aliasAccepted⟩ :
      ∃ value, identityPayloadHost.lexical.termName scope 1 = some value := ⟨_, rfl⟩
  have firstAccepted : eliminateUnital identityPayloadHost first = some (unitalReading plain) := by
    simp only [first, eliminateUnital, eliminateWith]
    rfl
  have nextAccepted : eliminateUnital identityPayloadHost next = some (unitalReading aliased) := by
    simp only [next, eliminateUnital, eliminateWith, aliasAccepted, Option.map_some]
  have deletion : NativeCutProof.IdentityErasure (ofReading aliased) (ofReading plain) := by
    have actual : identityPayloadHost.lexical.termName scope 1 =
      some (.ofDecorated (.convert plain.formation (FibrantIso.identity plain.type) plain.term)) := rfl
    rw [aliasAccepted] at actual
    rw [Option.some.inj actual]
    exact .erase plain.term.read.allowCuts
  have move := mixedIdentityErasure deletion
  have joined := completedMixed_of_nativeJoin
    (show ReductionJoin NativeWithCutSpecialization (ofReading plain) (ofReading aliased) from
      ⟨ofReading plain, .refl _, .single move⟩)
  exact ⟨_, _, firstAccepted, nextAccepted, unitalReading_preserves_completedMixedJoin joined,
    unitalScriptClass_distinguishes_names (by decide)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
