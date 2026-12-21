import CubicalNativeCanonicalIdentityConservativity
import CubicalNativeCompatibleConversion

namespace NatCubical.Glue.Sections.FormationCompiler.Derivation

open ScheduledRussellProducts (Small)

private theorem nonpull_disjoint {old middle : Presheaf.{0}} {A : Small old} {B : Small middle}
    (form : Derivation old A) (head : form.rootIsPull = false) (body : Derivation middle B)
    (change : Map old middle) (equal : HEq form (Derivation.pull body change)) (types : A = B.reindex change) : False := by
  have packed : (⟨A, form⟩ : FormationWithType old) = ⟨_, Derivation.pull body change⟩ := Sigma.ext types equal
  have root := congrArg (fun tag : FormationWithType old => tag.2.rootIsPull) packed
  exact Bool.noConfusion (head.symm.trans root)

/-- A pull of an already fixed non-pull formation introduces no
unital redex when the interpreted map is not a geometric unit. -/
theorem unital_pull_of_fixed_nonpull_nonunit {old new : Presheaf.{0}} {A : Small old} (form : Derivation old A)
    {change : Map new old} (fixed : form.unital = form) (head : form.rootIsPull = false) (nonunit : ¬ UnitMap change) :
    (Derivation.pull form change).unital = .pull form change := by
  change (form.unital).pushPull change = _
  rw [fixed]
  cases form
  case pull => cases head
  all_goals rw [Derivation.pushPull, dite_eq_right nonunit]
  all_goals intro _ _ body outer equal types; exact nonpull_disjoint _ head body outer equal types

end NatCubical.Glue.Sections.FormationCompiler.Derivation

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation UnitalPullStep UnitMap)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open NativeJudgement (CompatibleStep)
open DependentPaths (Ambient Interval siteMap)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

/-- An actual old native conversion class has a representative whose
literal formation has no unital pullback redex. -/
def HasUnitalRepresentative (proof : NativeCutProof s) : Prop :=
  ∃ next : NativeCutProof s,
    SymmetricConversion NativeWithCutSpecialization proof next ∧ next.proof.formation.unital = next.proof.formation

/-- This sufficient class can be used on an actual canonical-wrapper
contraction in the original native conversion. -/
theorem CanonicalFormationIdentity.conservative_of_representable {first next : NativeCutProof s}
    (erase : CanonicalFormationIdentity first next) (ready : HasUnitalRepresentative next) :
    SymmetricConversion NativeWithCutSpecialization first next := by
  obtain ⟨_, conversion, fixed⟩ := ready
  exact erase.conservative_of_fixedRepresentative conversion fixed

theorem HasUnitalRepresentative.of_fixed {proof : NativeCutProof s}
    (fixed : proof.proof.formation.unital = proof.proof.formation) : HasUnitalRepresentative proof :=
  ⟨proof, .refl _, fixed⟩

theorem HasUnitalRepresentative.of_conversion {first next : NativeCutProof s}
    (ready : HasUnitalRepresentative next) (path : SymmetricConversion NativeWithCutSpecialization first next) :
    HasUnitalRepresentative first := by
  obtain ⟨normal, trailing, fixed⟩ := ready
  exact ⟨normal, path.trans trailing, fixed⟩

/-- The representative stays in the actual dependent proof fibre. -/
theorem HasUnitalRepresentative.in_fibre {A : Small c} {value : Section A} {proof : NativeJudgement true s value}
    (ready : HasUnitalRepresentative ⟨A, value, proof⟩) :
    ∃ normal : NativeJudgement true s value,
      SymmetricConversion NativeWithCutSpecialization ⟨A, value, proof⟩ ⟨A, value, normal⟩ ∧
        normal.formation.unital = normal.formation := by
  obtain ⟨next, conversion, fixed⟩ := ready
  have indexed : SymmetricConversion (Compatible cutSpecializationPackedRoots) _ _ := conversion.lift id
    (fun edge => .single (edge.imp nativeWithCutSpecialization_iff_compatible.mp nativeWithCutSpecialization_iff_compatible.mp))
  obtain ⟨normal, rfl, _⟩ := Compatible.symmetricConversion_fibre indexed
  exact ⟨normal, conversion, fixed⟩

private theorem original_underPremise {A : Small c} {value : Section A} {first next : NativeJudgement true s value}
    (path : SymmetricConversion NativeWithCutSpecialization ⟨A, value, first⟩ ⟨A, value, next⟩)
    {out : Presheaf.{0}} {m : Nat} {scope : Telescope out m} {B : Small out} {target : Section B}
    (plug : NativeJudgement true s value → NativeJudgement true scope target)
    (frame : ∀ {left right}, CompatibleStep cutSpecializationPackedRoots left right →
      CompatibleStep cutSpecializationPackedRoots (plug left) (plug right)) :
    SymmetricConversion NativeWithCutSpecialization ⟨B, target, plug first⟩ ⟨B, target, plug next⟩ :=
  completedMixed_join_iff_original.mp (completedMixedJoin_underPremise (completedMixed_join_iff_original.mpr path) plug frame)

private theorem original_structural {first next : NativeCutProof s} (step : Step first next) : NativeWithCutSpecialization first next :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl step))))))

private theorem original_literal {first next : NativeCutProof s} (step : LiteralNativeUnitalCut first next) :
    NativeWithCutSpecialization first next :=
  .inl (.inl (.inl (.inl (.inl (.inr step.compatible)))))

private theorem original_structuralPath {first next : NativeCutProof s} (path : ReductionPath Step first next) :
    SymmetricConversion NativeWithCutSpecialization first next :=
  path.lift id (fun edge => .single (.inl (original_structural edge)))

/-- A supplied premise carries its own actual formation reductions. -/
theorem HasUnitalRepresentative.supplied {A : Small c} (form : Derivation c A) (value : Section A) :
    HasUnitalRepresentative (⟨A, value, .supplied form value⟩ : NativeCutProof s) :=
  ⟨⟨A, value, .supplied form.unital value⟩,
    (supplied_reaches_unital_quote (s := s) form value).lift id
      (fun edge => .single (.inl (.inl (.inl (.inl (.inl edge.contextual)))))),
    UnitalPullStep.unital_idempotent form⟩

/-- Variable proofs also have the representative property. The old
unit-cut and structural schedules share one actual identity code;
structural execution supplies the correctly typed variable section. -/
theorem HasUnitalRepresentative.variable (index : Fin n) :
    HasUnitalRepresentative (⟨_, _, .variable s index⟩ : NativeCutProof s) := by
  let original : NativeCutProof s := ⟨_, _, .variable s index⟩
  let code := MixedSubstitution.Code.factor s (Map.identityMap c)
  let supplied : NativeCutProof s := ⟨_, (variableSection s index).pull (Map.identityMap c),
    .supplied (.pull (variableFormation s index) (Map.identityMap c)) _⟩
  have after : Step (original.underSubstitution s code) supplied := by
    exact .atProof (.contract code (.variable s index))
  have comparison : SymmetricConversion NativeWithCutSpecialization original supplied :=
    .more (.inr (original_literal (.eraseIdentity original code))) (.single (.inl (original_structural after)))
  exact (HasUnitalRepresentative.supplied (.pull (variableFormation s index) (Map.identityMap c))
    ((variableSection s index).pull (Map.identityMap c))).of_conversion comparison

/-- A lambda with fixed domain inherits its unital representative from
its actual dependent body. -/
theorem HasUnitalRepresentative.lambda {D : Small c} {E : Small D.family.total} {value : Section E}
    (head : Derivation c D) (fixed : head.unital = head) {body : NativeJudgement true (.term s D) value}
    (ready : HasUnitalRepresentative ⟨E, value, body⟩) :
    HasUnitalRepresentative (⟨_, _, .lambda head body⟩ : NativeCutProof s) := by
  obtain ⟨next, moves, targetFixed⟩ := ready.in_fibre
  refine ⟨⟨_, _, .lambda head next⟩, original_underPremise moves (NativeJudgement.lambda head) (fun edge => .lambda head edge), ?_⟩
  change Derivation.pi head.unital next.formation.unital = .pi head next.formation
  rw [fixed, targetFixed]

/-- The first component's representative keeps the very same selected
section. Thus the actual dependent second premise remains well typed. -/
theorem HasUnitalRepresentative.pair {D : Small c} {E : Small D.family.total} {left : Section D}
    {right : Section (E.reindex left.member)} (tail : Derivation _ E) (fixed : tail.unital = tail)
    {first : NativeJudgement true s left} (second : NativeJudgement true s right)
    (ready : HasUnitalRepresentative ⟨D, left, first⟩) :
    HasUnitalRepresentative (⟨_, _, .pair tail first second⟩ : NativeCutProof s) := by
  obtain ⟨next, moves, targetFixed⟩ := ready.in_fibre
  refine ⟨⟨_, _, .pair tail next second⟩, original_underPremise moves (fun p => .pair tail p second)
    (fun edge => .pairLeft tail second edge), ?_⟩
  change Derivation.sigma next.formation.unital tail.unital = .sigma next.formation tail
  rw [fixed, targetFixed]

/-- A computed Path introduces a formation from the whole actual
line, and its representative uses the same endpoint sections. -/
theorem HasUnitalRepresentative.path {A : Ambient c} {value : Section A} {body : NativeJudgement true s.dimension value}
    (ready : HasUnitalRepresentative ⟨A, value, body⟩) : HasUnitalRepresentative (⟨_, _, .path body⟩ : NativeCutProof s) := by
  obtain ⟨next, moves, targetFixed⟩ := ready.in_fibre
  refine ⟨⟨_, _, .path next⟩, original_underPremise moves NativeJudgement.path (fun edge => .path edge), ?_⟩
  simp only [NativeJudgement.formation, DependentPaths.formPath, Derivation.unital, targetFixed]

/-- The declared endpoint table stays literal. Its line representative
uses the same section and therefore retains the checked boundary fit. -/
theorem HasUnitalRepresentative.pathAt {A : Ambient c} {value : Section A} {body : NativeJudgement true s.dimension value}
    {ends : DependentPaths.Endpoints A} (boundary : ∀ side, NativeJudgement true s (ends side))
    (fit : DependentPaths.BoundaryMatches value ends) (ready : HasUnitalRepresentative ⟨A, value, body⟩) :
    HasUnitalRepresentative (⟨_, _, .pathAt boundary body fit⟩ : NativeCutProof s) := by
  obtain ⟨next, moves, targetFixed⟩ := ready.in_fibre
  refine ⟨⟨_, _, .pathAt boundary next fit⟩, original_underPremise moves (fun p => .pathAt boundary p fit)
    (fun edge => .pathBody boundary fit edge), ?_⟩
  simp only [NativeJudgement.formation, DependentPaths.formPath, Derivation.unital, targetFixed]

private theorem original_underSubstitution {old : Presheaf.{0}} {k : Nat} {source : Telescope old k}
    {first next : NativeCutProof source} (moves : SymmetricConversion NativeWithCutSpecialization first next)
    {change : Map c old} (code : MixedSubstitution.Code c source change) :
    SymmetricConversion NativeWithCutSpecialization (first.underSubstitution s code) (next.underSubstitution s code) := by
  have pull {left right : NativeCutProof source} (edge : NativeWithCutSpecialization left right) :
      NativeWithCutSpecialization (left.underSubstitution s code) (right.underSubstitution s code) :=
    nativeWithCutSpecialization_iff_compatible.mpr ((nativeWithCutSpecialization_iff_compatible.mp edge).underSubstitution s code)
  exact moves.lift (next := fun left right => NativeWithCutSpecialization left right ∨ NativeWithCutSpecialization right left)
    (fun proof => proof.underSubstitution s code) (fun edge => .single (edge.imp pull pull))

/-- A typed nonunit cut of an original class with a fixed non-pull
representative has an exact fixed representative. Both the cut itself
and its literal structural execution use the same original class. -/
theorem HasUnitalRepresentative.underSubstitution_nonunit {old : Presheaf.{0}} {k : Nat} {source : Telescope old k}
    {proof : NativeCutProof source} (ready : HasUnitalRepresentative proof)
    (head : proof.proof.formation.unital.rootIsPull = false)
    {change : Map c old} (code : MixedSubstitution.Code c source change) (nonunit : ¬ UnitMap change) :
    HasUnitalRepresentative (proof.underSubstitution s code) := by
  obtain ⟨before, moves, fixed⟩ := ready
  let retained := before.structuralSpecialization s change
  have observed := completedMixedJoin_preserves_unital (completedMixed_join_iff_original.mpr moves)
  have mark := congrArg (fun reading : InferredMember old => reading.formation.rootIsPull) observed
  have notPull : before.proof.formation.rootIsPull = false := by
    change proof.proof.formation.unital.rootIsPull = before.proof.formation.unital.rootIsPull at mark
    rw [fixed] at mark
    exact mark.symm.trans head
  have comparison := original_underSubstitution (s := s) moves code
  have structural := original_structuralPath (before.structuralSpecialization_reaches s code)
  have pulled : retained.proof.formation = .pull before.proof.formation change := by
    exact eq_of_heq (InferredMember.mk.inj (before.structuralSpecialization_inferred s change)).2.2
  refine ⟨retained, comparison.trans structural, ?_⟩
  rw [pulled]
  exact before.proof.formation.unital_pull_of_fixed_nonpull_nonunit fixed notPull nonunit

/-- The literal execution of the preceding cut admits the same old
representative, by the actual structural contraction path. -/
theorem HasUnitalRepresentative.structuralSpecialization_nonunit {old : Presheaf.{0}} {k : Nat} {source : Telescope old k}
    {proof : NativeCutProof source} (ready : HasUnitalRepresentative proof)
    (head : proof.proof.formation.unital.rootIsPull = false)
    {change : Map c old} (code : MixedSubstitution.Code c source change) (nonunit : ¬ UnitMap change) :
    HasUnitalRepresentative (proof.structuralSpecialization s change) :=
  (ready.underSubstitution_nonunit head code nonunit).of_conversion
    (original_structuralPath (proof.structuralSpecialization_reaches s code)).reverse

/-- Structural execution of any old conversion to a supplied proof
can use the supplied representative, even if the map is a unit or
its formation already contains a pull. -/
theorem HasUnitalRepresentative.structuralSpecialization_of_supplied {old : Presheaf.{0}} {k : Nat}
    {source : Telescope old k} {proof : NativeCutProof source} {A : Small old} (form : Derivation old A) (value : Section A)
    (moves : SymmetricConversion NativeWithCutSpecialization proof ⟨A, value, .supplied form value⟩)
    {change : Map c old} (code : MixedSubstitution.Code c source change) :
    HasUnitalRepresentative (proof.structuralSpecialization s change) := by
  let supplied : NativeCutProof source := ⟨A, value, .supplied form value⟩
  have source : SymmetricConversion NativeWithCutSpecialization (proof.underSubstitution s code) (supplied.underSubstitution s code) :=
    original_underSubstitution moves code
  have right : Step (supplied.underSubstitution s code) ⟨_, _, .supplied (.pull form change) (value.pull change)⟩ :=
    .atProof (.contract code (.supplied form value))
  have both := (original_structuralPath (proof.structuralSpecialization_reaches s code)).reverse.trans
    (source.trans (.single (.inl (original_structural right))))
  exact (HasUnitalRepresentative.supplied (.pull form change) (value.pull change)).of_conversion both

private theorem original_specialized {first next : NativeCutProof s} (step : Compatible specializedBoundaryRoots first next) :
    NativeWithCutSpecialization first next := by
  have move := step.weakenRoots (larger := nativeFusionRoots) (fun edge => .inl (.inl edge))
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inr move))))))

/-- Actual principal rules inherit the representative reached by their
literal target, including the selected dependent projection or Glue base. -/
theorem HasUnitalRepresentative.of_ordinaryBeta {first next : NativeCutProof s} (beta : OrdinaryBeta first next)
    (ready : HasUnitalRepresentative next) : HasUnitalRepresentative first := by
  have step : Compatible specializedBoundaryRoots first next :=
    (ordinaryPackedRoots.compatible beta beta.preserves_inferredMember).weakenRoots (larger := specializedBoundaryRoots)
      (fun edge => .inl (.inl (.inl (.inl (.inr edge)))))
  exact ready.of_conversion (.single (.inl (original_specialized step)))

theorem HasUnitalRepresentative.of_GlueBeta {first next : NativeCutProof s} (beta : GlueBeta first next)
    (ready : HasUnitalRepresentative next) : HasUnitalRepresentative first := by
  have step := (gluePackedRoots.compatible beta beta.preserves_inferredMember).weakenRoots (larger := specializedBoundaryRoots)
    (fun edge => .inl (.inl (.inr (.inl edge))))
  exact ready.of_conversion (.single (.inl (original_specialized step)))

/-- Computed Path beta uses the actual dimension cut of an arbitrary
representable, canonically non-pull line. This includes line proofs
whose representatives were obtained recursively from introductions. -/
theorem HasUnitalRepresentative.computedPathBeta_nonunit {A : Ambient c} {value : Section A}
    (body : NativeJudgement false s.dimension value) (position : Map c Interval)
    (code : MixedSubstitution.Code c s.dimension (siteMap position))
    (ready : HasUnitalRepresentative (packedCutFree body))
    (head : (packedCutFree body).proof.formation.unital.rootIsPull = false) (nonunit : ¬ UnitMap (siteMap position)) :
    HasUnitalRepresentative (computedPathRedex body position) := by
  have beta : ComputedPathBeta (computedPathRedex body position) (computedPathCut body code) := .contract body position code
  have step := beta.compatible.weakenRoots (larger := specializedBoundaryRoots) (fun edge => .inl (.inl (.inl (.inl (.inl edge)))))
  have target : HasUnitalRepresentative (computedPathCut body code) := ready.underSubstitution_nonunit head code nonunit
  exact target.of_conversion (.single (.inl (original_specialized step)))

/-- Ordinary application beta uses the same actual dependent body and
argument code; no replacement of the selected argument is involved. -/
theorem HasUnitalRepresentative.lambdaBeta_nonunit {D : Small c} {E : Small D.family.total}
    {bodyValue : Section E} {argument : Section D}
    (domain : Derivation c D) (body : NativeJudgement false (s.term D) bodyValue)
    (operand : NativeJudgement false s argument) (code : MixedSubstitution.Code c (s.term D) argument.member)
    (ready : HasUnitalRepresentative (packedCutFree body))
    (head : (packedCutFree body).proof.formation.unital.rootIsPull = false) (nonunit : ¬ UnitMap argument.member) :
    HasUnitalRepresentative (lambdaRedex domain body operand) := by
  have beta : OrdinaryBeta (lambdaRedex domain body operand) (lambdaCut body code) := .lambda domain body operand code
  have target : HasUnitalRepresentative (lambdaCut body code) := ready.underSubstitution_nonunit head code nonunit
  exact target.of_ordinaryBeta beta

theorem HasUnitalRepresentative.of_declaredPathRoot {first next : NativeCutProof s} (root : DeclaredPathRoot first next)
    (ready : HasUnitalRepresentative next) : HasUnitalRepresentative first := by
  have step := (declaredPathPackedRoots.compatible root root.preserves_inferredMember).weakenRoots
    (larger := specializedBoundaryRoots) (fun edge => .inl (.inl (.inl (.inr edge))))
  exact ready.of_conversion (.single (.inl (original_specialized step)))

theorem HasUnitalRepresentative.of_fullKanBeta {first next : NativeCutProof s} (beta : KanFullBeta first next)
    (ready : HasUnitalRepresentative next) : HasUnitalRepresentative first := by
  have step := (kanFullPackedRoots.compatible beta beta.preserves_inferredMember).weakenRoots (larger := specializedBoundaryRoots)
    (fun edge => .inl (.inl (.inr (.inr edge))))
  exact ready.of_conversion (.single (.inl (original_specialized step)))

/-- Path application has fixed formation when its actual selected
family is fixed with a non-pull head and its evaluation map is nonunit. -/
theorem HasUnitalRepresentative.pathApply_nonunit {lineContext : Presheaf.{0}} {A : Small lineContext}
    (form : Derivation lineContext A) (line : PathLine c A.family.projection)
    {value : Section (line.fibrant A.kan)} (proof : NativeJudgement true s value) (position : Map c Interval)
    (fixed : form.unital = form) (head : form.rootIsPull = false)
    (nonunit : ¬ UnitMap (DependentPaths.evaluationSite line position)) :
    HasUnitalRepresentative (⟨_, _, .pathApply form line proof position⟩ : NativeCutProof s) :=
  HasUnitalRepresentative.of_fixed (form.unital_pull_of_fixed_nonpull_nonunit fixed head nonunit)

/-- The actual upper Kan formation is fixed under the corresponding
conditions on its ambient line and upper-endpoint map. Every chosen
cap and ordered wall stays exactly as it was checked. -/
theorem HasUnitalRepresentative.kan_nonunit {arity : Nat} {A : Ambient c}
    (faces : Fin arity → DependentKan.Exterior c) (form : Derivation _ A)
    {cap : Section (A.reindex (DependentPaths.endpointSite c false))} {sides : DependentKan.Sides faces A}
    (lower : NativeJudgement true s cap)
    (walls : ∀ i, NativeJudgement true (.dimension (.face s (faces i).face)) (sides i))
    (fit : DependentKan.Valid faces cap sides)
    (fixed : form.unital = form) (head : form.rootIsPull = false)
    (nonunit : ¬ UnitMap (DependentPaths.endpointSite c true)) :
    HasUnitalRepresentative (⟨_, _, .kan faces form lower walls fit⟩ : NativeCutProof s) :=
  HasUnitalRepresentative.of_fixed (form.unital_pull_of_fixed_nonpull_nonunit fixed head nonunit)

/-- A Russell conclusion already has its literal selected universe-term
formation, even when the retained code and value proofs contain cuts. -/
theorem HasUnitalRepresentative.russell {carrier : Small c}
    (meaning : Map carrier.family.total russellUniverse.{0}) {code : Section carrier}
    (coded : NativeJudgement true s code) {value : Section (DependentRussell.selected code meaning)}
    (proof : NativeJudgement true s value) :
    HasUnitalRepresentative (⟨_, _, .russell meaning coded proof⟩ : NativeCutProof s) :=
  HasUnitalRepresentative.of_fixed rfl

namespace NonfixedProjectionExample

open PresheafNat (terminal fibrantNat)

private abbrev site := Telescope.empty terminal
private def forget (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩

private def numeral {context : Presheaf.{0}} : Section (fibrantNat.reindex (forget context)) :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- An actual first projection has a nonfixed formation when it
selects a lambda whose supplied body still contains an identity pull.
Its canonical wrapper expands using the genuine projection β and a
compatible retag in the dependent lambda body. -/
theorem firstProjection_nonfixed_wrapper_conservative :
    ∃ proof : NativeCutProof site,
      proof.proof.formation.unital ≠ proof.proof.formation ∧
      SymmetricConversion NativeWithCutSpecialization (canonicalIdentityWrapper proof) proof := by
  let domain := fibrantNat
  let family := fibrantNat.reindex (forget domain.family.total)
  let base : Derivation domain.family.total family := .given family
  let unit := UnitMap.identity domain.family.total
  let firstForm := Derivation.pull base (Map.identityMap domain.family.total)
  let firstBody : Section (family.reindex (Map.identityMap domain.family.total)) := (numeral (context := domain.family.total)).pull _
  let head : Derivation terminal domain := .given domain
  let abstraction : NativeJudgement false site (DependentPiSigma.lambda firstBody) :=
    .lambda head (.supplied firstForm firstBody)
  let rightFamily := fibrantNat.reindex (forget (domain.pi (family.reindex (Map.identityMap domain.family.total))).family.total)
  let tail := Derivation.given rightFamily
  let other := (numeral (context := (domain.pi (family.reindex (Map.identityMap domain.family.total))).family.total)).pull
    (DependentPiSigma.lambda firstBody).member
  let projected := firstRedex tail abstraction (.supplied (.pull tail (DependentPiSigma.lambda firstBody).member) other)
  have actual : HasUnitalRepresentative (packedCutFree abstraction) :=
    (HasUnitalRepresentative.supplied firstForm firstBody).lambda head rfl
  have beta : OrdinaryBeta projected (packedCutFree abstraction) := .first tail abstraction _
  have ready := actual.of_ordinaryBeta beta
  have step : UnitalPullStep projected.proof.formation (.pi head (unit.remove base)) :=
    .piBody head (.unit base unit)
  refine ⟨projected, ?_, (CanonicalFormationIdentity.erase projected.proof).conservative_of_representable ready⟩
  intro fixed
  rw [← fixed] at step
  exact UnitalPullStep.unital_terminal projected.proof.formation _ step

end NonfixedProjectionExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
