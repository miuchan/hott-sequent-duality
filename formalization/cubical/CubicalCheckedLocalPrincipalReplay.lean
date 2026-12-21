import CubicalCheckedLocalPreparation

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedLocalPreparation

open CutBoundary (PrincipalComputation)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {host : Host}

private def preparePair {domain : Small c} {family : Small domain.family.total}
    {head : Derivation c domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}
    (pair : PairPremises host head tail lhs rhs) :
    PairPremises host head tail (prepare host lhs) (prepare host rhs) :=
  ⟨pair.firstReading, pair.secondReading, pair.left, pair.right, derives pair.firstAccepted, pair.leftSelected,
    derives pair.secondAccepted, pair.rightSelected⟩

/-- All nine original written principal rules lift to the locally
prepared source and target. The selected lambda cut, dependent
projection fibre and whole Kan wall data are the original ones. -/
theorem principal {first next : CutSource scope decls} (step : PrincipalRoot host first next) :
    PrincipalRoot host (prepare host first) (prepare host next) := by
  cases step with
  | lambda body arg chosen script =>
    exact .lambda (derives body) (derives arg) chosen script
  | path body position =>
    exact .path (derives body) position
  | declaredPath family low high body boundary position =>
    exact .declaredPath (forms family) (derives low) (derives high) (derives body) boundary position
  | endpoint family low high body boundary position side endpoint formed =>
    cases side with
    | false =>
      exact .endpoint (forms family) (derives low) (derives high) (derives body) boundary position false endpoint (forms formed)
    | true =>
      exact .endpoint (forms family) (derives low) (derives high) (derives body) boundary position true endpoint (forms formed)
  | first pair expected =>
    exact .first (preparePair pair) (forms expected)
  | second pair expected =>
    exact .second (preparePair pair) (forms expected)
  | unglue boundary base whole localPart =>
    exact .unglue boundary (forms base) (derives whole) (derives localPart)
  | unglueIdentity boundary whole localPart identity =>
    exact .unglueIdentity boundary (derives whole) (derives localPart) identity
  | kanFull family cap walls boundary index entire wall upper offered =>
    exact .kanFull (forms family) (derives cap) (fun i => derives (walls i)) boundary index entire
      (forms wall) (forms upper) offered

/-- Preparing all annotations preserves an original contextual
principal step, including in a selected wall or under a dependent
term binder. Unchanged sibling wall trees remain unchanged. -/
theorem contextual {first next : CutSource scope decls} (step : ContextStep (principalRules host) first next) :
    ContextStep (principalRules host) (prepare host first) (prepare host next) := by
  induction step with
  | root step => exact .root (principal step)
  | ascribeBuilt type _ ih => exact .ascribeBuilt (annotation host _ type) ih
  | ascribeBuiltCode code _ ih => exact .ascribeBuiltCode (annotation host _ code) ih
  | cut change _ ih => exact .cut change ih
  | lambda head _ ih => exact .lambda head ih
  | applyFn arg _ ih => exact .applyFn (prepare host arg) ih
  | applyArg fn _ ih => exact .applyArg (prepare host fn) ih
  | pairLeft head tail right _ ih => exact .pairLeft head tail (prepare host right) ih
  | pairRight head tail left _ ih => exact .pairRight head tail (prepare host left) ih
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | @pathLower _ _ _ localDecls family upper body _ _ _ ih =>
    exact .pathLower (annotation host localDecls.dimensionExtension family) (prepare host upper) (prepare host body) ih
  | @pathUpper _ _ _ localDecls family lower body _ _ _ ih =>
    exact .pathUpper (annotation host localDecls.dimensionExtension family) (prepare host lower) (prepare host body) ih
  | @pathBody _ _ _ localDecls family lower upper _ _ _ ih =>
    exact .pathBody (annotation host localDecls.dimensionExtension family) (prepare host lower) (prepare host upper) ih
  | pathApply position _ ih => exact .pathApply position ih
  | glueBase formed part _ ih => exact .glueBase formed (prepare host part) ih
  | gluePart formed base _ ih => exact .gluePart formed (prepare host base) ih
  | unglue _ ih => exact .unglue ih
  | @composeCap _ _ _ _ localDecls family guards walls _ _ _ ih =>
    exact .composeCap (annotation host localDecls.dimensionExtension family) guards (fun i => prepare host (walls i)) ih
  | @composeWall _ _ _ _ localDecls family cap guards _ _ index _ others ih =>
    exact .composeWall (annotation host localDecls.dimensionExtension family) (prepare host cap) guards index ih
      (fun i different => congrArg (prepare host) (others i different))

theorem contextualPath {first next : CutSource scope decls}
    (path : ContextSteps (principalRules host) first next) :
    ContextSteps (principalRules host) (prepare host first) (prepare host next) :=
  path.lift (prepare host) (fun step => .single (contextual step))

/-- Independently recheck the prepared endpoint of any original
contextual principal step. The complete reading equality certifies
native conversion of the two emitted proofs, without assuming a
global preparation agreement. -/
theorem principalReplay {first next : CutSource scope decls}
    (step : ContextStep (principalRules host) first next) {before : SurfaceReading scope}
    (accepted : eliminate host (prepare host first) = some before) :
    ∃ after, eliminate host (prepare host next) = some after ∧ before.inferredMember = after.inferredMember ∧
      NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
        (NativeCutProof.ofReading before) (NativeCutProof.ofReading after) := by
  have compare := ((contextual step).toEquality (principalRules_sound host)).observe_eq
  rw [← observe_exact, ← observe_exact, accepted] at compare
  obtain ⟨after, checked, same⟩ := Option.map_eq_some_iff.mp compare.symm
  refine ⟨after, checked, same.symm, NativeCutProof.symmetricCutSpecialization_iff_unital.mpr ?_⟩
  rw [NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact, same]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedLocalPreparation
