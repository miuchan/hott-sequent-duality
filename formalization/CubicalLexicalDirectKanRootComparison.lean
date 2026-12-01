import CubicalLexicalDirectKanAnnotationPeaks
import CubicalLexicalDirectEmptyPath
import CubicalLexicalDirectMixedConversion
import CubicalParameterFullWallSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall KanPremises fullWallTarget)
open DependentPaths (endpointSite)
open Russell.UATransport (intervalProduct)
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

local notation "repaired" => withAscriptionAliases (withEndpointRepair host) host writtenFormationRank

private theorem fullWall_ascriptions_join {line : Lexical.TypeReading (intervalProduct context)}
    {leftFace rightFace : WrittenFace scope}
    {leftWall : CutSource (.dimension (.face scope leftFace.interpret.face))
      (decls.faceExtension leftFace.interpret.face).dimensionExtension}
    {rightWall : CutSource (.dimension (.face scope rightFace.interpret.face))
      (decls.faceExtension rightFace.interpret.face).dimensionExtension}
    {leftCode rightCode : Expr .formation count (scope.dimensionCount + 1)}
    {leftMetadata : Option (ExpectedType.StandardPathHead
      ⟨_, .pull line.expected.form leftFace.interpret.includeInterval⟩)}
    {rightMetadata : Option (ExpectedType.StandardPathHead
      ⟨_, .pull line.expected.form rightFace.interpret.includeInterval⟩)}
    (leftAt : Forms host (.dimension (.face scope leftFace.interpret.face))
      (decls.faceExtension leftFace.interpret.face).dimensionExtension leftCode
      ⟨⟨_, .pull line.expected.form leftFace.interpret.includeInterval⟩, leftMetadata⟩)
    (rightAt : Forms host (.dimension (.face scope rightFace.interpret.face))
      (decls.faceExtension rightFace.interpret.face).dimensionExtension rightCode
      ⟨⟨_, .pull line.expected.form rightFace.interpret.includeInterval⟩, rightMetadata⟩)
    {read : SurfaceReading (.dimension (.face scope leftFace.interpret.face))}
    {selected : SurfaceAt (.dimension (.face scope leftFace.interpret.face))
      (.pull line.expected.form leftFace.interpret.includeInterval)}
    (checked : Derives host leftWall read)
    (chosen : read.coerce host.lexical.conversions
      (.pull line.expected.form leftFace.interpret.includeInterval) = some selected)
    (sameWall : HEq leftWall rightWall) :
    ∀ face : rightFace = leftFace, ReductionJoin (ContextStep repaired)
      (.ascribeBuilt leftCode leftWall)
      (face ▸ (.ascribeBuilt rightCode rightWall : CutSource (.dimension (.face scope rightFace.interpret.face))
        (decls.faceExtension rightFace.interpret.face).dimensionExtension)) := by
  intro face
  subst rightFace
  cases eq_of_heq sameWall
  exact ascriptions_join_of_separated_key (withEndpointRepair host) host writtenFormationRank
    leftAt rightAt checked chosen writtenFormationRank_inj

private theorem ascriptionJoin_into_empty {first next : CutSource scope decls}
    (joined : ReductionJoin (ContextStep repaired) first next) :
    ReductionJoin (ContextStep (canonicalWithEmptyEquations host)) first next := by
  apply joined.map id
  apply ContextStep.weakenRoots
  intro _ _ _ _ _ _ root
  rcases root with original | alias
  · exact .inl (.inl (.inl (.inl original)))
  · exact .inl (.inl (.inr alias))

private theorem collapseRepeatedAliases
    {first next : CutSource scope decls}
    (joined : ReductionJoin
      (ContextStep (withAscriptionAliases (canonicalWithEmptyEquations host) host writtenFormationRank)) first next) :
    ReductionJoin (ContextStep (canonicalWithEmptyEquations host)) first next := by
  apply joined.map id
  apply ContextStep.weakenRoots
  intro _ _ _ _ _ _ root
  exact root.elim id (fun alias => .inl (.inl (.inr alias)))

section Kan

variable {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}

/-- The only unresolved full-wall fork after identifying canonical full
faces and checked annotations has different written wall terms.
Its two chosen whole semantic lines already agree. -/
def DistinctFullWallPeak (host : Host) (family : Expr .formation count (scope.dimensionCount + 1))
    (cap : CutSource scope decls) (guards : Fin arity → WrittenFace scope)
    (walls : ∀ i, WallSource (decls := decls) guards i) (left right : CutSource scope decls) : Prop :=
  ∃ (i j : Fin arity) (fullI : FullWall (guards i)) (fullJ : FullWall (guards j))
    (line : Lexical.TypeReading (intervalProduct context)) (capRead : SurfaceReading scope)
    (sides : ∀ n, SurfaceReading (.dimension (.face scope (guards n).interpret.face)))
    (condition : KanPremises host.lexical line capRead ⟨arity, guards, sides⟩)
    (leftCode rightCode : Expr .formation count (scope.dimensionCount + 1))
    (leftUpper rightUpper : Expr .formation count scope.dimensionCount),
    i ≠ j ∧ ¬ HEq (walls i) (walls j) ∧
    Forms host scope.dimension decls.dimensionExtension family line ∧ Derives host cap capRead ∧
    (∀ n, Derives host (walls n) (sides n)) ∧
    HEq (condition.walls i).member (condition.walls j).member ∧
    left = fullWallTarget (guards i) fullI (walls i) leftCode leftUpper ∧
    right = fullWallTarget (guards j) fullJ (walls j) rightCode rightUpper ∧
    ((∀ face : guards j = guards i, ReductionJoin (ContextStep (canonicalWithEmptyEquations host))
      (.ascribeBuilt leftCode (walls i))
      (face ▸ (.ascribeBuilt rightCode (walls j) : WallSource (decls := decls) guards j))) →
      ReductionJoin (ContextStep (canonicalWithEmptyEquations host)) left right)

theorem kanFull_principal_join_or_distinct {left right : CutSource scope decls}
    (first : PrincipalRoot host (.compose family cap guards walls) left)
    (next : PrincipalRoot host (.compose family cap guards walls) right) :
    ReductionJoin (ContextStep (canonicalWithEmptyEquations host)) left right ∨
      DistinctFullWallPeak host family cap guards walls left right := by
  cases first with
  | kanFull firstFamily capAt wallsAt condition i fullI wallI upperI offeredI =>
    cases next with
    | kanFull nextFamily _ _ _ j fullJ wallJ upperJ _ =>
      have sameLine := Option.some.inj (firstFamily.accepts.symm.trans nextFamily.accepts)
      cases sameLine
      obtain ⟨accepted⟩ := (PrincipalRoot.kanFull firstFamily capAt wallsAt condition i
        fullI wallI upperI offeredI).exact
      by_cases sameWall : HEq (walls i) (walls j)
      · apply Or.inl
        apply ascriptionJoin_into_empty
        exact fullWallTargets_join_of_lines (withEndpointRepair host) (withEndpointRepair_sound host)
          fullI fullJ upperI upperJ writtenFormationRank_inj accepted.targetAt
          (fullWall_ascriptions_join wallI wallJ (wallsAt i) (condition.wallsChecked i) sameWall)
      · apply Or.inr
        have different : i ≠ j := by
          intro equal
          cases equal
          exact sameWall HEq.rfl
        refine ⟨i, j, fullI, fullJ, _, _, _, condition, _, _, _, _, different, sameWall,
          firstFamily, capAt, wallsAt, fullWall_sections_heq condition i j fullI fullJ, rfl, rfl, ?_⟩
        intro wallJoin
        apply collapseRepeatedAliases
        refine fullWallTargets_join_of_lines (canonicalWithEmptyEquations host) (canonicalWithEmptyEquations_sound host)
          fullI fullJ upperI upperJ writtenFormationRank_inj accepted.targetAt ?_
        intro face
        apply (wallJoin face).map id
        exact ContextStep.weakenRoots (fun move => Or.inl move)

end Kan

def DistinctKanPeak (host : Host) (source left right : CutSource scope decls) : Prop :=
  match source with
  | .compose family cap guards walls => DistinctFullWallPeak host family cap guards walls left right
  | _ => False

/-- All original principal root pairs either join in the canonical
written calculus with the typed zero-face equation or are full Kan
contractions of different written whole walls. -/
theorem PrincipalRoot.join_or_distinctKan {source left right : CutSource scope decls}
    (first : PrincipalRoot host source left) (next : PrincipalRoot host source right) :
    ReductionJoin (ContextStep (canonicalWithEmptyEquations host)) left right ∨
      DistinctKanPeak host source left right := by
  rcases first.canonicalSource_sameRoot_cases next with joined | pending
  · exact .inl (joined.map id (ContextStep.weakenRoots (nextRule := canonicalWithEmptyEquations host)
      (fun edge => Or.inl edge)))
  cases source with
  | compose family cap guards walls => exact kanFull_principal_join_or_distinct first next
  | pathApply term position =>
    cases term with
    | pathAt family lower upper body => exact .inl (declaredPath_root_join_with_emptyEquations first next)
    | _ => simp [PrincipalRootComparisonPending] at pending
  | _ => simp [PrincipalRootComparisonPending] at pending

/-- Literal agreement of every full wall after identifying its face
is sufficient for all principal pairs at this composition to join. -/
theorem kanFull_principal_join_of_equal_walls
    {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
    {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
    {walls : ∀ i, WallSource (decls := decls) guards i} {left right : CutSource scope decls}
    (same : ∀ i j, FullWall (guards i) → FullWall (guards j) → HEq (walls i) (walls j))
    (first : PrincipalRoot host (.compose family cap guards walls) left)
    (next : PrincipalRoot host (.compose family cap guards walls) right) :
    ReductionJoin (ContextStep (canonicalWithEmptyEquations host)) left right := by
  rcases kanFull_principal_join_or_distinct first next with joined | pending
  · exact joined
  · obtain ⟨i, j, fullI, fullJ, _, _, _, _, _, _, _, _, _, different, _⟩ := pending
    exact (different (same i j fullI fullJ)).elim

section FiniteTest

variable {arity : Nat} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}

/-- Compare written wall terms only after both guards have passed the
fullness test. The term comparison is supplied at those actual rows. -/
def checkFullWallAgreement (generators : FiniteGenerators context)
    (compare : ∀ i j, FullWall (guards i) → FullWall (guards j) → Decidable (HEq (walls i) (walls j))) : Bool :=
  (List.finRange arity).all fun i => (List.finRange arity).all fun j =>
    if fullI : generators.fullTest (guards i).interpret = true then
      if fullJ : generators.fullTest (guards j).interpret = true then
        @decide _ (compare i j ((generators.fullTest_exact _).mp fullI) ((generators.fullTest_exact _).mp fullJ))
      else true
    else true

theorem checkFullWallAgreement_iff (generators : FiniteGenerators context)
    (compare : ∀ i j, FullWall (guards i) → FullWall (guards j) → Decidable (HEq (walls i) (walls j))) :
    checkFullWallAgreement generators compare = true ↔
      ∀ i j, FullWall (guards i) → FullWall (guards j) → HEq (walls i) (walls j) := by
  simp only [checkFullWallAgreement, List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · intro passed i j fullI fullJ
    have checks := passed i j
    rw [dite_eq_left ((generators.fullTest_exact _).mpr fullI),
      dite_eq_left ((generators.fullTest_exact _).mpr fullJ)] at checks
    exact @of_decide_eq_true _ (compare i j fullI fullJ) checks
  · intro agrees i j
    split
    next fullI =>
      split
      next fullJ =>
        have actualI : FullWall (guards i) := (generators.fullTest_exact _).mp fullI
        have actualJ : FullWall (guards j) := (generators.fullTest_exact _).mp fullJ
        exact @decide_eq_true _ (compare i j actualI actualJ) (agrees i j actualI actualJ)
      next => rfl
    next => rfl

theorem kanFull_principal_join_of_check
    {family : Expr .formation count (scope.dimensionCount + 1)} {cap : CutSource scope decls}
    {left right : CutSource scope decls} (generators : FiniteGenerators context)
    (compare : ∀ i j, FullWall (guards i) → FullWall (guards j) → Decidable (HEq (walls i) (walls j)))
    (passed : checkFullWallAgreement generators compare = true)
    (first : PrincipalRoot host (.compose family cap guards walls) left)
    (next : PrincipalRoot host (.compose family cap guards walls) right) :
    ReductionJoin (ContextStep (canonicalWithEmptyEquations host)) left right :=
  kanFull_principal_join_of_equal_walls ((checkFullWallAgreement_iff generators compare).mp passed) first next

end FiniteTest

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
