import CubicalLexicalDirectPrincipalSelectionConservativity
import CubicalLexicalDirectRecoveredAnnotations
import CubicalLexicalDirectCheckedReadingAliases

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall)
open FormationCompiler (Derivation)
open SimpleFunctions (ReductionJoin)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host} {rule : RootRelation}

/-- The registry's exact conversions are injective on sections at a
fixed literal source formation, even when the checked terms differ. -/
theorem coercedMember_eq_reflects {type : Small context} {goal : Derivation context type}
    {first next : SurfaceReading scope} {firstChecked nextChecked : SurfaceAt scope goal}
    (registry : Conversions) (source : literalReadingType first = literalReadingType next)
    (firstCoerces : first.coerce registry goal = some firstChecked)
    (nextCoerces : next.coerce registry goal = some nextChecked)
    (same : firstChecked.member = nextChecked.member) :
    first.inferredMember = next.inferredMember := by
  rcases first with ⟨firstType, firstSection, firstTerm⟩
  rcases next with ⟨nextType, nextSection, nextTerm⟩
  have equalTypes : firstType = nextType := congrArg ExpectedType.type source
  subst nextType
  change ExpectedType.mk firstType firstTerm.read.formation =
    ExpectedType.mk firstType nextTerm.read.formation at source
  have equalForms : firstTerm.read.formation = nextTerm.read.formation :=
    eq_of_heq ((ExpectedType.mk.injEq ..).mp source).2
  obtain ⟨firstIso, firstOffered, rfl⟩ := (SurfaceReading.coerce_exact _ _ _ _).mp firstCoerces
  obtain ⟨nextIso, nextOffered, rfl⟩ := (SurfaceReading.coerce_exact _ _ _ _).mp nextCoerces
  change registry.query firstTerm.read.formation goal = some firstIso at firstOffered
  change registry.query nextTerm.read.formation goal = some nextIso at nextOffered
  rw [← equalForms, firstOffered] at nextOffered
  cases Option.some.inj nextOffered
  have equalSections : firstSection = nextSection := by
    apply section_eq_of_member
    apply Map.equal_of_apply_eq
    intro d point
    have aligned := congrArg (fun value : Section type => value.member.apply point) same
    exact (firstIso.backward_forward (firstSection.member.apply point)).symm.trans
      ((congrArg firstIso.backward.value.apply aligned).trans (firstIso.backward_forward (nextSection.member.apply point)))
  change InferredMember.mk firstType firstSection firstTerm.read.formation =
    InferredMember.mk firstType nextSection nextTerm.read.formation
  cases equalSections
  exact congrArg (InferredMember.mk firstType firstSection) equalForms

private theorem coercedWall_eq_reflects
    {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
    {firstGuard nextGuard : WrittenFace scope} (face : nextGuard = firstGuard)
    {first : SurfaceReading (.dimension (.face scope firstGuard.interpret.face))}
    {next : SurfaceReading (.dimension (.face scope nextGuard.interpret.face))}
    {firstChecked : SurfaceAt (.dimension (.face scope firstGuard.interpret.face))
      (.pull ambient.expected.form firstGuard.interpret.includeInterval)}
    {nextChecked : SurfaceAt (.dimension (.face scope nextGuard.interpret.face))
      (.pull ambient.expected.form nextGuard.interpret.includeInterval)}
    (registry : Conversions) (source : literalReadingType first = literalReadingType (face ▸ next))
    (firstCoerces : first.coerce registry (.pull ambient.expected.form firstGuard.interpret.includeInterval) = some firstChecked)
    (nextCoerces : next.coerce registry (.pull ambient.expected.form nextGuard.interpret.includeInterval) = some nextChecked)
    (same : HEq firstChecked.member nextChecked.member) :
    first.inferredMember = (face ▸ next).inferredMember := by
  subst nextGuard
  exact coercedMember_eq_reflects registry source firstCoerces nextCoerces (eq_of_heq same)

section Kan

variable {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}
variable {head : CheckedKanHead host family cap guards walls}

theorem CheckedKanHead.fullWall_same_inferredMember (head : CheckedKanHead host family cap guards walls)
    {first next : Fin arity} (firstFull : FullWall (guards first)) (nextFull : FullWall (guards next))
    (sameFormation : literalReadingType (head.sides first) =
      literalReadingType ((fullWall_guards_eq nextFull firstFull) ▸ head.sides next)) :
    (head.sides first).inferredMember = ((fullWall_guards_eq nextFull firstFull) ▸ head.sides next).inferredMember :=
  coercedWall_eq_reflects (ambient := head.ambient) (fullWall_guards_eq nextFull firstFull) host.lexical.conversions
    sameFormation (head.boundary.wallsChecked first) (head.boundary.wallsChecked next)
    (fullWall_sections_heq head.boundary first next firstFull nextFull)

/-- Compatible paths from the two full walls to registered names.
The pre-coercion formation is compared in the actual common scope. -/
structure FullWallNameWitnesses (rule : RootRelation) (head : CheckedKanHead host family cap guards walls)
    {first next : Fin arity} (firstFull : FullWall (guards first)) (nextFull : FullWall (guards next)) where
  firstLabel : Nat
  nextLabel : Nat
  firstPath : ContextSteps rule (walls first) (.name firstLabel)
  nextPath : ContextSteps rule (walls next) (.name nextLabel)
  sameFormation : literalReadingType (head.sides first) =
    literalReadingType ((fullWall_guards_eq nextFull firstFull) ▸ head.sides next)

private abbrev TermOnWall (decls : VariableDeclarations scope) (guard : WrittenFace scope) :=
  CutSource (.dimension (.face scope guard.interpret.face)) (decls.faceExtension guard.interpret.face).dimensionExtension

private theorem cast_checked_wall {left right : WrittenFace scope} (same : right = left)
    {wall : TermOnWall decls right}
    {read : SurfaceReading (.dimension (.face scope right.interpret.face))}
    (accepted : Derives host wall read) : Derives host (same ▸ wall) (same ▸ read) := by
  subst right
  exact accepted

private theorem cast_wall_path {left right : WrittenFace scope} (same : right = left)
    {first next : TermOnWall decls right} (path : ContextSteps rule first next) :
    ContextSteps rule (same ▸ first : TermOnWall decls left) (same ▸ next) := by
  subst right
  exact path

private theorem cast_wall_name {left right : WrittenFace scope} (same : right = left) (label : Nat) :
    (same ▸ (.name label : TermOnWall decls right) : TermOnWall decls left) = .name label := by
  subst right
  rfl

theorem FullWallNameWitnesses.join {first next : Fin arity} {firstFull : FullWall (guards first)}
    {nextFull : FullWall (guards next)} (names : FullWallNameWitnesses rule head firstFull nextFull)
    (sound : RootSound rule host)
    (includeName : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b : CutSource s ds},
      CheckedNameAliasRoot host a b → rule.moves a b) :
    ReductionJoin (ContextStep rule) (walls first)
      ((fullWall_guards_eq nextFull firstFull) ▸ walls next) := by
  let face := fullWall_guards_eq nextFull firstFull
  have nextPath := cast_wall_path face names.nextPath
  rw [cast_wall_name face] at nextPath
  obtain ⟨firstRead, firstAt, firstExact⟩ := (names.firstPath.toEquality sound).transport (head.wallsAt first)
  obtain ⟨nextRead, nextAt, nextExact⟩ := (nextPath.toEquality sound).transport (cast_checked_wall face (head.wallsAt next))
  have same := firstExact.symm.trans ((head.fullWall_same_inferredMember firstFull nextFull names.sameFormation).trans nextExact)
  rcases Nat.lt_trichotomy names.firstLabel names.nextLabel with firstLower | equal | nextLower
  · exact ⟨_, names.firstPath, nextPath.trans (.single (.root (includeName (.alias firstLower nextAt firstAt same.symm))))⟩
  · exact ⟨_, names.firstPath, equal.symm ▸ nextPath⟩
  · exact ⟨_, names.firstPath.trans (.single (.root (includeName (.alias nextLower firstAt nextAt same)))), nextPath⟩

theorem KanRootCertificate.annotatedWallJoin_of_operandJoin
    {first next : Fin arity} {a b : KanAnnotations scope}
    (left : KanRootCertificate head first a) (right : KanRootCertificate head next b)
    (sound : RootSound rule host) (aliases : IncludesWrittenAscriptionAliases rule host)
    (joined : ScriptJoin rule (walls first) ((fullWall_guards_eq right.full left.full) ▸ walls next)) :
    left.AnnotatedWallJoin rule right :=
  fullWall_ascription_of_operandJoin sound left.wallAt.accepts right.wallAt.accepts
    (head.wallsAt first) (head.boundary.wallsChecked first) (fun step => aliases step)
    (fullWall_guards_eq right.full left.full) joined

end Kan

namespace FiniteKanProfile

/-- Compare distinct full rows only when both certificates actually
occur in the selected-versus-listed expansion. A single row can use
different written annotations without further hypotheses. -/
def NamedFullWallCoverage (profile : FiniteKanProfile host) (rule : RootRelation) : Prop :=
  ∀ {c : Presheaf.{0}} {n k : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
    {written : Expr .formation n (s.dimensionCount + 1)} {faces : Fin k → WrittenFace s}
    {cap : CutSource s ds} {sides : ∀ i, WallSource (decls := ds) faces i}
    {head : CheckedKanHead host written cap faces sides}
    {i j : Fin k} {a b : KanAnnotations s}
    (left : KanRootCertificate head i a) (right : KanRootCertificate head j b),
    profile.selectedMoves (.compose written cap faces sides) left.target →
    b ∈ profile.candidates s written faces j → i ≠ j →
    Nonempty (FullWallNameWitnesses rule head left.full right.full)

theorem synchronized_of_named_full_walls (profile : FiniteKanProfile host)
    (sound : RootSound rule host) (aliases : IncludesWrittenAscriptionAliases rule host)
    (includeName : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b : CutSource s ds},
      CheckedNameAliasRoot host a b → rule.moves a b)
    (coverage : profile.NamedFullWallCoverage rule) : profile.Synchronized rule := by
  intro c n k s ds written faces cap sides head i j a b left right selected listed
  apply KanRootCertificate.ScheduledWallJoin.of_direct_agreement
  apply left.annotatedWallJoin_of_operandJoin right sound aliases
  by_cases same : i = j
  · subst j
    exact .ofJoin (ReductionJoin.refl _ _)
  · obtain ⟨paths⟩ := coverage left right selected listed same
    exact .ofJoin (paths.join sound includeName)

end FiniteKanProfile

namespace PrincipalSelectionProfile

/-- The existing checked repairs plus descending primitive name
aliases. All of these roots preserve the exact compiler readback. -/
def namedWallRepairRules (host : Host) : RootRelation :=
  ⟨fun first next => (selectorRepairRules host).moves first next ∨ CheckedNameAliasRoot host first next⟩

theorem recoveryWithNamedWalls (profile : PrincipalSelectionProfile host)
    (coverage : profile.kan.NamedFullWallCoverage (profile.selectedWith (namedWallRepairRules host))) :
    profile.RecoveryConditions (namedWallRepairRules host) where
  sound := fun move => move.elim (selectorRepairRules_sound host) (checkedNameAliasRules_sound host)
  aliases := fun step => .inl (.inr step)
  identity := fun step => .inl (.inl (.inr step))
  endpoints := DeclaredEndpointSynchronization.of_repair
    (base := profile.selectedWith (namedWallRepairRules host)) (host := host)
    (fun repair => .inr (.inl (.inl (.inl repair))))
  walls := profile.kan.synchronized_of_named_full_walls (rule := profile.selectedWith (namedWallRepairRules host))
    (fun principal => principal.elim profile.selected_sound
      (fun move => move.elim (selectorRepairRules_sound host) (checkedNameAliasRules_sound host)))
    (fun alias => .inr (.inl (.inr alias))) (fun alias => .inr (.inr alias)) coverage

theorem admitted_conversion_iff_with_named_walls (profile : PrincipalSelectionProfile host)
    (coverage : profile.kan.NamedFullWallCoverage (profile.selectedWith (namedWallRepairRules host)))
    (first next : ScriptClass scope decls) :
    ScriptClassConversion (profile.admittedWith (namedWallRepairRules host)) first next ↔
      ScriptClassConversion (profile.selectedWith (namedWallRepairRules host)) first next :=
  profile.admitted_conversion_iff_selected _ (profile.recoveryWithNamedWalls coverage) first next

end PrincipalSelectionProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
