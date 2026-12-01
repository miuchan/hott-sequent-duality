import CubicalLexicalDirectCanonicalGuardedKan
import CubicalLexicalDirectPrincipalAnnotationPeaks
import CubicalLexicalDirectCertifiedScriptAnnotations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall fullWallTarget upperWallCut)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}
variable {host : Host} {base : RootRelation}

section Schedule

variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
variable {guards : Fin arity → WrittenFace scope} {cap nextCap : CutSource scope decls}
variable {walls nextWalls : ∀ i, WallSource (decls := decls) guards i}
variable {head : CheckedKanHead host family cap guards walls}

namespace KanRootCertificate

/-- A sound cap/wall schedule leaves the literal ambient formation
unchanged. Canonical spellings of the same row therefore stay fixed. -/
theorem canonicalCodes_replayInSchedule
    (schedule : CheckedKanSchedule head nextCap nextWalls) {index : Fin arity} {codes : KanAnnotations scope}
    (cert : KanRootCertificate head index codes) (least : AscriptionGoalTests host) :
    (cert.replayInSchedule schedule).canonicalCodes least = cert.canonicalCodes least := by
  rcases schedule with ⟨⟨_, _, _, _, _, _, _⟩, ambient, _, _, _⟩
  cases head
  cases ambient
  rfl

/-- A canonical residual follows the contextual path of its selected
whole wall under the same checked annotations and exact upper cut. -/
theorem canonical_reduct_path (schedule : CheckedKanSchedule head nextCap nextWalls)
    {index : Fin arity} {codes : KanAnnotations scope} (cert : KanRootCertificate head index codes)
    (least : AscriptionGoalTests host) (wallPath : ContextSteps base (walls index) (nextWalls index)) :
    ContextSteps base (cert.canonicalize least).target ((cert.replayInSchedule schedule).canonicalize least).target := by
  let chosen := cert.canonicalCodes least
  let cut := upperWallCut decls (guards index) cert.full
  have steps : ContextSteps base (cert.canonicalize least).target
      (fullWallTarget (guards index) cert.full (nextWalls index) chosen.wall chosen.upper) :=
    wallPath.lift (fun wall => CutSource.ascribeBuilt chosen.upper (CutSource.cut cut (.ascribeBuilt chosen.wall wall)))
      (fun edge => .single (.ascribeBuilt chosen.upper (.cut cut (.ascribeBuilt chosen.wall edge))))
  have fixed := cert.canonicalCodes_replayInSchedule schedule least
  have targetEq : ((cert.replayInSchedule schedule).canonicalize least).target =
      fullWallTarget (guards index) cert.full (nextWalls index) chosen.wall chosen.upper :=
    congrArg (fun written : KanAnnotations scope => fullWallTarget (guards index) cert.full
      (nextWalls index) written.wall written.upper) fixed
  exact (congrArg (ContextSteps base (cert.canonicalize least).target) targetEq).mpr steps

end KanRootCertificate

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)

private abbrev IncludesCanonical (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    (base : RootRelation) :=
  ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s} {a b : CutSource s ds},
    profile.canonicalMoves least a b → base.moves a b

/-- Recheck every modified operand in its actual dependent scope.
With the same canonical full row, an available guard and a listed
annotation pair remain available after arbitrary sound operand steps. -/
theorem canonical_replays_operand_schedule
    (sound : RootSound base host) (includes : IncludesCanonical profile least base)
    (capPath : ContextSteps base cap nextCap) (wallPaths : ∀ i, ContextSteps base (walls i) (nextWalls i))
    {index : Fin arity} {codes : KanAnnotations scope}
    (supported : (profile.decideWall (guards index)).isSome = true)
    (listed : codes ∈ profile.candidates scope family guards index)
    (cert : KanRootCertificate head index codes) :
    ∃ schedule : CheckedKanSchedule head nextCap nextWalls,
      checkKanHead host family nextCap guards nextWalls = some schedule.updated ∧
      profile.canonicalMoves least (.compose family nextCap guards nextWalls)
        ((cert.replayInSchedule schedule).canonicalize least).target ∧
      ReductionJoin (ContextStep base) (cert.canonicalize least).target (.compose family nextCap guards nextWalls) := by
  obtain ⟨schedule⟩ := head.replay_contextual_paths sound capPath wallPaths
  let replayed := cert.replayInSchedule schedule
  have chosen : profile.canonicalMoves least (.compose family nextCap guards nextWalls) (replayed.canonicalize least).target :=
    ⟨schedule.updated, index, codes, supported, listed, replayed, rfl⟩
  exact ⟨schedule, schedule.checks, chosen,
    ⟨_, cert.canonical_reduct_path schedule least (wallPaths index), .single (.root (includes chosen))⟩⟩

end GuardedKanProfile

end Schedule

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)

/-- A canonical Kan root joins every proper competing cap or wall
step, including an independently scheduled change of one whole
dependent wall. The only other possibility is a competing root. -/
theorem canonicalRoot_properPeak (sound : RootSound base host)
    (includes : IncludesCanonical profile least base)
    {source first next : CutSource scope decls}
    (root : profile.canonicalMoves least source first) (other : ContextStep base source next) :
    ReductionJoin (ContextStep base) first next ∨ base.moves source next := by
  cases source <;> try exact root.elim
  case compose family cap guards walls =>
    obtain ⟨head, index, codes, supported, listed, cert, rfl⟩ := root
    cases other with
    | root chosen => exact .inr chosen
    | composeCap _ _ _ edge =>
      obtain ⟨_, _, _, joined⟩ := profile.canonical_replays_operand_schedule least sound includes
        (.single edge) (fun _ => .refl _) supported listed cert
      exact .inl joined
    | @composeWall _ _ _ _ _ _ _ _ _ after indexChanged edge rest =>
      have paths : ∀ i, ContextSteps base (walls i) (after i) := by
        intro i
        by_cases same : i = indexChanged
        · subst i
          exact .single edge
        · rw [rest i same]
          exact .refl _
      obtain ⟨_, _, _, joined⟩ := profile.canonical_replays_operand_schedule least sound includes
        (.refl _) paths supported listed cert
      exact .inl joined

/-- In the canonical phase, a least type-ascription alias replays
over every proper body step. A competing root is the same least
type-alias target, since canonical Kan roots only occur at compose. -/
theorem canonicalAliasRootPeak {source first next : CutSource scope decls}
    (root : CanonicalTypeAliasRoot host source first)
    (other : ContextStep (profile.canonicalRules least) source next) :
    ReductionJoin (ContextStep (profile.canonicalRules least)) first next := by
  cases root with
  | rename formed minimum checked query smaller =>
    cases other with
    | root root =>
      rcases root with impossible | alias
      · exact impossible.elim
      · exact ((CanonicalTypeAliasRoot.rename formed minimum checked query smaller).targets_equal alias) ▸
          ReductionJoin.refl _ _
    | ascribeBuilt _ inside =>
      exact (CanonicalTypeAliasRoot.rename formed minimum checked query smaller).join_body
        (profile.canonicalRules_sound least) Or.inr (.single inside)

/-- Once all actual same-source canonical Kan root pairs join, the
proper contextual and least-annotation peaks supply the local
criterion for the full canonical phase. -/
theorem canonicalRootPeaks_iff :
    RootContextPeaks (profile.canonicalRules least) ↔
      ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
        {source first next : CutSource s ds},
        profile.canonicalMoves least source first → profile.canonicalMoves least source next →
        ReductionJoin (ContextStep (profile.canonicalRules least)) first next := by
  constructor
  · intro all _ _ _ _ _ _ _ left right
    exact all (.inl left) (.root (.inl right))
  · intro both _ _ _ _ source first next root other
    rcases root with canonical | alias
    · rcases profile.canonicalRoot_properPeak least (profile.canonicalRules_sound least) Or.inl canonical other with
        joined | sameRoot
      · exact joined
      · rcases sameRoot with otherCanonical | otherAlias
        · exact both canonical otherCanonical
        · cases otherAlias
          exact canonical.elim
    · exact profile.canonicalAliasRootPeak least alias other

/-- Only distinct actual admitted rows need a new joining proof.
All annotation choices in one row have the same canonical target. -/
def DistinctRowsJoin : Prop :=
  ∀ {c : Presheaf.{0}} {k arity : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
    {family : Expr .formation k (s.dimensionCount + 1)} {cap : CutSource s ds}
    {guards : Fin arity → WrittenFace s} {walls : ∀ i, WallSource (decls := ds) guards i}
    {head : CheckedKanHead host family cap guards walls}
    {i j : Fin arity} {left right : KanAnnotations s}
    (a : KanRootCertificate head i left) (b : KanRootCertificate head j right),
    i ≠ j →
    (profile.decideWall (guards i)).isSome = true → (profile.decideWall (guards j)).isSome = true →
    left ∈ profile.candidates s family guards i → right ∈ profile.candidates s family guards j →
    ReductionJoin (ContextStep (profile.canonicalRules least)) (a.canonicalize least).target (b.canonicalize least).target

theorem canonicalRootPeaks_iff_distinctRows :
    RootContextPeaks (profile.canonicalRules least) ↔ profile.DistinctRowsJoin least := by
  rw [profile.canonicalRootPeaks_iff least]
  constructor
  · intro all c k arity s ds family cap guards walls head i j leftCodes rightCodes left right _
      leftAvailable rightAvailable leftListed rightListed
    have first : profile.canonicalMoves least (.compose family cap guards walls) (left.canonicalize least).target :=
      ⟨head, i, leftCodes, leftAvailable, leftListed, left, rfl⟩
    have next : profile.canonicalMoves least (.compose family cap guards walls) (right.canonicalize least).target :=
      ⟨head, j, rightCodes, rightAvailable, rightListed, right, rfl⟩
    exact all first next
  · intro distinct _ _ _ _ source first next before after
    cases source <;> try exact before.elim
    case compose family cap guards walls =>
      obtain ⟨oldHead, i, a, leftAvailable, leftListed, left, rfl⟩ := before
      obtain ⟨newHead, j, b, rightAvailable, rightListed, right, rfl⟩ := after
      have agreed := Option.some.inj ((checkKanHead_complete oldHead).symm.trans (checkKanHead_complete newHead))
      subst newHead
      by_cases same : i = j
      · subst j
        exact (left.canonicalTarget_sameRow right least least) ▸ ReductionJoin.refl _ _
      · exact distinct left right same leftAvailable rightAvailable leftListed rightListed

theorem canonicalConfluent_of_distinctRows (checks : profile.DistinctRowsJoin least)
    {source first next : CutSource scope decls}
    (before : ContextSteps (profile.canonicalRules least) source first)
    (after : ContextSteps (profile.canonicalRules least) source next) :
    ReductionJoin (ContextStep (profile.canonicalRules least)) first next :=
  ContextSteps.confluent_of_rootPeaks ((profile.canonicalRootPeaks_iff_distinctRows least).mpr checks)
    (profile.canonicalRules_strongNormalization least) before after

end GuardedKanProfile

section Family

variable {arity : Nat} {family nextFamily : Expr .formation n (scope.dimensionCount + 1)}
variable {guards : Fin arity → WrittenFace scope} {cap : CutSource scope decls}
variable {walls : ∀ i, WallSource (decls := decls) guards i}

/-- Replace the written ambient family without replacing the
old actual boundary test or the chosen section at any operand. -/
def CheckedKanHead.recheckFamily (head : CheckedKanHead host family cap guards walls)
    {metadata : Option (ExpectedType.StandardPathHead head.ambient.expected)}
    (formed : Forms host scope.dimension decls.dimensionExtension nextFamily ⟨head.ambient.expected, metadata⟩) :
    CheckedKanHead host nextFamily cap guards walls :=
  ⟨⟨head.ambient.expected, metadata⟩, head.lower, head.sides, formed, head.capAt, head.wallsAt,
    ⟨head.boundary.lower, head.boundary.walls, head.boundary.capChecked, head.boundary.wallsChecked,
      head.boundary.boundary, head.boundary.offered, head.boundary.fits⟩⟩

def KanRootCertificate.recheckFamily {head : CheckedKanHead host family cap guards walls}
    {index : Fin arity} {codes : KanAnnotations scope} (cert : KanRootCertificate head index codes)
    {metadata : Option (ExpectedType.StandardPathHead head.ambient.expected)}
    (formed : Forms host scope.dimension decls.dimensionExtension nextFamily ⟨head.ambient.expected, metadata⟩) :
    KanRootCertificate (head.recheckFamily formed) index codes :=
  ⟨cert.full, cert.wallAt, cert.upperAt, cert.offered⟩

theorem KanRootCertificate.canonicalTarget_recheckFamily {head : CheckedKanHead host family cap guards walls}
    {index : Fin arity} {codes : KanAnnotations scope} (cert : KanRootCertificate head index codes)
    (least : AscriptionGoalTests host)
    {metadata : Option (ExpectedType.StandardPathHead head.ambient.expected)}
    (formed : Forms host scope.dimension decls.dimensionExtension nextFamily ⟨head.ambient.expected, metadata⟩) :
    ((cert.recheckFamily formed).canonicalize least).target = (cert.canonicalize least).target := rfl

namespace GuardedKanProfile

/-- A checked family annotation contraction preserves the literal
ambient formation inferred by the composition. If the listed pair
is still available, the new head has precisely the old canonical
target at the same row. -/
theorem canonical_familyRetarget (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    {target : CutSource scope decls}
    (root : profile.canonicalMoves least (.compose family cap guards walls) target)
    (checked : ContextualEquality host (.compose family cap guards walls) (.compose nextFamily cap guards walls))
    (stable : ∀ i choice, choice ∈ profile.candidates scope family guards i →
      choice ∈ profile.candidates scope nextFamily guards i) :
    ∃ actual : CheckedKanHead host nextFamily cap guards walls,
      checkKanHead host nextFamily cap guards walls = some actual ∧
      profile.canonicalMoves least (.compose nextFamily cap guards walls) target := by
  obtain ⟨head, index, codes, available, listed, cert, rfl⟩ := root
  obtain ⟨_, formed⟩ := checkedCompose_family_recheck head.familyAt head.capAt head.wallsAt head.boundary checked
  let moved := head.recheckFamily formed
  let replayed := cert.recheckFamily formed
  exact ⟨moved, checkKanHead_complete moved,
    moved, index, codes, available, stable index codes listed, replayed,
      (cert.canonicalTarget_recheckFamily least formed).symm⟩

/-- Bounding both written annotation keys is independent of the
closed-over family expression, so this guarded profile automatically
replays certified family contractions at its actual compose head. -/
theorem boundedCertifiedFamilyPeak (tests : KanRootTests host)
    (decideWall : ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} (guard : WrittenFace s),
      Option (Decidable (FullWall guard))) (wallLimit upperLimit : Nat) (least : AscriptionGoalTests host)
    {target : CutSource scope decls}
    (root : (bounded tests decideWall wallLimit upperLimit).canonicalMoves least
      (.compose family cap guards walls) target)
    (annotation : (certifiedAnnotationRules host).moves
      (.compose family cap guards walls) (.compose nextFamily cap guards walls)) :
    (bounded tests decideWall wallLimit upperLimit).canonicalMoves least (.compose nextFamily cap guards walls) target := by
  obtain ⟨_, _, replayed⟩ := (bounded tests decideWall wallLimit upperLimit).canonical_familyRetarget least root
    (certifiedAnnotation_sound host annotation) (fun _ _ member => member)
  exact replayed

end GuardedKanProfile

end Family

/-- A certified written annotation change of the same ascription
can still take the least-type alias. Rechecking recovers both the
literal goal and the actual selected coercion of the body. -/
theorem CanonicalTypeAliasRoot.replay_written_ascription
    {written nextWritten : Expr .formation n scope.dimensionCount} {body target : CutSource scope decls}
    (alias : CanonicalTypeAliasRoot host (.ascribeBuilt written body) target)
    (checked : ContextualEquality host (.ascribeBuilt written body) (.ascribeBuilt nextWritten body)) :
    ContextSteps (canonicalTypeAliasRules host) (.ascribeBuilt nextWritten body) target := by
  cases alias with
  | rename declared minimum child coercion _ =>
    let sourceAt := Derives.ascribeBuilt declared.accepts child coercion
    obtain ⟨_, nextAt, reads⟩ := checked.transport sourceAt
    cases nextAt with
    | ascribeBuilt formed actual query =>
      rename_i nextGoal raw selected
      have expected := congrArg inferredExpected
        ((SurfaceAt.literalReading _).symm.trans
          ((SurfaceReading.ofDecorated_inferredMember _ ▸ reads).trans selected.literalReading))
      cases nextGoal with
      | mk actualGoal path =>
        change _ = actualGoal at expected
        subst actualGoal
        exact minimum.alias_from ⟨path, formed⟩ actual query

theorem CanonicalTypeAliasRoot.certifiedAnnotation_join
    {written nextWritten : Expr .formation n scope.dimensionCount} {body target : CutSource scope decls}
    (alias : CanonicalTypeAliasRoot host (.ascribeBuilt written body) target)
    (annotation : (certifiedAnnotationRules host).moves (.ascribeBuilt written body) (.ascribeBuilt nextWritten body)) :
    ReductionJoin (ContextStep (canonicalTypeAliasRules host)) target (.ascribeBuilt nextWritten body) :=
  ⟨target, .refl _, alias.replay_written_ascription (certifiedAnnotation_sound host annotation)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
