import CubicalLexicalDirectSelectedKanConfluence
import CubicalLexicalDirectCertifiedKanOverlap
import CubicalLexicalDirectEndpointAscriptionClosure
import CubicalLexicalDirectOpaqueKanPeak

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall fullWallTarget upperWallCut)
open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {count arity : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host} {base : RootRelation}
variable {family : Expr .formation count (scope.dimensionCount + 1)} {guards : Fin arity → WrittenFace scope}
variable {cap nextCap : CutSource scope decls}
variable {walls nextWalls : ∀ i, WallSource (decls := decls) guards i}

private abbrev AliasRules (rule : RootRelation) (host : Host) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
    {first next : CutSource s ds}, AscriptionAliasRoot host writtenFormationRank first next → rule.moves first next

def KanRootCertificate.annotatedWall {head : CheckedKanHead host family cap guards walls}
    {index : Fin arity} {choice : KanAnnotations scope} (_ : KanRootCertificate head index choice) :
    WallSource (decls := decls) guards index :=
  .ascribeBuilt choice.wall (walls index)

/-- Agreement of actually checked wall annotations, up to directed
steps and the existing written substitution script quotient. -/
def KanRootCertificate.AnnotatedWallJoin (rule : RootRelation) {head : CheckedKanHead host family cap guards walls}
    {left right : Fin arity} {a b : KanAnnotations scope}
    (first : KanRootCertificate head left a) (next : KanRootCertificate head right b) : Prop :=
  ScriptJoin rule first.annotatedWall ((fullWall_guards_eq next.full first.full) ▸ next.annotatedWall)

/-- The two checked upper ascriptions can be reconciled after the
actual whole annotated walls have joined in their common scope. -/
theorem KanRootCertificate.join_of_annotatedWalls
    {head : CheckedKanHead host family cap guards walls} {left right : Fin arity} {a b : KanAnnotations scope}
    (first : KanRootCertificate head left a) (next : KanRootCertificate head right b)
    (sound : RootSound base host) (aliases : AliasRules base host)
    (marked : first.AnnotatedWallJoin base next) : ScriptJoin base first.target next.target := by
  obtain ⟨checked⟩ := first.principal.exact
  refine fullWallTargets_scriptJoin_of_lines_using sound (fun move => aliases move) first.full next.full
    first.upperAt.accepts next.upperAt.accepts checked.targetAt ?_
  intro _
  exact marked

private theorem KanRootCertificate.follow_wall
    {head : CheckedKanHead host family cap guards walls} {index : Fin arity} {written : KanAnnotations scope}
    (cert : KanRootCertificate head index written)
    (schedule : CheckedKanSchedule head nextCap nextWalls)
    (wall : ContextSteps base (walls index) (nextWalls index)) :
    ContextSteps base cert.target (cert.replayInSchedule schedule).target :=
  wall.lift (fun operand => fullWallTarget (guards index) cert.full operand written.wall written.upper)
    (fun move => .single (.ascribeBuilt written.upper
      (.cut (upperWallCut decls (guards index) cert.full) (.ascribeBuilt written.wall move))))

/-- The wall agreement may be established after an independent
schedule. Replaying each original choice only follows the wall
selected by that choice. -/
theorem KanRootCertificate.join_after_wallSchedule
    {head : CheckedKanHead host family cap guards walls} {left right : Fin arity} {a b : KanAnnotations scope}
    (first : KanRootCertificate head left a) (next : KanRootCertificate head right b)
    (sound : RootSound base host) (aliases : AliasRules base host)
    (schedule : CheckedKanSchedule head nextCap nextWalls)
    (leftMoves : ContextSteps base (walls left) (nextWalls left))
    (rightMoves : ContextSteps base (walls right) (nextWalls right))
    (marked : (first.replayInSchedule schedule).AnnotatedWallJoin base (next.replayInSchedule schedule)) :
    ScriptJoin base first.target next.target := by
  obtain ⟨a, b, firstEnd, nextEnd, same⟩ :=
    (first.replayInSchedule schedule).join_of_annotatedWalls (next.replayInSchedule schedule) sound aliases marked
  exact ⟨a, b, (first.follow_wall schedule leftMoves).trans firstEnd,
    (next.follow_wall schedule rightMoves).trans nextEnd, same⟩

/-- Explicit sufficient information for the old full-wall alternatives:
actual changes of the two whole walls followed by checked agreement. -/
def KanRootCertificate.ScheduledWallJoin (rule : RootRelation)
    {head : CheckedKanHead host family cap guards walls} {left right : Fin arity} {a b : KanAnnotations scope}
    (first : KanRootCertificate head left a) (next : KanRootCertificate head right b) : Prop :=
  ∃ (laterCap : CutSource scope decls) (laterWalls : ∀ i, WallSource (decls := decls) guards i)
    (schedule : CheckedKanSchedule head laterCap laterWalls),
    ContextSteps rule (walls left) (laterWalls left) ∧
      ContextSteps rule (walls right) (laterWalls right) ∧
      (first.replayInSchedule schedule).AnnotatedWallJoin rule (next.replayInSchedule schedule)

theorem KanRootCertificate.ScheduledWallJoin.of_paths
    {head : CheckedKanHead host family cap guards walls} {left right : Fin arity} {a b : KanAnnotations scope}
    {first : KanRootCertificate head left a} {next : KanRootCertificate head right b}
    (sound : RootSound base host)
    (capPath : ContextSteps base cap nextCap) (wallPaths : ∀ i, ContextSteps base (walls i) (nextWalls i))
    (agreement : ScriptJoin base (.ascribeBuilt a.wall (nextWalls left))
      ((fullWall_guards_eq next.full first.full) ▸ (.ascribeBuilt b.wall (nextWalls right) :
        WallSource (decls := decls) guards right))) :
    first.ScheduledWallJoin base next := by
  obtain ⟨schedule⟩ := head.replay_contextual_paths sound capPath wallPaths
  exact ⟨nextCap, nextWalls, schedule, wallPaths left, wallPaths right, agreement⟩

theorem KanRootCertificate.ScheduledWallJoin.of_direct_agreement
    {head : CheckedKanHead host family cap guards walls} {left right : Fin arity} {a b : KanAnnotations scope}
    {first : KanRootCertificate head left a} {next : KanRootCertificate head right b}
    (agreement : first.AnnotatedWallJoin base next) : first.ScheduledWallJoin base next := by
  let unchanged : CheckedKanSchedule head cap walls := ⟨head, rfl, rfl, fun _ => rfl, rfl⟩
  exact ⟨cap, walls, unchanged, .refl _, .refl _, agreement⟩

theorem KanRootCertificate.ScheduledWallJoin.join
    {head : CheckedKanHead host family cap guards walls} {left right : Fin arity} {a b : KanAnnotations scope}
    {first : KanRootCertificate head left a} {next : KanRootCertificate head right b}
    (agreement : first.ScheduledWallJoin base next)
    (sound : RootSound base host) (aliases : AliasRules base host) :
    ScriptJoin base first.target next.target := by
  obtain ⟨_, _, schedule, left, right, walls⟩ := agreement
  exact first.join_after_wallSchedule next sound aliases schedule left right walls

namespace FiniteKanProfile

def listedKanWith (profile : FiniteKanProfile host) (rule : RootRelation) : RootRelation :=
  ⟨fun first next => rule.moves first next ∨ profile.moves first next⟩

def selectedKanWith (profile : FiniteKanProfile host) (rule : RootRelation) : RootRelation :=
  ⟨fun first next => rule.moves first next ∨ profile.selectedMoves first next⟩

theorem listedKanWith_sound (profile : FiniteKanProfile host) (sound : RootSound base host) :
    RootSound (profile.listedKanWith base) host :=
  fun move => move.elim sound profile.sound

theorem selectedKanWith_sound (profile : FiniteKanProfile host) (sound : RootSound base host) :
    RootSound (profile.selectedKanWith base) host :=
  fun move => move.elim sound profile.selected_sound

/-- Only the pairs consisting of the actual selected alternative and
some alternative listed at the same checked source need comparison. -/
def Synchronized (profile : FiniteKanProfile host) (rule : RootRelation) : Prop :=
  ∀ {c : Presheaf.{0}} {n arity : Nat} {site : Telescope c n} {variables : VariableDeclarations site}
    {written : Expr .formation n (site.dimensionCount + 1)} {guards : Fin arity → WrittenFace site}
    {cap : CutSource site variables} {walls : ∀ i, WallSource (decls := variables) guards i}
    {head : CheckedKanHead host written cap guards walls}
    {left right : Fin arity} {a b : KanAnnotations site}
    (selected : KanRootCertificate head left a) (other : KanRootCertificate head right b),
      profile.selectedMoves (.compose written cap guards walls) selected.target →
      b ∈ profile.candidates site written guards right → selected.ScheduledWallJoin rule other

private theorem joined_conversion {first next : CutSource scope decls}
    (profile : FiniteKanProfile host) (joined : ScriptJoin base first next) :
    SourceConversion (withScriptChanges (profile.selectedKanWith base)) first next := by
  obtain ⟨left, right, fromFirst, fromNext, scripts⟩ := joined
  have leftPath : SourceConversion (withScriptChanges (profile.selectedKanWith base)) first left :=
    fromFirst.lift id (fun move => .single (.inl
      (move.weakenRoots (nextRule := withScriptChanges (profile.selectedKanWith base)) (fun edge => .inl (.inl edge)))))
  have rightPath : SourceConversion (withScriptChanges (profile.selectedKanWith base)) next right :=
    fromNext.lift id (fun move => .single (.inl
      (move.weakenRoots (nextRule := withScriptChanges (profile.selectedKanWith base)) (fun edge => .inl (.inl edge)))))
  exact leftPath.trans ((.single (.inl (.root (.inr scripts))) : SourceConversion
    (withScriptChanges (profile.selectedKanWith base)) left right).trans rightPath.reverse)

/-- Reconstruct a removed listed edge by the real selected step and
the certified wall paths. This holds for every fixed compatible
context after lifting the resulting finite zigzag. -/
theorem expand_listed_move (profile : FiniteKanProfile host)
    (sound : RootSound base host) (aliases : AliasRules base host) (sync : profile.Synchronized base)
    {first next : CutSource scope decls} (listed : profile.moves first next) :
    SourceConversion (withScriptChanges (profile.selectedKanWith base)) first next := by
  cases found : profile.next first with
  | none => exact (profile.next_exhausted first found next listed).elim
  | some picked =>
    have selected : profile.selectedMoves first picked.val := congrArg (Option.map Subtype.val) found
    have chosenListed := picked.property
    have chosenPath : SourceConversion (withScriptChanges (profile.selectedKanWith base)) first picked.val :=
      .single (.inl (.root (.inl (.inr selected))))
    cases first <;> first | exact False.elim listed | skip
    obtain ⟨otherHead, _, _, member, other, targetEq⟩ := listed.2
    obtain ⟨firstHead, _, _, _, chosen, selectedEq⟩ := chosenListed.2
    have sameHead := Option.some.inj ((checkKanHead_complete firstHead).symm.trans (checkKanHead_complete otherHead))
    cases sameHead
    rw [selectedEq] at selected chosenPath
    rw [targetEq]
    exact chosenPath.trans (profile.joined_conversion ((sync chosen other selected member).join sound aliases))

/-- Under the stated synchronization certificates, selecting one
alternative preserves exactly the quotient conversion of all listed
alternatives and the retained base rules. -/
theorem selected_conversion_iff_listed (profile : FiniteKanProfile host)
    (sound : RootSound base host) (aliases : AliasRules base host) (sync : profile.Synchronized base)
    (first next : ScriptClass scope decls) :
    ScriptClassConversion (profile.selectedKanWith base) first next ↔
      ScriptClassConversion (profile.listedKanWith base) first next := by
  symm
  apply scriptClassConversion_iff_of_root_expansions
    (old := profile.selectedKanWith base) (extended := profile.listedKanWith base)
  · intro _ _ _ _ _ _ step
    exact step.imp id profile.selectedMoves_listed
  · intro _ _ _ _ _ _ step
    rcases step with kept | listed
    · exact .single (.inl (.root (.inl (.inl kept))))
    · exact profile.expand_listed_move sound aliases sync listed

end FiniteKanProfile

private theorem selectedRuns_in_original (profile : FiniteKanProfile host)
    {first next : CutSource scope decls} (run : ContextSteps profile.selectedRelation first next) :
    ContextSteps (scriptComputationsWithEmpty host) first next := by
  apply run.lift id
  intro _ _ step
  exact .single (step.weakenRoots (nextRule := scriptComputationsWithEmpty host) (fun selected =>
    .inl (.inl (.inl (.inl (.inl (.inl (.inl (profile.selectedPrincipal selected)))))))))

private theorem FiniteKanProfile.join_of_selected_conversions (profile : FiniteKanProfile host)
    {source first next : CutSource scope decls}
    (left : SourceConversion profile.selectedRelation source first)
    (right : SourceConversion profile.selectedRelation source next) :
    ScriptJoin (scriptComputationsWithEmpty host) first next := by
  have firstEq := (profile.normalizeSelected_eq_iff source first).mpr left
  have nextEq := (profile.normalizeSelected_eq_iff source next).mpr right
  have common := firstEq.symm.trans nextEq
  exact ⟨_, _, selectedRuns_in_original profile (profile.normalizeSelected first).path,
    selectedRuns_in_original profile (profile.normalizeSelected next).path,
    common ▸ .refl _⟩

/-- The genuinely checked two-wall opaque example prevents
unconditional retention of both original written equations by a
selected-only Kan relation. The example leaves room for a base with
additional checked joining rules. -/
theorem exists_fullKan_fork_not_conservative_selected :
    ∃ (host : Host) (declarations : VariableDeclarations (Telescope.empty PresheafNat.terminal))
      (source first next : CutSource (Telescope.empty PresheafNat.terminal) declarations),
      (∃ read, Derives host source read) ∧ PrincipalRoot host source first ∧ PrincipalRoot host source next ∧
      observe host first = observe host next ∧
      ∀ profile : FiniteKanProfile host,
        ¬ (SourceConversion profile.selectedRelation source first ∧
          SourceConversion profile.selectedRelation source next) := by
  obtain ⟨⟨read, accepted⟩, first, next, same, separated⟩ := OpaqueKanExample.accepted_opaque_wall_peak
  refine ⟨_, _, _, _, _, ⟨read, eliminate_reflects _ _ _ accepted⟩, first, next, same, ?_⟩
  intro profile both
  exact separated (profile.join_of_selected_conversions both.1 both.2)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
