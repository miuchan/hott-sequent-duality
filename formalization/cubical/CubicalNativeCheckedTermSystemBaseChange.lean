import CubicalNativeCheckedTermSystems

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedTermSystems

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open DependentKan (Exterior)
open LexicalSubstitution (Geometry)

variable {c new : Presheaf.{0}} {n k : Nat} {scope : Telescope c n} {target : Telescope new k}
  {decls : VariableDeclarations scope} {host : Host} {type : Small c} {form : Derivation c type}
  {width : Nat} {guards : Fin width → WrittenFace scope}
  (system : System host scope decls form guards)
  {written : LexicalSubstitution n scope.dimensionCount k target.dimensionCount}
  (change : Geometry scope target written)

def movedGuards (i : Fin width) : WrittenFace target := (guards i).substitute target change.code

theorem movedFace (i : Fin width) : face (movedGuards (guards := guards) change) i = (face guards i).pull change.map :=
  congrArg Exterior.face ((guards i).interpret_substitute target change.code)

theorem movedVisible (i : Fin width) (point : new.At d) :
    (face (movedGuards (guards := guards) change) i).holds point ↔ (face guards i).holds (change.map.apply point) := by
  rw [movedFace]
  rfl

include system in
private theorem movedCover (point : new.At d) : ∃ i, (face (movedGuards (guards := guards) change) i).holds point := by
  obtain ⟨i, active⟩ := system.cover (change.map.apply point)
  exact ⟨i, (movedVisible change i point).mpr active⟩

/-- Re-run the first-guard search on the actual written substituted
table. The selected index need not be named by its original clock. -/
def movedSelect (point : new.At d) : {i : Fin width // (face (movedGuards (guards := guards) change) i).holds point} :=
  selectOn (movedGuards (guards := guards) change) point (movedCover system change point)

private def movedAt (point : new.At d) : (type.reindex change.map).family.total.At d :=
  let chosen := movedSelect system change point
  let inside : (face guards chosen.val).context.At d :=
    ⟨change.map.apply point, (movedVisible change chosen.val point).mp chosen.property⟩
  let row := system.rows chosen.val
  (type.family.reindexLift change.map).lift point (row.intoTotal.apply inside) (row.intoTotal_base inside)

private theorem movedAt_projects (point : new.At d) :
    (type.family.reindexFamilyMap change.map).value.apply (movedAt system change point) =
      (assemble system).member.apply (change.map.apply point) :=
  ((type.family.reindexLift change.map).lift_value _ _ _).trans
    (branch_read system (movedSelect system change point).val _).symm

private theorem movedAt_eq (point : new.At d) :
    movedAt system change point = ((assemble system).pull change.map).member.apply point :=
  (type.family.reindexLift change.map).ext
    ((type.family.reindexLift change.map).lift_parameter _ _ _ |>.trans
      (((assemble system).pull change.map).indexed point).symm)
    ((movedAt_projects system change point).trans
      (Section.recover_value (Comparison.canonical type change.map) ((assemble system).along change.map) point).symm)

/-- Assembly on the moved table uses the actual new guard tests,
then reads the original branch under the given mixed substitution. -/
def reassemble : Section (type.reindex change.map) where
  member :=
    { apply := movedAt system change
      natural := fun point sub =>
        (congrArg (fun value => (type.reindex change.map).family.total.restrict value sub)
          (movedAt_eq system change point)).trans
          ((((assemble system).pull change.map).member.natural point sub).trans
            (movedAt_eq system change (new.restrict point sub)).symm) }
  indexed point :=
    (congrArg (type.reindex change.map).family.projection.apply (movedAt_eq system change point)).trans
      (((assemble system).pull change.map).indexed point)

theorem reassemble_eq : reassemble system change = (assemble system).pull change.map :=
  section_eq_of_member (Map.equal_of_apply_eq (movedAt_eq system change))

def reassembledReading : SurfaceReading target :=
  .ofDecorated (NativeJudgement.quoteDecorated (scope := target)
    (.supplied (.pull form change.map) (reassemble system change)))

theorem reassembledReading_exact :
    (reassembledReading system change).inferredMember = (reading system).inferredMember.onPullback change.map := by
  rw [reading_exact system]
  change InferredMember.mk _ (reassemble system change) (NativeJudgement.quoteDecorated (scope := target)
    (.supplied (.pull form change.map) (reassemble system change))).read.formation = _
  rw [NativeJudgement.quoteDecorated_read]
  exact congrArg (fun member => InferredMember.mk _ member (.pull form change.map)) (reassemble_eq system change)

variable (targetDecls : VariableDeclarations target)

/-- The actual mixed cut used to recheck the old written branch in
its new, substituted face context. -/
def branchContext (i : Fin width) : Lexical.SubstitutionContext :=
  ⟨.face scope (face guards i), .face target (face (movedGuards (guards := guards) change) i), written,
    change.underFaceOf _ _ (movedFace change i),
    decls.faceExtension _, targetDecls.faceExtension _⟩

def movedBranch (i : Fin width) :
    CutSource (.face target (face (movedGuards (guards := guards) change) i)) (targetDecls.faceExtension _) :=
  .cut (branchContext change targetDecls i) (system.rows i).written

def movedBranchReading (i : Fin width) : SurfaceReading (.face target (face (movedGuards (guards := guards) change) i)) :=
  (SurfaceReading.ofDecorated (system.rows i).checked.term).pull _
    (branchContext (decls := decls) change targetDecls i).geometry.map

/-- Each actual source branch independently checks after the mixed
cut. No target conversion registry or new membership is assumed. -/
theorem movedBranch_checks (i : Fin width) :
    Derives host (movedBranch system change targetDecls i) (movedBranchReading system change targetDecls i) :=
  .cut (system.rows i).derives

private theorem originalBranch_reading (i : Fin width) :
    (SurfaceReading.ofDecorated (system.rows i).checked.term).inferredMember =
      (reading system).inferredMember.onPullback (forgetFace (face guards i)) := by
  rw [reading_exact system]
  change InferredMember.mk _ _ (system.rows i).checked.term.read.formation = _
  rw [(system.rows i).checked.formation]
  exact congrArg (fun member => InferredMember.mk _ member (.pull form (forgetFace (face guards i))))
    (branch_restriction system i).symm

/-- The entire reading of the independently rechecked branch agrees
with the restriction of the reassembled term, after the existing
unit/fusion computation of successive pull formations. -/
theorem movedBranch_read (i : Fin width) :
    (movedBranchReading system change targetDecls i).inferredMember.unital =
      ((reassembledReading system change).inferredMember.onPullback
        (forgetFace (face (movedGuards (guards := guards) change) i))).unital := by
  let base := reading system |>.inferredMember
  let old := forgetFace (face guards i)
  let newFace := forgetFace (face (movedGuards (guards := guards) change) i)
  let row := SurfaceReading.ofDecorated (system.rows i).checked.term
  let leg := (branchContext (decls := decls) (guards := guards) change targetDecls i).geometry.map
  have through : leg.thenMap old = newFace.thenMap change.map :=
    change.underFaceOf_project (movedFace change i)
  have before : (movedBranchReading system change targetDecls i).inferredMember =
      row.inferredMember.onPullback leg :=
    row.pull_reading (.face target (face (movedGuards (guards := guards) change) i)) leg
  have oldRead : row.inferredMember = base.onPullback old := originalBranch_reading system i
  have branchRead := congrArg InferredMember.unital (before.trans (congrArg (·.onPullback leg) oldRead))
  have same := congrArg (fun map => (base.onPullback map).unital) through
  have final := congrArg (fun current => (current.onPullback newFace).unital)
    (reassembledReading_exact system change).symm
  exact branchRead.trans ((base.unital_pull_compose old leg).trans
    (same.trans ((base.unital_pull_compose change.map newFace).symm.trans final)))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedTermSystems
