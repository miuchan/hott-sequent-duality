import CubicalNativeCheckedFormedSystems

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedFormedSystems

open CheckedTermSystems (face intersection inclusion)
open MixedSubstitution

variable {c new : Presheaf.{0}} {n k : Nat} {scope : Telescope c n} {target : Telescope new k}
  {decls : VariableDeclarations scope} {host : Host} {width : Nat} {guards : Fin width → WrittenFace scope}
  {change : Map new c} (substitution : MixedSubstitution.Code new scope change)
  (declarations : VariableDeclarations target)

def movedGuards (i : Fin width) : WrittenFace target := (guards i).substitute target substitution

private abbrev moved (target : Telescope new k) (substitution : MixedSubstitution.Code new scope change)
    (guards : Fin width → WrittenFace scope) := movedGuards (target := target) (guards := guards) substitution

theorem movedFace (i : Fin width) : face (moved target substitution guards) i = (face guards i).pull change :=
  congrArg DependentKan.Exterior.face ((guards i).interpret_substitute target substitution)

private theorem movedHolds {i : Fin width} {point : new.At d}
    (active : (face (moved target substitution guards) i).holds point) :
    (face guards i).holds (change.apply point) :=
  Eq.mp (congrArg (fun f : Face new => f.holds point) (movedFace (guards := guards) (target := target) substitution i)) active

def movedBranchMap (i : Fin width) : Map (face (moved target substitution guards) i).context (face guards i).context :=
  ⟨fun point => ⟨change.apply point.val, movedHolds substitution point.property⟩,
    fun point sub => Subtype.ext (change.natural point.val sub)⟩

def movedCommonMap (i j : Fin width) :
    Map (common (moved target substitution guards) i j).context (common guards i j).context :=
  ⟨fun point => ⟨change.apply point.val,
    movedHolds (target := target) (guards := guards) substitution (i := i) point.property.1,
    movedHolds (target := target) (guards := guards) substitution (i := j) point.property.2⟩,
    fun point sub => Subtype.ext (change.natural point.val sub)⟩

variable (system : System host scope decls guards)

/-- The actual original written formation is retained as the operand
of the mixed cut in its new face context. -/
def movedBranch (i : Fin width) :
    Formation host (.face target (face (moved target substitution guards) i)) (declarations.faceExtension _) :=
  .cut _ _ (MixedSubstitution.Code.factor (.face scope (face guards i)) (movedBranchMap substitution i)) (system.branches i)

private abbrev toLeft (i j : Fin width) : Map (common guards i j).context (face guards i).context :=
  inclusion (common guards i j) (face guards i) fun active => active.1

private abbrev toRight (i j : Fin width) : Map (common guards i j).context (face guards j).context :=
  inclusion (common guards i j) (face guards j) fun active => active.2

private def moveCommon (i j : Fin width) (row : Formation host
    (.face scope (common guards i j)) (decls.faceExtension (common guards i j))) :
    Formation host (.face target (common (moved target substitution guards) i j)) (declarations.faceExtension _) :=
  .cut _ _ (MixedSubstitution.Code.factor (.face scope (common guards i j)) (movedCommonMap substitution i j)) row

private theorem leftSquare (i j : Fin width) :
    (toLeft (guards := moved target substitution guards) i j).thenMap (movedBranchMap substitution i) =
      (movedCommonMap substitution i j).thenMap (toLeft (guards := guards) i j) :=
  Map.equal_of_apply_eq (fun _ => Subtype.ext rfl)

private theorem rightSquare (i j : Fin width) :
    (toRight (guards := moved target substitution guards) i j).thenMap (movedBranchMap substitution j) =
      (movedCommonMap substitution i j).thenMap (toRight (guards := guards) i j) :=
  Map.equal_of_apply_eq (fun _ => Subtype.ext rfl)

private theorem leftRecheck (i j : Fin width) : Conversion host
    (leftCut (moved target substitution guards) (i := i) (j := j) (movedBranch substitution declarations system i))
    (moveCommon substitution declarations i j (leftCut guards (i := i) (j := j) (system.branches i))) := by
  let oldBranch := MixedSubstitution.Code.factor (.face scope (face guards i))
    (movedBranchMap (target := target) substitution i)
  let localBranch := MixedSubstitution.Code.factor (.face target (face (moved target substitution guards) i))
    (toLeft (guards := moved target substitution guards) i j)
  let oldRestriction := MixedSubstitution.Code.factor (.face scope (face guards i)) (toLeft (guards := guards) i j)
  let localCommon := MixedSubstitution.Code.factor (.face scope (common guards i j))
    (movedCommonMap (target := target) (guards := guards) substitution i j)
  let term := system.branches i
  exact .trans (.fuse oldBranch localBranch term)
    (.trans (.sameCut (leftSquare substitution i j)
      (oldBranch.precompose (toLeft (guards := moved target substitution guards) i j))
      (oldRestriction.precompose (movedCommonMap substitution i j)) term)
      (.symm (.fuse oldRestriction localCommon term)))

private theorem rightRecheck (i j : Fin width) : Conversion host
    (rightCut (moved target substitution guards) (i := i) (j := j) (movedBranch substitution declarations system j))
    (moveCommon substitution declarations i j (rightCut guards (i := i) (j := j) (system.branches j))) := by
  let oldBranch := MixedSubstitution.Code.factor (.face scope (face guards j))
    (movedBranchMap (target := target) substitution j)
  let localBranch := MixedSubstitution.Code.factor (.face target (face (moved target substitution guards) j))
    (toRight (guards := moved target substitution guards) i j)
  let oldRestriction := MixedSubstitution.Code.factor (.face scope (face guards j)) (toRight (guards := guards) i j)
  let localCommon := MixedSubstitution.Code.factor (.face scope (common guards i j))
    (movedCommonMap (target := target) (guards := guards) substitution i j)
  let term := system.branches j
  exact .trans (.fuse oldBranch localBranch term)
    (.trans (.sameCut (rightSquare substitution i j)
      (oldBranch.precompose (toRight (guards := moved target substitution guards) i j))
      (oldRestriction.precompose (movedCommonMap substitution i j)) term)
      (.symm (.fuse oldRestriction localCommon term)))

include system in
private theorem movedCovers (point : new.At d) : ∃ i, (face (moved target substitution guards) i).holds point := by
  obtain ⟨i, active⟩ := system.covers (change.apply point)
  refine ⟨i, ?_⟩
  rw [movedFace substitution i]
  exact active

/-- Move the written system by actual mixed cuts. Original overlap
conversion derivations are carried through the two structural
squares, without supplying new target overlap checks. -/
def pull : System host target declarations (moved target substitution guards) where
  branches := movedBranch substitution declarations system
  covers point := movedCovers substitution system point
  overlaps i j := .trans (leftRecheck substitution declarations system i j)
    (.trans (.cut (MixedSubstitution.Code.factor (.face scope (common guards i j)) (movedCommonMap substitution i j))
      (system.overlaps i j)) (.symm (rightRecheck substitution declarations system i j)))

/-- The moved source system has the original chosen Kan family
after strict reindexing, not just equivalent carriers. -/
theorem pull_read :
    (reading (pull substitution declarations system)).expected.type = (reading system).expected.type.reindex change := by
  symm
  apply FormedSystemDescent.unique (native (pull substitution declarations system))
  intro i
  let old := forgetFace (face guards i)
  let localFace := forgetFace (face (moved target substitution guards) i)
  let movedBranch := movedBranchMap (target := target) (guards := guards) substitution i
  let assembled := (reading system).expected.type
  have square : localFace.thenMap change = movedBranch.thenMap old := Map.equal_of_apply_eq (fun _ => rfl)
  exact ((assembled.reindex_compose change localFace).trans
    ((congrArg assembled.reindex square).trans (assembled.reindex_compose old movedBranch).symm)).trans
    (congrArg (fun type => type.reindex movedBranch) (branch_read system i))

theorem pull_canonical :
    canonicalReading (reading (pull substitution declarations system)).expected.type =
      canonicalReading ((reading system).expected.type.reindex change) :=
  congrArg canonicalReading (pull_read substitution declarations system)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedFormedSystems
