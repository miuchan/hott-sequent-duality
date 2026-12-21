import CubicalSignatureNativeRelativeKanCompletionBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanForward

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra Preserves)
open SignatureNativeRelativeKanBoxArity (boxes)
open SignatureNativeRelativeKanBoxSignature (signature)
open SignatureNativeRelativeKanBoxAlgebras (Choices algebra readChoices read_algebra algebra_read preserved_fill)
open SignatureNativeRelativeKanBoxBaseChange (pullback pullbackMove choices oldBox)
open SignatureNativeRelativeKanCompletion (free chosen chosenKan seedUnit lift lift_seed lift_preserves lift_unique)
open SignatureNativePathInputRule (evaluateCube evaluateCube_map)

universe u

noncomputable section

variable {A B C : Context.{u}}
  {X : Object A} {Y : Object B} {Z : Object C} {f : Map A B} {g : Map B C}

private def intoPullback (map : FamilyMap X.project Y.project f) : Move X (pullback f Y) where
  val := ⟨fun point => ⟨(X.project.apply point, map.value.apply point), map.over point⟩,
    fun point sub => Subtype.ext (Prod.ext (X.project.natural point sub) (map.value.natural point sub))⟩
  property := rfl

private abbrev outOfPullback (Y : Object B) (f : Map A B) := Y.project.pullbackFamilyMap f

def mapBox (map : FamilyMap X.project Y.project f) {d : Nat} (point : (boxes X).At d) : (boxes Y).At d :=
  ⟨map.mapBox point.val, point.property⟩

private theorem pullback_box (map : FamilyMap X.project Y.project f) {d : Nat} (point : (boxes X).At d) :
    (oldBox f Y).apply ((SignatureNativeRelativeKanBoxArity.map (intoPullback map)).apply point) = mapBox map point :=
  Subtype.ext (Box.ext_components rfl rfl rfl (fun _ _ _ => rfl))

/-- A map over a changing base can preserve the chosen whole filler
    of every original admissible box. -/
def KeepsFillers (map : FamilyMap X.project Y.project f) (source : Choices X) (target : Choices Y) : Prop :=
  ∀ {d : Nat} (point : (boxes X).At d),
    map.value.apply (source.fill.apply point) = target.fill.apply (mapBox map point)

private theorem keeps_comp {first : FamilyMap X.project Y.project f} {next : FamilyMap Y.project Z.project g}
    {old : Choices X} {middle : Choices Y} {later : Choices Z}
    (oldKept : KeepsFillers first old middle) (newKept : KeepsFillers next middle later) :
    KeepsFillers (first.thenFamily next) old later := fun point =>
  (congrArg next.value.apply (oldKept point)).trans ((newKept (mapBox first point)).trans
    (congrArg later.fill.apply (Subtype.ext (FamilyMap.mapBox_then first next point.val))))

private theorem same_base_preserves {source target : Algebra (signature A)}
    (move : Move source.carrier target.carrier)
    (kept : ∀ {d} (box : (boxes source.carrier).At d),
      move.val.apply ((readChoices source).fill.apply box) =
        (readChoices target).fill.apply ((SignatureNativeRelativeKanBoxArity.map move).apply box)) :
    Preserves (signature A) source target move := by
  change source.operation.val.thenMap move.val = ((signature A).input.map move).val.thenMap target.operation.val
  rw [← algebra_read source, ← algebra_read target]
  apply Map.equal_of_apply_eq
  intro d point
  exact (evaluateCube_map move.val ((readChoices source).fill.apply point.1) point.2.down).trans
    (congrArg (fun cube => evaluateCube target.carrier.total cube point.2.down) (kept point.1))

private def originalMap (map : FamilyMap X.project Y.project f) :
    FamilyMap X.project (free Y).carrier.project f :=
  ⟨map.value.thenMap (seedUnit Y).val, fun point =>
    (congrArg (fun name => name.apply (map.value.apply point)) (seedUnit Y).property).trans (map.over point)⟩

private abbrev targetAlgebra (Y : Object B) (f : Map A B) := algebra (choices f (chosen Y))

private def inSlice (map : FamilyMap X.project Y.project f) :
    Move (free X).carrier (pullback f (free Y).carrier) :=
  lift X (target := targetAlgebra Y f) (intoPullback (originalMap map))

/-- Extend an arbitrary map across the actual relative Kan completions.
    The target is pulled back with its original complete selected fillers. -/
def forward (map : FamilyMap X.project Y.project f) :
    FamilyMap (free X).carrier.project (free Y).carrier.project f :=
  ⟨(inSlice map).val.thenMap (outOfPullback (free Y).carrier f).value,
    fun point => (((inSlice map).val.apply point).property).trans
      (congrArg f.apply (congrArg (fun name => name.apply point) (inSlice map).property))⟩

theorem forward_seed (map : FamilyMap X.project Y.project f) :
    (seedUnit X).val.thenMap (forward map).value = map.value.thenMap (seedUnit Y).val :=
  congrArg (fun move => move.thenMap (outOfPullback (free Y).carrier f).value)
    (lift_seed X (target := targetAlgebra Y f) (intoPullback (originalMap map)))

theorem forward_fillers (map : FamilyMap X.project Y.project f) :
    KeepsFillers (forward map) (chosen X) (chosen Y) := by
  intro d point
  have survives := preserved_fill (source := free X) (target := targetAlgebra Y f) (inSlice map)
    (lift_preserves X (target := targetAlgebra Y f) (intoPullback (originalMap map))) point
  have whole := congrArg (outOfPullback (free Y).carrier f).value.apply survives
  rw [read_algebra] at whole
  exact whole.trans (congrArg (chosen Y).fill.apply (pullback_box (forward map) point))

/-- The full line comparison gives preservation of the original
    chosen CCHM upper-face composition. -/
theorem forward_kan (map : FamilyMap X.project Y.project f) :
    (forward map).Preserves (chosenKan X) (chosenKan Y) := by
  intro d box allowed
  exact ((forward map).value.natural ((chosen X).fill.apply ⟨box, allowed⟩) (CubeSub.close true)).symm.trans
    (congrArg (fun cube => (free Y).carrier.total.restrict cube (CubeSub.close true))
      (forward_fillers map ⟨box, allowed⟩))

/-- The extended map is determined by its seed and whole filler laws
    even when its base map has no inverse. -/
theorem forward_unique (map : FamilyMap X.project Y.project f)
    (other : FamilyMap (free X).carrier.project (free Y).carrier.project f)
    (seed : (seedUnit X).val.thenMap other.value = map.value.thenMap (seedUnit Y).val)
    (keeps : KeepsFillers other (chosen X) (chosen Y)) : other = forward map := by
  let candidate := intoPullback other
  have seedFits : (seedUnit X).val.thenMap candidate.val = (intoPullback (originalMap map)).val := by
    apply Map.equal_of_apply_eq
    intro d point
    exact Subtype.ext (Prod.ext (congrArg (fun name => name.apply point) (seedUnit X).property)
      (congrArg (fun name => name.apply point) seed))
  have preserves : Preserves (signature A) (free X) (targetAlgebra Y f) candidate := by
    apply same_base_preserves (source := free X) (target := targetAlgebra Y f) candidate
    intro d box
    rw [read_algebra]
    exact Subtype.ext (Prod.ext (congrArg (fun name => name.apply box) (chosen X).over)
      ((keeps box).trans (congrArg (chosen Y).fill.apply (pullback_box other box)).symm))
  have unique := lift_unique X (target := targetAlgebra Y f) (intoPullback (originalMap map))
    candidate preserves seedFits
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg (fun move : Move (free X).carrier (pullback f (free Y).carrier) =>
    (outOfPullback (free Y).carrier f).value.apply (move.val.apply (d := d) point)) unique

theorem forward_id (X : Object A) :
    forward (FamilyMap.identityFamily X.project) = FamilyMap.identityFamily (free X).carrier.project := by
  symm
  apply forward_unique
  · rfl
  · intro d box
    exact congrArg (chosen X).fill.apply (Subtype.ext (FamilyMap.mapBox_identity box.val)).symm

theorem forward_comp (first : FamilyMap X.project Y.project f) (next : FamilyMap Y.project Z.project g) :
    forward (first.thenFamily next) = (forward first).thenFamily (forward next) := by
  symm
  apply forward_unique
  · exact (congrArg (fun reads => reads.thenMap (forward next).value) (forward_seed first)).trans
      (congrArg first.value.thenMap (forward_seed next))
  · exact keeps_comp (forward_fillers first) (forward_fillers next)

theorem forward_congr {base : Map A B} (sameBase : f = base)
    (first : FamilyMap X.project Y.project f) (next : FamilyMap X.project Y.project base)
    (sameValue : first.value = next.value) : (forward first).value = (forward next).value := by
  cases sameBase
  cases FamilyMap.equal_of_value_eq (fun point => congrArg (fun name => name.apply point) sameValue)
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanForward
