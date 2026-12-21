import CubicalSignatureBisimplicialRelativeAttachment

namespace NatCubical.Glue.Sections.SignatureBisimplicialRelativeRowAttachment

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves.Nerve (OrdinalMap)
open SignatureSimplicialRealization (Simplicial Bisimplicial)
open SignatureBisimplicialSkeletalAttachment (cells readCell read_new_injective)
open SignatureBisimplicialRelativeAttachment (previously stage stageStep latching cellToStage relative_preimage covered)

universe u

noncomputable section

variable {X Y : Bisimplicial.{u}} (f : Bisimplicial.Map X Y) (p n : Nat)

/-- The actual surjective shapes contributing new cells in outer rank p. -/
abbrev Shapes : Type u := ULift.{u} {a : OrdinalMap p n // Function.Surjective a.value}

abbrev CellSum := Simplicial.sum (fun _ : Shapes.{u} p n => Y.row n)
abbrev LatchingSum := Simplicial.sum (fun _ : Shapes.{u} p n => latching f n)

def sumInclusion : Simplicial.Map (LatchingSum f p n) (CellSum (Y := Y) p n) :=
  Simplicial.sumMap (fun _ : Shapes.{u} p n => ⟨Subtype.val, fun _ _ => rfl⟩)

private def asCell {q : Nat} (point : (CellSum (Y := Y) p n).grade q) : ((cells Y n).row p).grade q :=
  (⟨point.1.down.val⟩, point.2)

private theorem asCell_injective {q : Nat} : Function.Injective (asCell (Y := Y) p n (q := q)) := by
  intro first next same
  have route : first.1.down.val = next.1.down.val :=
    congrArg (fun point : ((cells Y n).row p).grade q => point.1.down) same
  have shape : first.1 = next.1 := congrArg (fun value => ULift.up value) (Subtype.ext route)
  exact Sigma.ext shape (heq_of_eq (congrArg (fun point : ((cells Y n).row p).grade q => point.2) same))

def attach : Simplicial.Map (LatchingSum f p n) ((stage f n).row p) where
  apply point :=
    let cell := asCell p n ((sumInclusion f p n).apply point)
    ⟨readCell Y n cell, (relative_preimage f n cell).mpr (.inr point.2.property)⟩
  natural shape value := Subtype.ext ((Y.restrict value.1.down.val).natural shape value.2.val)

def attachCell : Simplicial.Map (CellSum (Y := Y) p n) ((stage f (n+1)).row p) where
  apply point := ((cellToStage f n).row p).apply (asCell p n point)
  natural shape value := ((cellToStage f n).row p).natural shape (asCell p n value)

/-- The fixed-rank square contains only surjective shapes. The other
    outer shapes already land in the earlier stage. -/
theorem square : (attach f p n).thenMap ((stageStep f n).row p) =
    (sumInclusion f p n).thenMap (attachCell f p n) :=
  Simplicial.Map.ext fun _ => Subtype.ext rfl

theorem covered_onto {q : Nat} (point : ((stage f (n+1)).row p).grade q) :
    (∃ old, ((stageStep f n).row p).apply (n := q) old = point) ∨
    ∃ cell, (attachCell f p n).apply (n := q) cell = point := by
  rcases covered f n point with ⟨old, reads⟩ | ⟨cell, reads⟩
  · exact .inl ⟨old, reads⟩
  · by_cases onto : Function.Surjective cell.1.down.value
    · exact .inr ⟨⟨⟨cell.1.down, onto⟩, cell.2⟩, reads⟩
    · exact .inl ⟨⟨readCell Y n cell, (relative_preimage f n cell).mpr (.inl onto)⟩, reads⟩

private theorem new_cell_unique {q : Nat} (first next : (CellSum (Y := Y) p n).grade q)
    (outside : ¬ previously f n ((attachCell f p n).apply first).val)
    (same : (attachCell f p n).apply first = (attachCell f p n).apply next) : first = next :=
  asCell_injective p n
    (read_new_injective Y n (asCell p n first) (asCell p n next) (fun old => outside (.inr old))
      (congrArg (fun point : ((stage f (n+1)).row p).grade q => point.val) same))

section Glue

variable {Z : Simplicial.{u}} (old : Simplicial.Map ((stage f n).row p) Z) (new : Simplicial.Map (CellSum (Y := Y) p n) Z)

def Compatible : Prop := (attach f p n).thenMap old = (sumInclusion f p n).thenMap new

private theorem exists_new {q : Nat} (point : ((stage f (n+1)).row p).grade q) (outside : ¬ previously f n point.val) :
    ∃ cell, (attachCell f p n).apply (n := q) cell = point := by
  rcases covered_onto f p n point with ⟨old, reads⟩ | found
  · subst point
    exact (outside old.property).elim
  · exact found

private def glueValue {q : Nat} (point : ((stage f (n+1)).row p).grade q) : Z.grade q := by
  classical
  exact if before : previously f n point.val then old.apply ⟨point.val, before⟩
    else new.apply (Classical.choose (exists_new f p n point before))

private theorem glue_readsOld {q : Nat} (point : ((stage f n).row p).grade q) :
    glueValue f p n old new (((stageStep f n).row p).apply point) = old.apply point := by
  unfold glueValue
  split
  · rfl
  · rename_i outside
    exact (outside point.property).elim

variable (agrees : Compatible f p n old new)

include agrees in
private theorem glue_readsNew {q : Nat} (cell : (CellSum (Y := Y) p n).grade q) :
    glueValue f p n old new ((attachCell f p n).apply cell) = new.apply cell := by
  unfold glueValue
  split
  · rename_i before
    let actual := asCell p n cell
    have oldGenerator : previously f n cell.2 := by
      rcases (relative_preimage f n actual).mp before with impossible | old
      · exact (impossible cell.1.down.property).elim
      · exact old
    let boundary : (LatchingSum f p n).grade q := ⟨cell.1, ⟨cell.2, oldGenerator⟩⟩
    exact congrArg (fun map : Simplicial.Map (LatchingSum f p n) Z => map.apply boundary) agrees
  · rename_i outside
    let picked := Classical.choose (exists_new f p n ((attachCell f p n).apply cell) outside)
    have read : (attachCell f p n).apply picked = (attachCell f p n).apply cell :=
      Classical.choose_spec (exists_new f p n _ outside)
    exact congrArg new.apply (new_cell_unique f p n picked cell
      (fun included => outside ((congrArg (fun point : ((stage f (n+1)).row p).grade q => point.val) read) ▸ included)) read)

/-- A genuine pushout of the coproduct of latching inclusions indexed
    by surjective shapes. The extension retains the actual inner ordinal
    restrictions, including degenerate values entering the boundary. -/
def glue : Simplicial.Map ((stage f (n+1)).row p) Z where
  apply := glueValue f p n old new
  natural shape point := by
    rcases covered_onto f p n point with ⟨oldPoint, same⟩ | ⟨cell, same⟩
    · subst point
      exact (congrArg (glueValue f p n old new) (((stageStep f n).row p).natural shape oldPoint).symm).trans
        ((glue_readsOld f p n old new ((stage f n).row p |>.restrict shape oldPoint)).trans
          ((old.natural shape oldPoint).trans (congrArg (Z.restrict shape) (glue_readsOld f p n old new oldPoint).symm)))
    · subst point
      exact (congrArg (glueValue f p n old new) ((attachCell f p n).natural shape cell).symm).trans
        ((glue_readsNew f p n old new agrees ((CellSum (Y := Y) p n).restrict shape cell)).trans
          ((new.natural shape cell).trans (congrArg (Z.restrict shape) (glue_readsNew f p n old new agrees cell).symm)))

theorem glue_reads_old : ((stageStep f n).row p).thenMap (glue f p n old new agrees) = old :=
  Simplicial.Map.ext fun point => glue_readsOld f p n old new point

theorem glue_reads_new : (attachCell f p n).thenMap (glue f p n old new agrees) = new :=
  Simplicial.Map.ext fun cell => glue_readsNew f p n old new agrees cell

theorem glue_unique (other : Simplicial.Map ((stage f (n+1)).row p) Z)
    (readsOld : ((stageStep f n).row p).thenMap other = old) (readsNew : (attachCell f p n).thenMap other = new) :
    other = glue f p n old new agrees := by
  apply Simplicial.Map.ext
  intro q point
  rcases covered_onto f p n point with ⟨oldPoint, same⟩ | ⟨cell, same⟩
  · subst point
    exact (congrArg (fun map : Simplicial.Map ((stage f n).row p) Z => map.apply oldPoint) readsOld).trans
      (glue_readsOld f p n old new oldPoint).symm
  · subst point
    exact (congrArg (fun map : Simplicial.Map (CellSum (Y := Y) p n) Z => map.apply cell) readsNew).trans
      (glue_readsNew f p n old new agrees cell).symm

end Glue

end
end NatCubical.Glue.Sections.SignatureBisimplicialRelativeRowAttachment
