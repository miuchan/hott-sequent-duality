import CubicalSignatureSimplicialWeightUnion
import CubicalSignatureSimplicialWeightSkeletalExtensions

namespace NatCubical.Glue.Sections.SignatureSimplicialWeightRelativeStages

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)
open SignatureSimplicialRepresentableWeight (Weight space diagram)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialWeightSkeleta (skeleton stage stageInclusion intoSubobject intoWeight restrictTo
  subobjectInclusion lastSource cellValue cell present)
open SignatureSimplicialWeightUnion (union Agreement includeLeft includeRight reflectsSurjection)
open SignatureSimplicialNondegenerate (Nondegenerate dimension)
open SignatureSimplicialFiltrationLifting (Filler)
open SignatureSimplicialWeightSkeletalExtensions (StageLift boundaryTest boundaryTest_top boundaryTest_bottom
  nextOfFillers nextOfFillers_retains nextOfFillers_cell boundaryFillerOfNext fibreTest boundaryFillerOfFibre
  fibreFillerOfTrivial)
open SignatureSimplicialWeightLifting (cell_natural)
open SignatureSimplicialVertexFibreRecognition (transportFiller)
open SignatureSimplicialTrivialExtension (Trivial trivialKan)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (W : Weight C) (base : Subobject W.shapes)
  {F G : Diagram.{u,u} C} (move : Transformation F G) (bottom : Transformation (diagram W) G)

/-- The actual retained chart together with the weighted ordinary skeleton. -/
abbrev shapes (n : Nat) := union W base (skeleton W n)

abbrev stageAt (n : Nat) := restrictTo W (shapes W base n)

abbrev step (n : Nat) : Transformation (stageAt W base n) (stageAt W base (n+1)) :=
  subobjectInclusion W fun _ => Or.imp id (fun h => Nat.lt_trans h (Nat.lt_succ_self n))

/-- A lift defined simultaneously on the retained chart and the indicated
    skeleton, with exact agreement along their actual overlap. -/
structure Lift (n : Nat) where
  map : Transformation (stageAt W base n) F
  over : compose map move = compose (intoSubobject W (shapes W base n)) bottom

variable {n : Nat} (old : Lift W base move bottom n)

private abbrev left := compose (includeLeft W base (skeleton W n)) old.map

def absolute : StageLift W move bottom n :=
  ⟨compose (includeRight W base (skeleton W n)) old.map,
    congrArg (compose (includeRight W base (skeleton W n))) old.over⟩

private abbrev delta := SignatureBisimplicialSkeletalAttachment.representable.{u}

private def retainedCell (q : W.shapes.grade n) (retained : base.holds q) :
    Simplicial.Map (delta n) ((restrictTo W base).obj (lastSource W q)) :=
  ⟨fun a => ⟨cellValue W q (C.id _) a.down, base.restrict a.down q retained⟩,
    fun a x => Subtype.ext
      (((space W (lastSource W q)).comp a x.down ⟨q, C.id _⟩).symm)⟩

private def retainedFiller (q : W.shapes.grade n) (retained : base.holds q) :
    Filler (boundaryTest W move bottom (absolute W base move bottom old) q) where
  map := (retainedCell W base q retained).thenMap ((left W base move bottom old).component _)
  readsTop := Simplicial.Map.ext fun a =>
    (congrArg (fun z => (old.map.component (lastSource W q)).apply z) (Subtype.ext rfl)).trans
      (boundaryTest_top W move bottom (absolute W base move bottom old) q a).symm
  readsBottom := Simplicial.Map.ext fun a =>
    (congrArg (fun t => (t.component (lastSource W q)).apply
      (((includeLeft W base (skeleton W n)).component _).apply ((retainedCell W base q retained).apply a))) old.over).trans
      (boundaryTest_bottom W move bottom (absolute W base move bottom old) q a.down).symm

/-- Only nondegenerate generators outside the retained subobject need a
    new boundary lift. The given retained lift already fills its cells. -/
abbrev OutsideFillers :=
  ∀ (q : W.shapes.grade n), Nondegenerate W.shapes q → ¬ base.holds q →
    Filler (boundaryTest W move bottom (absolute W base move bottom old) q)

variable (outside : OutsideFillers W base move bottom old)

private def chosen (q : W.shapes.grade n) (active : Nondegenerate W.shapes q) :
    Filler (boundaryTest W move bottom (absolute W base move bottom old) q) :=
  open Classical in
    if retained : base.holds q then retainedFiller W base move bottom old q retained
    else outside q active retained

private theorem chosen_reads (q : W.shapes.grade n) (active : Nondegenerate W.shapes q) (retained : base.holds q) :
    chosen W base move bottom old outside q active = retainedFiller W base move bottom old q retained := by
  unfold chosen
  rw [dite_eq_left retained]

private def nextAbsolute : StageLift W move bottom (n+1) :=
  nextOfFillers W move bottom (absolute W base move bottom old) (chosen W base move bottom old outside)

include outside in
private theorem nextAbsolute_retains :
    compose (stageInclusion W (Nat.le_succ n)) (nextAbsolute W base move bottom old outside).lift =
      (absolute W base move bottom old).lift :=
  nextOfFillers_retains W move bottom (absolute W base move bottom old) (chosen W base move bottom old outside)

private theorem compatible :
    Agreement W base (skeleton W (n+1)) (left W base move bottom old)
      (nextAbsolute W base move bottom old outside).lift := by
  intro Y m x inBase inNext
  by_cases before : dimension W.shapes x.1 < n
  · have previous := congrArg (fun t => (t.component Y).apply (n := m) ⟨x, before⟩)
      (nextAbsolute_retains W base move bottom old outside)
    exact (congrArg (fun y => (old.map.component Y).apply y) (Subtype.ext rfl)).trans previous.symm
  · let rank := present W x (Nat.le_antisymm (Nat.le_of_lt_succ inNext) (Nat.le_of_not_gt before))
    have head : W.shapes.restrict rank.index rank.chain = x.1 := congrArg Sigma.fst rank.reads
    have retained : base.holds rank.chain :=
      reflectsSurjection W base rank.index rank.onto rank.chain (head.symm ▸ inBase)
    let named := (retainedCell W base rank.chain retained).apply (ULift.up rank.index)
    have fromName : ((restrictTo W base).map rank.name).apply named = ⟨x, inBase⟩ :=
      Subtype.ext ((cell_natural W rank.chain rank.index rank.name).trans rank.reads)
    have onRight : ((cell W rank.chain).component Y).apply (rank.name, ULift.up rank.index) = ⟨x, inNext⟩ :=
      Subtype.ext rank.reads
    have reads := nextOfFillers_cell W move bottom (absolute W base move bottom old)
      (chosen W base move bottom old outside) rank.chain rank.nondegenerate Y rank.name rank.index
    have actual := congrArg (fun z => (F.map rank.name).apply (z.map.apply (ULift.up rank.index)))
      (chosen_reads W base move bottom old outside rank.chain rank.nondegenerate retained)
    exact (congrArg ((left W base move bottom old).component Y).apply fromName).symm.trans
      ((congrArg (fun t => t.apply named) ((left W base move bottom old).natural rank.name)).trans
        (actual.symm.trans (reads.symm.trans
          (congrArg ((nextAbsolute W base move bottom old outside).lift.component Y).apply onRight))))

/-- Attach exactly the genuinely missing cells, retaining the entire
    previous relative skeleton, including the fixed chart in every degree. -/
def nextOfOutside :
    { next : Lift W base move bottom (n+1) // compose (step W base n) next.map = old.map } := by
  let new := nextAbsolute W base move bottom old outside
  let agree := compatible W base move bottom old outside
  let merged := SignatureSimplicialWeightUnion.glue W base (skeleton W (n+1)) (left W base move bottom old) new.lift agree
  have fromBase := SignatureSimplicialWeightUnion.glue_left W base (skeleton W (n+1)) (left W base move bottom old) new.lift agree
  have fromStage := SignatureSimplicialWeightUnion.glue_right W base (skeleton W (n+1)) (left W base move bottom old) new.lift agree
  have projects : compose merged move = compose (intoSubobject W (shapes W base (n+1))) bottom :=
    SignatureSimplicialWeightUnion.ext W base (skeleton W (n+1))
      ((congrArg (fun t => compose t move) fromBase).trans
        (congrArg (compose (includeLeft W base (skeleton W n))) old.over))
      ((congrArg (fun t => compose t move) fromStage).trans new.over)
  refine ⟨⟨merged, projects⟩, SignatureSimplicialWeightUnion.ext W base (skeleton W n) fromBase ?_⟩
  exact (congrArg (compose (stageInclusion W (Nat.le_succ n))) fromStage).trans
    (nextAbsolute_retains W base move bottom old outside)

omit outside in
/-- Increasing the relative skeleton is equivalent to solving the
    transported fibre boundaries of the genuinely missing generators. -/
theorem next_iff_fibres (kan : ∀ Y, SignatureSimplicialHorn.Kan (move.component Y)) :
    Nonempty { next : Lift W base move bottom (n+1) // compose (step W base n) next.map = old.map } ↔
      ∀ q, Nondegenerate W.shapes q → ¬ base.holds q →
        Nonempty (Filler (fibreTest W move bottom (absolute W base move bottom old) kan q)) := by
  refine ⟨fun ⟨next⟩ q _ _ => ?_, fun tests => ?_⟩
  · have retained : compose (stageInclusion W (Nat.le_succ n)) (absolute W base move bottom next.val).lift =
        (absolute W base move bottom old).lift :=
      congrArg (compose (includeRight W base (skeleton W n))) next.property
    have filler := boundaryFillerOfNext W move bottom (absolute W base move bottom old)
      (absolute W base move bottom next.val) retained q
    exact ⟨transportFiller _ _ _ (kan _) filler⟩
  · exact ⟨nextOfOutside W base move bottom old fun q active h =>
      boundaryFillerOfFibre W move bottom (absolute W base move bottom old) kan (Classical.choice (tests q active h))⟩

section Assembly

omit old outside in
/-- A tower is numbered from the base together with the zero skeleton. -/
structure Tower where
  lift : ∀ n, Lift W base move bottom (n+1)
  retains : ∀ n, compose (step W base (n+1)) (lift (n+1)).map = (lift n).map

variable (tower : Tower W base move bottom)

private theorem tower_agree {i j : Nat} (le : i ≤ j) (Y : C.Obj) {m : Nat}
    (x : ((stageAt W base (i+1)).obj Y).grade m) :
    ((tower.lift j).map.component Y).apply
        ⟨x.val, x.property.imp id (fun h => Nat.lt_of_lt_of_le h (Nat.succ_le_succ le))⟩ =
      ((tower.lift i).map.component Y).apply x := by
  induction j with
  | zero =>
    have same := Nat.eq_zero_of_le_zero le
    subst i
    rfl
  | succ j ih =>
    obtain same | earlier := Nat.eq_or_lt_of_le le
    · subst i
      rfl
    · have small := Nat.le_of_lt_succ earlier
      exact (congrArg (fun t => (t.component Y).apply
        ⟨x.val, x.property.imp id (fun h => Nat.lt_of_lt_of_le h (Nat.succ_le_succ small))⟩) (tower.retains j)).trans
        (ih small)

private def valueAt (Y : C.Obj) {m : Nat} (x : (space W Y).grade m) : (F.obj Y).grade m :=
  ((tower.lift (dimension W.shapes x.1)).map.component Y).apply ⟨x, Or.inr (Nat.lt_succ_self _)⟩

omit old outside in
/-- Glue a compatible tower without changing the original maps on any
    relative skeleton. -/
def assemble : Transformation (diagram W) F where
  component Y := ⟨valueAt W base move bottom tower Y, fun a x => by
    let t := dimension W.shapes x.1
    let y := (space W Y).restrict a x
    let next := dimension W.shapes y.1
    have lower : next ≤ t := SignatureSimplicialNondegenerate.dimension_restrict_le a x.1
    exact (tower_agree W base move bottom tower lower Y ⟨y, Or.inr (Nat.lt_succ_self next)⟩).symm.trans
      (((tower.lift t).map.component Y).natural a ⟨x, Or.inr (Nat.lt_succ_self t)⟩)⟩
  natural f := Simplicial.Map.ext fun x =>
    congrArg (fun t => t.apply ⟨x, Or.inr (Nat.lt_succ_self _)⟩)
      ((tower.lift (dimension W.shapes x.1)).map.natural f)

omit old outside in
theorem assemble_over : compose (assemble W base move bottom tower) move = bottom :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    congrArg (fun m => (m.component Y).apply ⟨x, Or.inr (Nat.lt_succ_self _)⟩)
      (tower.lift (dimension W.shapes x.1)).over

omit old outside in
theorem assemble_reads (i : Nat) :
    compose (intoSubobject W (shapes W base (i+1))) (assemble W base move bottom tower) = (tower.lift i).map := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro m x
  let d := dimension W.shapes x.val.1
  let j := max d i
  have fromNamed := tower_agree W base move bottom tower (show d ≤ j from Nat.le_max_left _ _) Y
    ⟨x.val, Or.inr (Nat.lt_succ_self d)⟩
  have fromStage := tower_agree W base move bottom tower (show i ≤ j from Nat.le_max_right _ _) Y x
  exact fromNamed.symm.trans fromStage

omit old outside tower in
/-- Iterating the relative cell construction from a prescribed chart
    and zero lift retains that exact initial map at the end. -/
def towerFromTests (initial : Lift W base move bottom 1)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (move.component Y))
    (tests : ∀ n (lower : Lift W base move bottom (n+1)) q, Nondegenerate W.shapes q → ¬ base.holds q →
      Filler (fibreTest W move bottom (absolute W base move bottom lower) kan q)) :
    { tower : Tower W base move bottom // tower.lift 0 = initial } := by
  let next (n : Nat) (lower : Lift W base move bottom (n+1)) :=
    nextOfOutside W base move bottom lower fun q active miss =>
      boundaryFillerOfFibre W move bottom (absolute W base move bottom lower) kan (tests n lower q active miss)
  let values : ∀ n, Lift W base move bottom (n+1) :=
    Nat.rec initial fun n lower => (next n lower).val
  exact ⟨⟨values, fun n => (next n (values n)).property⟩, rfl⟩

omit old outside tower in
/-- Lift along a pointwise trivial projection relative to an arbitrary
    shape subobject, preserving the supplied natural map exactly. -/
def extendTrivial (trivial : ∀ Y, Trivial (move.component Y))
    (named : Transformation (restrictTo W base) F)
    (over : compose named move = compose (intoSubobject W base) bottom) :
    { lift : Transformation (diagram W) F //
      compose (intoSubobject W base) lift = named ∧ compose lift move = bottom } := by
  let takeBase : Transformation (stageAt W base 0) (restrictTo W base) :=
    subobjectInclusion W (fun _ known => known.resolve_right (fun impossible => Nat.not_lt_zero _ impossible))
  let first : Lift W base move bottom 0 := ⟨compose takeBase named, congrArg (compose takeBase) over⟩
  let kan := fun Y => trivialKan (move.component Y) (trivial Y)
  let zero := nextOfOutside W base move bottom first (fun q _ _ =>
    boundaryFillerOfFibre W move bottom (absolute W base move bottom first) kan
      (fibreFillerOfTrivial W move bottom (absolute W base move bottom first) kan trivial q))
  let tower := towerFromTests W base move bottom zero.val kan
    (fun _ lower q _ _ => fibreFillerOfTrivial W move bottom (absolute W base move bottom lower) kan trivial q)
  let result := assemble W base move bottom tower.val
  have retainsBase (Y : C.Obj) {m : Nat} (x : ((restrictTo W base).obj Y).grade m) :
      ((zero.val.map).component Y).apply (((includeLeft W base (skeleton W 1)).component Y).apply x) =
        (named.component Y).apply x :=
    congrArg (fun map => (map.component Y).apply (((includeLeft W base (skeleton W 0)).component Y).apply x))
      zero.property
  refine ⟨result, ?_, assemble_over W base move bottom tower.val⟩
  have reads := (assemble_reads W base move bottom tower.val 0).trans (congrArg Lift.map tower.property)
  exact transformation_ext fun Y => Simplicial.Map.ext fun x =>
    (congrArg (fun t => (t.component Y).apply (((includeLeft W base (skeleton W 1)).component Y).apply x)) reads).trans
      (retainsBase Y x)

end Assembly
end
end NatCubical.Glue.Sections.SignatureSimplicialWeightRelativeStages
