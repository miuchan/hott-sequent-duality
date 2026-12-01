import CubicalSignatureBrownDenominatorComparison
import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.UniformRoofObstruction

open BoundSides (CubeSub Dimension)
open VertexLabelKernel (Vertex pre pre_congruent evaluate_subst)
open BrownDenominators (UniformFillers)

/-- An unlabelled two-block partition of the vertices of a cube.
    The Boolean table witnessing the partition is kept only in Prop. -/
def Partition (d : Nat) :=
  { partition : Vertex d → Vertex d → Bool //
    ∃ table : Vertex d → Bool, ∀ a b, partition a b = (table a == table b) }

private theorem pre_comp {d e f : Nat} (first : CubeSub d e) (next : CubeSub e f) (v : Vertex f) :
    pre (first.thenDo next) v = pre first (pre next v) :=
  funext fun name => evaluate_subst (first name) next v

def partitionSpace : Presheaf.{0} where
  At := Partition
  restrict partition move := ⟨fun a b => partition.val (pre move a) (pre move b), by
    obtain ⟨table,same⟩ := partition.property
    exact ⟨table ∘ pre move,fun a b => same (pre move a) (pre move b)⟩⟩
  identity _ := rfl
  compose partition first next := Subtype.ext (funext fun a => funext fun b => by
    simp only [pre_comp first next])
  congruent := by
    intro d e partition first next same
    exact Subtype.ext (funext fun a => funext fun b =>
      (congrArg (fun v => partition.val v (pre first b)) (pre_congruent same a)).trans
        (congrArg (partition.val (pre next a)) (pre_congruent same b)))

private def flip : CubeSub 1 1 := fun name => .literal name false

private theorem flip_twice : flip.thenDo flip = CubeSub.identity := rfl

private def point (side : Bool) : Vertex 1 := fun _ => side

private theorem pre_flip (side : Bool) : pre flip (point side) = point (!side) := rfl

/-- A probe is split when its endpoints lie in different blocks. -/
def Split (base : Partition d) (probe : CubeSub d 1) : Prop :=
  base.val (pre probe (point false)) (pre probe (point true)) = false

private theorem split_pull (base : Partition d) (move : CubeSub d e) (probe : CubeSub e 1) :
    Split (partitionSpace.restrict base move) probe ↔ Split base (move.thenDo probe) := by
  change base.val (pre move (pre probe (point false))) (pre move (pre probe (point true))) = false ↔ _
  simp only [Split, pre_comp]

/-- Orientations are attached to probes rather than vertices, so
    arbitrary partial orientations can extend independently. -/
structure Orientation (d : Nat) where
  base : Partition d
  label : CubeSub d 1 → Bool
  congruent : ∀ {one other}, CubeEquivalent one other → label one = label other
  opposite : ∀ probe, Split base probe → label (probe.thenDo flip) = !label probe

namespace Orientation

theorem ext {a b : Orientation d} (base : a.base = b.base) (labels : a.label = b.label) : a = b := by
  cases a
  cases b
  cases base
  cases labels
  rfl

def restrict (a : Orientation d) (move : CubeSub d e) : Orientation e where
  base := partitionSpace.restrict a.base move
  label probe := a.label (move.thenDo probe)
  congruent := by
    intro one other same
    exact a.congruent (CubeEquivalent.before same move)
  opposite probe split := by
    rw [← cube_compose]
    exact a.opposite (move.thenDo probe) ((split_pull a.base move probe).mp split)

end Orientation

def orientationSpace : Presheaf.{0} where
  At := Orientation
  restrict := Orientation.restrict
  identity member := Orientation.ext (partitionSpace.identity member.base) rfl
  compose member first next := Orientation.ext (partitionSpace.compose member.base first next)
    (funext fun probe => congrArg member.label (cube_compose first next probe).symm)
  congruent := by
    intro d e member first next same
    exact Orientation.ext (partitionSpace.congruent member.base same)
      (funext fun probe => member.congruent (CubeEquivalent.after same probe))

def forgetOrientation : Map orientationSpace partitionSpace where
  apply member := member.base
  natural _ _ := rfl

section Fillers

variable {face : Extent d} (boundary : Partial orientationSpace face)
  (base : Partition d) (over : CubeLifting.OnCube forgetOrientation base boundary)

private noncomputable def tableOf : Vertex d → Bool := Classical.choose base.property

private theorem table_eq (a b : Vertex d) : base.val a b = (tableOf base a == tableOf base b) :=
  Classical.choose_spec base.property a b

private theorem default_opposite (probe : CubeSub d 1) (split : Split base probe) :
    tableOf base (pre (probe.thenDo flip) (point false)) = !(tableOf base (pre probe (point false))) := by
  rw [pre_comp, pre_flip]
  unfold Split at split
  rw [table_eq] at split
  cases first : tableOf base (pre probe (point false)) <;>
    cases second : tableOf base (pre probe (point true)) <;> simp_all

private theorem flip_visible (probe : CubeSub d 1) :
    face.holds probe ↔ face.holds (probe.thenDo flip) := by
  refine ⟨fun visible => face.stable visible flip, fun visible => ?_⟩
  have twice := face.stable visible flip
  rw [cube_compose, flip_twice, cube_right_identity] at twice
  exact twice

private noncomputable def filledLabel (probe : CubeSub d 1) : Bool := by
  classical
  exact if shown : face.holds probe then (boundary.value probe shown).label CubeSub.identity
    else tableOf base (pre probe (point false))

private theorem filledLabel_congruent {one other : CubeSub d 1} (same : CubeEquivalent one other) :
    filledLabel boundary base one = filledLabel boundary base other := by
  classical
  unfold filledLabel
  by_cases shown : face.holds one
  · have otherShown := (face.congruent same).mp shown
    simp only [dite_eq_left shown, dite_eq_left otherShown]
    exact congrArg (fun value : Orientation 1 => value.label CubeSub.identity)
      (boundary.congruent same shown otherShown)
  · have otherHidden := fun visible => shown ((face.congruent same).mpr visible)
    simp only [dite_eq_right shown, dite_eq_right otherHidden, pre_congruent same]

include over in
private theorem read_split (probe : CubeSub d 1) (shown : face.holds probe) (split : Split base probe) :
    Split (boundary.value probe shown).base CubeSub.identity := by
  have reads := over probe shown
  change (boundary.value probe shown).base = partitionSpace.restrict base probe at reads
  rw [reads]
  exact (split_pull base probe CubeSub.identity).mpr (by rwa [cube_right_identity])

include over in
private theorem filledLabel_opposite (probe : CubeSub d 1) (split : Split base probe) :
    filledLabel boundary base (probe.thenDo flip) = !(filledLabel boundary base probe) := by
  classical
  unfold filledLabel
  by_cases shown : face.holds probe
  · have flipped := (flip_visible (face := face) probe).mp shown
    simp only [dite_eq_left flipped, dite_eq_left shown]
    have actual := congrArg (fun value : Orientation 1 => value.label CubeSub.identity)
      (boundary.natural probe flip shown flipped)
    change (boundary.value probe shown).label (flip.thenDo CubeSub.identity) =
      (boundary.value (probe.thenDo flip) flipped).label CubeSub.identity at actual
    rw [cube_right_identity] at actual
    exact actual.symm.trans ((boundary.value probe shown).opposite CubeSub.identity
      (read_split boundary base over probe shown split))
  · have inverted := fun visible => shown ((flip_visible (face := face) probe).mpr visible)
    simp only [dite_eq_right shown, dite_eq_right inverted]
    exact default_opposite base probe split

private noncomputable def fillOrientation : Orientation d :=
  ⟨base,filledLabel boundary base,filledLabel_congruent boundary base,filledLabel_opposite boundary base over⟩

include over in
private theorem fill_agrees {e : Nat} (move : CubeSub d e) (shown : face.holds move) :
    orientationSpace.restrict (fillOrientation boundary base over) move = boundary.value move shown := by
  apply Orientation.ext (over move shown).symm
  funext probe
  have active := face.stable shown probe
  classical
  change filledLabel boundary base (move.thenDo probe) = (boundary.value move shown).label probe
  unfold filledLabel
  rw [dite_eq_left active]
  have actual := congrArg (fun value : Orientation 1 => value.label CubeSub.identity)
    (boundary.natural move probe shown active)
  change (boundary.value move shown).label (probe.thenDo CubeSub.identity) =
    (boundary.value (move.thenDo probe) active).label CubeSub.identity at actual
  rw [cube_right_identity] at actual
  exact actual.symm

end Fillers

/-- Each partial orientation extends for every stable face, including
    all the original CCHM faces. -/
noncomputable def chosenFillers (cof : Cofibrations) : CubeLifting.HasFillers forgetOrientation cof :=
  fun _face _allowed base boundary over => ⟨fillOrientation boundary base over,rfl,fill_agrees boundary base over⟩

def partitionLine : partitionSpace.At 1 :=
  ⟨fun a b => a 0 == b 0,⟨fun v => v 0,fun _ _ => rfl⟩⟩

theorem partitionLine_flip : partitionSpace.restrict partitionLine flip = partitionLine := by
  apply Subtype.ext
  funext a b
  change ((!a 0) == (!b 0)) = (a 0 == b 0)
  cases a 0 <;> cases b 0 <;> rfl

private theorem partitionLine_split : Split partitionLine CubeSub.identity := rfl

/-- The fixed line has lifts, but each lift exchanges its labels
    when the line is reversed. Hence the denominator has no section. -/
theorem no_section (sectionMap : Map partitionSpace orientationSpace)
    (over : ∀ {d} (base : partitionSpace.At d), forgetOrientation.apply (sectionMap.apply base) = base) : False := by
  let lift := sectionMap.apply partitionLine
  have fixed : orientationSpace.restrict lift flip = lift :=
    (sectionMap.natural partitionLine flip).trans (congrArg sectionMap.apply partitionLine_flip)
  have labelFixed := congrArg (fun value : Orientation 1 => value.label CubeSub.identity) fixed
  change lift.label (flip.thenDo CubeSub.identity) = lift.label CubeSub.identity at labelFixed
  rw [cube_right_identity] at labelFixed
  have split : Split lift.base CubeSub.identity := by
    change Split (forgetOrientation.apply (sectionMap.apply partitionLine)) CubeSub.identity
    rw [over]
    exact partitionLine_split
  have opposite := lift.opposite CubeSub.identity split
  change lift.label flip = !(lift.label CubeSub.identity) at opposite
  have contradictory := labelFixed.symm.trans opposite
  cases h : lift.label CubeSub.identity <;> simp [h] at contradictory

theorem no_uniformFillers : ¬ Nonempty (UniformFillers (over := forgetOrientation) Cofibrations.original) := by
  rintro ⟨uniform⟩
  exact no_section uniform.contractedFibres.centre uniform.contractedFibres.sectionAt

/-- Any strict refinement from a uniformly certified cover would
    compose its uniform centre with the refinement to split the map. -/
theorem no_uniformRefinement {T : Presheaf.{0}} {cover : Map T partitionSpace}
    (uniform : UniformFillers (over := cover) Cofibrations.original)
    (refine : Map T orientationSpace)
    (commutes : ∀ {d} (value : T.At d), forgetOrientation.apply (refine.apply value) = cover.apply value) : False :=
  no_section (uniform.contractedFibres.centre.thenMap refine) (fun base =>
    (commutes (uniform.contractedFibres.centre.apply base)).trans (uniform.contractedFibres.sectionAt base))

section FixedComponents

variable {A B C : Presheaf.{0}}

abbrev Fixed (A : Presheaf.{0}) :=
  {point : A.At 1 // A.restrict point flip = point}

def Fixed.map (arrow : Map A B) (point : Fixed A) : Fixed B :=
  ⟨arrow.apply point.val,(arrow.natural point.val flip).trans (congrArg arrow.apply point.property)⟩

/-- A path between reversal-fixed points must itself be fixed by the
    same reversal acting on the exterior dimension. -/
def FixedEdge (a b : Fixed A) : Prop :=
  ∃ line : A.At 2, A.restrict line flip.lift = line ∧
    A.restrict line (CubeSub.close false) = a.val ∧ A.restrict line (CubeSub.close true) = b.val

theorem FixedEdge.map (arrow : Map A B) {a b : Fixed A} (edge : FixedEdge a b) :
    FixedEdge (Fixed.map arrow a) (Fixed.map arrow b) := by
  obtain ⟨line,fixed,lower,upper⟩ := edge
  exact ⟨arrow.apply line,(arrow.natural line _).trans (congrArg arrow.apply fixed),
    (arrow.natural line _).trans (congrArg arrow.apply lower),
    (arrow.natural line _).trans (congrArg arrow.apply upper)⟩

abbrev FixedComponents (A : Presheaf.{0}) := Quot (@FixedEdge A)

def FixedComponents.map (arrow : Map A B) : FixedComponents A → FixedComponents B :=
  Quot.lift (fun point => Quot.mk _ (Fixed.map arrow point))
    (fun _ _ edge => Quot.sound (FixedEdge.map arrow edge))

theorem FixedComponents.map_identity : FixedComponents.map (Map.identityMap A) = id := by
  funext component
  induction component using Quot.ind
  rfl

theorem FixedComponents.map_comp (first : Map A B) (next : Map B C) :
    FixedComponents.map (first.thenMap next) = FixedComponents.map next ∘ FixedComponents.map first := by
  funext component
  induction component using Quot.ind
  rfl

/-- Uniform extensions invert the fixed-cube component map: the
    natural fibre contraction preserves the exterior reversal. -/
theorem FixedComponents.uniform_inverse {arrow : Map A B}
    (fill : UniformFillers (over := arrow) Cofibrations.original) :
    Function.LeftInverse (FixedComponents.map fill.contractedFibres.centre) (FixedComponents.map arrow) ∧
    Function.RightInverse (FixedComponents.map fill.contractedFibres.centre) (FixedComponents.map arrow) := by
  let contract := fill.contractedFibres
  constructor
  · intro component
    induction component using Quot.ind with
    | mk point =>
      apply Quot.sound
      exact ⟨contract.line point.val,
        (contract.natural point.val flip).trans (congrArg contract.line point.property),
        contract.lower point.val, contract.upper point.val⟩
  · intro component
    induction component using Quot.ind with
    | mk point =>
      exact congrArg (Quot.mk _) (Subtype.ext (contract.sectionAt point.val))

private def planeVertex (time outside : Bool) : Vertex 2 :=
  Fin.cases time (fun _ => outside)

private theorem close_reads (time outside : Bool) :
    pre (CubeSub.close time) (point outside) = planeVertex time outside := by
  funext n
  exact Fin.cases (by cases time <;> rfl) (fun _ => rfl) n

private theorem flip_reads (time outside : Bool) :
    pre flip.lift (planeVertex time outside) = planeVertex time (!outside) := by
  funext n
  exact Fin.cases rfl (fun _ => rfl) n

private def partitionRead (parameter : Partition 1) : Bool := parameter.val (point false) (point true)

private theorem path_reads_equal {a b : Fixed partitionSpace} (edge : FixedEdge a b) :
    partitionRead a.val = partitionRead b.val := by
  obtain ⟨line,fixed,lower,upper⟩ := edge
  obtain ⟨table,represents⟩ := line.property
  have relation := congrArg
    (fun (value : Partition 2) => value.val (planeVertex false false) (planeVertex true false)) fixed
  change line.val (pre flip.lift (planeVertex false false)) (pre flip.lift (planeVertex true false)) =
    line.val (planeVertex false false) (planeVertex true false) at relation
  simp only [flip_reads, Bool.not_false, represents] at relation
  rw [← lower, ← upper]
  change line.val (pre (CubeSub.close false) (point false)) (pre (CubeSub.close false) (point true)) =
    line.val (pre (CubeSub.close true) (point false)) (pre (CubeSub.close true) (point true))
  simp only [close_reads, represents]
  cases h00 : table (planeVertex false false) <;> cases h01 : table (planeVertex false true) <;>
    cases h10 : table (planeVertex true false) <;> cases h11 : table (planeVertex true true) <;> simp_all

def fixedPartitionRead : FixedComponents partitionSpace → Bool :=
  Quot.lift (fun point => partitionRead point.val) (fun _ _ edge => path_reads_equal edge)

private theorem fixed_read (cube : Fixed orientationSpace) : partitionRead cube.val.base = true := by
  cases read : partitionRead cube.val.base
  case true => rfl
  have isZero : Split cube.val.base CubeSub.identity := read
  have same := congrArg (fun orient : Orientation 1 => orient.label CubeSub.identity) cube.property
  change cube.val.label (flip.thenDo CubeSub.identity) = cube.val.label CubeSub.identity at same
  rw [cube_right_identity] at same
  have opposed := cube.val.opposite CubeSub.identity isZero
  change cube.val.label flip = !(cube.val.label CubeSub.identity) at opposed
  have contradictory := same.symm.trans opposed
  cases label : cube.val.label CubeSub.identity <;> simp [label] at contradictory

/-- The reversal-fixed split line gives an actual component not in
    the image of the denominator, even after permitting all fixed
    paths. This separates the two classes of denominators. -/
theorem fixedComponents_not_surjective :
    ¬ Function.Surjective (FixedComponents.map forgetOrientation) := by
  intro onto
  obtain ⟨inverse,exactRead⟩ := onto (Quot.mk _ ⟨partitionLine,partitionLine_flip⟩)
  induction inverse using Quot.ind with
  | mk point =>
    have reads := congrArg fixedPartitionRead exactRead
    change partitionRead point.val.base = false at reads
    exact Bool.noConfusion ((fixed_read point).symm.trans reads)

end FixedComponents

section ActualRoof

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)
open RoofFillerIndependence (BareRoof)
open BrownDenominators (UniformRoof)

private def singleSort : SortCategory.{0,0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

private def diagram (A : Presheaf.{0}) : Diagram.{0,0,0} singleSort where
  carrier _ := A
  arrow _ := Map.identityMap A
  identity _ := rfl
  compose _ _ _ := rfl

private def chain : DiagramChain DirectedStages.natural singleSort where
  stage _ := diagram partitionSpace
  advance _ := CoverModels.identity _
  identity _ := rfl
  compose _ _ _ := rfl

private def sortNames : Names Unit singleSort.Obj where
  lookup _ := some ()
  denotes _ _ := True
  exact _ sort := by cases sort; simp

private def emptyTable : Table Unit Unit Unit PEmpty Unit where
  names := ⟨fun _ _ => False,fun _ => none,fun _ _ => by simp⟩
  declare root := root.elim

private def emptyHeader : Table.Checked sortNames emptyTable := ⟨fun root => root.elim⟩

private def emptyBody : Body (J := singleSort) emptyTable where
  arguments operation := operation.1.elim
  IndexLaw _ _ := PEmpty
  index name := name.elim
  Identity := PEmpty
  identity := PEmpty.elim

private def emptyParts (part : PEmpty) : PrefixLimits.Prefix (C := chain) emptyHeader emptyBody :=
  part.elim

private theorem cover : PrefixLimits.Cover emptyHeader emptyBody emptyParts :=
  PrefixLimits.Cover.of_roots emptyHeader emptyBody (parts := emptyParts)
    (fun root => root.elim) (fun name => name.elim) (fun name => name.elim)

private def sortEq : DecidableEq singleSort.Obj := inferInstanceAs (DecidableEq Unit)

private noncomputable def emptyRows (A : Presheaf.{0}) :
    RawPrefixRecovery.Models.Rows (C := chain) emptyHeader.signature (diagram A) where
  Row _ := PEmpty
  input row _ := row.elim
  output row := row.elim

noncomputable def model (A : Presheaf.{0}) : Model cover sortEq :=
  ⟨diagram A,emptyRows A,⟨⟨fun {_} row => row.elim,fun {op} => op.1.elim,fun {_} row => row.elim⟩,by
    intro i d law
    cases law with
    | index name => exact name.elim
    | endpoint name _ => exact name.elim⟩⟩

noncomputable def strict {A B : Presheaf.{0}} (map : Map A B) :
    Strict cover (model A) (model B) :=
  ⟨⟨fun _ => map,fun _ _ => rfl⟩,⟨PEmpty.elim,fun row _ => row.elim,fun row => row.elim⟩⟩

/-- An actual full-model roof for the checked one-sort empty
    signature. Its left leg forgets the chosen orientations. -/
noncomputable def orientationRoof :
    BareRoof cover Cofibrations.original (model partitionSpace) (model orientationSpace) :=
  ⟨model orientationSpace,strict forgetOrientation,Strict.identity cover (model orientationSpace),
    ⟨fun sort => by cases sort; exact chosenFillers Cofibrations.original⟩⟩

/-- The comma category of the actual uniform roof inclusion over
    `orientationRoof` has no objects. In particular strict downward
    uniform refinements cannot provide a general comparison proof. -/
theorem no_uniformRoofRefinement
    (uniform : UniformRoof cover (model partitionSpace) (model orientationSpace)) :
    ¬ Nonempty (BareRoof.Arrow cover Cofibrations.original uniform.val orientationRoof) := by
  rintro ⟨move⟩
  obtain ⟨fill⟩ := uniform.property
  apply no_uniformRefinement (fill ()) (move.value.carrier.component ())
  intro d value
  exact congrArg (fun arrow : Strict cover uniform.val.apex (model partitionSpace) =>
    (arrow.carrier.component ()).apply value) move.left

private def smallTypes : SortCategory.{1,0} where
  Obj := Type
  Hom a b := a → b
  id _ := id
  thenDo first next := next ∘ first
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

/-- Evaluation in one sort followed by fixed-point components gives
    an actual functor of checked full models. -/
def fixedComponentsFunctor : RoofLocalization.Functor (RoofLocalization.strictCategory cover sortEq) smallTypes where
  obj model := FixedComponents (model.carrier.carrier ())
  map arrow := FixedComponents.map (arrow.carrier.component ())
  map_id _ := FixedComponents.map_identity
  map_comp first next := FixedComponents.map_comp (first.carrier.component ()) (next.carrier.component ())

theorem fixedComponentsFunctor_invertsUniform {a b : Model cover sortEq} (arrow : Strict cover a b)
    (fill : BrownDenominators.UniformLeg arrow.carrier Cofibrations.original) :
    Nonempty (RoofLocalization.Inverse (fixedComponentsFunctor.map arrow)) := by
  obtain ⟨left,right⟩ := FixedComponents.uniform_inverse (fill ())
  exact ⟨⟨FixedComponents.map (fill ()).contractedFibres.centre, funext left, funext right⟩⟩

/-- The full checked-model functor inverting every uniform left leg
    does not invert the chosen left leg of the exhibited roof. Thus
    the two classes do not have the same universal localization. -/
theorem fixedComponentsFunctor_separates :
    ¬ Nonempty (RoofLocalization.Inverse (fixedComponentsFunctor.map orientationRoof.left)) := by
  rintro ⟨inverse⟩
  apply fixedComponents_not_surjective
  intro desired
  exact ⟨inverse.inv desired, congrFun inverse.inv_forward desired⟩

end ActualRoof

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.UniformRoofObstruction
