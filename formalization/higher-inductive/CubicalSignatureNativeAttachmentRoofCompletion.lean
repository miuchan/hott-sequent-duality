import CubicalSignatureNativeRelativeAttachmentCharts
import CubicalSignatureNativeRelativeCompletionMarkedFactor
import CubicalSignatureNativeContractedKanCompletion
import CubicalSignatureNativeAttachmentRoofPostcomparison
import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureNativeKanLeftFrobenius

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentRoofCompletion

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentCompletion (candidate raw unit displaySmall request)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeAttachmentCharts (Frame Display Move)
open SignatureNativeRelativeKanCompletion (free seedUnit)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativePrefixUniverseModels (matchingTarget matchingMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownMappingPathFibration (pullbackKan)
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open GuardedDerivedInitiality (Initial)
open SignatureCocycleNerveInitiality (Contraction constant)
open SignatureMarkedRoofTargetChange (post)
open SignatureNativeKanLeftLifting (Lifts comp nativeCompletion)
open SignatureNativeKanLeftFrobenius (of_iso)
open RoofNerves
open GuardedHomotopyZigzags (SimplicialZigzag)

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} {attached : Attachment arity}
  (source : Model attached) {old : P.models.Obj} (leg : P.models.Hom old source.old)

abbrev Match := (arity.change leg).pullback source.project

def index : Map (Match source leg) (arity.space old) := ⟨fun point => point.val.2, fun _ _ => rfl⟩

def retained : Map (Match source leg) source.total := ⟨fun point => point.val.1, fun _ _ => rfl⟩

private def swap : FamilyMap (index source leg) (source.project.pullbackProjection (arity.change leg)) (Map.identityMap _) where
  value := ⟨fun point => ⟨point.val.swap, point.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
  over _ := rfl

private def swapLift : (swap source leg).Lift where
  lift _ value _ := ⟨value.val.swap, value.property.symm⟩
  lift_parameter _ _ fits := fits
  lift_value _ _ _ := Subtype.ext rfl
  ext := by
    intro d first next _ same
    have matching := congrArg Subtype.val same
    exact Subtype.ext (Prod.ext (congrArg Prod.snd matching) (congrArg Prod.fst matching))

def indexKan : Kan Cofibrations.original (index source leg) :=
  (swapLift source leg).liftKan (pullbackKan source.project (arity.change leg) source.family.kan)

variable (small : ∀ X : P.models.Obj, Small.{u} (arity.space X))

include small in
theorem matchSmall : Small.{u} (Match source leg) :=
  fun d => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same)
    ((displayedSmall source.family.family (small source.old) d).product (small old d))

section Factor

variable (seed : Object (Match source leg))
  (name : Map (attached.total old) seed.total)
  (over : name.thenMap (seed.project.thenMap (index source leg)) = attached.project old)
  (reads : (name.thenMap seed.project).thenMap (retained source leg) = (attached.map leg).value.thenMap source.name.value)
  (size : Small.{u} seed.total)

def frame : Frame attached := ⟨old, Match source leg, index source leg, seed, name, over⟩

def display : Display (frame source leg seed name over) :=
  Display.ofSmall (frame := frame source leg seed name over) (indexKan source leg) (matchSmall source leg small) size

def project : Arrow (display source leg small seed name over size).native source where
  display := ⟨leg, ⟨(display source leg small seed name over size).chart.forward.thenMap
    ((free seed).carrier.project.thenMap (retained source leg)), fun point =>
      (show source.project.apply _ = (arity.change leg).apply _ from
        (((free seed).carrier.project.apply ((display source leg small seed name over size).chart.forward.apply point)).property).symm).trans
        (congrArg (arity.change leg).apply
          (congrArg (fun map => map.apply point) (display source leg small seed name over size).over))⟩⟩
  reads :=
    (congrArg (fun map => map.thenMap ((free seed).carrier.project.thenMap (retained source leg)))
      (display source leg small seed name over size).native_reads).trans
    ((congrArg (fun (map : Map seed.total (Match source leg)) => name.thenMap (map.thenMap (retained source leg)))
      (seedUnit seed).property).trans reads)

theorem project_matching : matchingMap (project source leg small seed name over reads size).display =
    (display source leg small seed name over size).chart.forward.thenMap (free seed).carrier.project := by
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext rfl
    (congrArg (fun map => map.apply point) (display source leg small seed name over size).over).symm)

theorem project_marked (marked : P.Marked leg) (uniform : UniformFillers (over := (free seed).carrier.project) Cofibrations.original) :
    Marked attached (project source leg small seed name over reads size) := by
  refine ⟨marked, ⟨UniformFillers.retract (larger := (free seed).carrier.project) ?_ uniform⟩⟩
  let chart := (display source leg small seed name over size).chart
  have exactMatching := project_matching source leg small seed name over reads size
  exact {
    intoDomain := chart.forward
    backDomain := chart.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun point => (congrArg (fun map => map.apply point) exactMatching).symm
    backSquare := fun point => (congrArg (fun map => map.apply (chart.backward.apply point)) exactMatching).trans
      (congrArg (free seed).carrier.project.apply (chart.forward_backward point))
    domainCancel := chart.backward_forward
    baseCancel := fun _ => rfl }

end Factor

section MatchingChange

variable {nextOld : P.models.Obj} (next : P.models.Hom nextOld source.old)
  (between : P.models.Hom old nextOld) (same : P.models.thenDo between next = leg)

def change : Map (Match source leg) (Match source next) where
  apply point := ⟨(point.val.1, (arity.change between).apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) (arity.change_comp between next)).symm.trans
      ((congrArg (fun map => (arity.change map).apply point.val.2) same).trans point.property)⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((arity.change between).natural point.val.2 sub))

theorem change_id (same : P.models.thenDo (P.models.id old) leg = leg) :
    change source leg leg (P.models.id old) same = Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    (congrArg (fun map => map.apply point.val.2) (arity.change_id old)))

theorem change_comp {finish : P.models.Obj} (last : P.models.Hom finish source.old)
    (after : P.models.Hom nextOld finish) (later : P.models.thenDo after last = next)
    (combined : P.models.thenDo (P.models.thenDo between after) last = leg) :
    change source leg last (P.models.thenDo between after) combined =
      (change source leg next between same).thenMap (change source next last after later) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    (congrArg (fun map => map.apply point.val.2) (arity.change_comp between after)))

end MatchingChange

section LeftComparison

variable {nextOld : P.models.Obj} (next : P.models.Hom nextOld source.old)
  (firstSeed : Object (Match source leg)) (firstName : Map (attached.total old) firstSeed.total)
  (firstOver : firstName.thenMap (firstSeed.project.thenMap (index source leg)) = attached.project old)
  (firstReads : (firstName.thenMap firstSeed.project).thenMap (retained source leg) = (attached.map leg).value.thenMap source.name.value)
  (firstSize : Small.{u} firstSeed.total)
  (nextSeed : Object (Match source next)) (nextName : Map (attached.total nextOld) nextSeed.total)
  (nextOver : nextName.thenMap (nextSeed.project.thenMap (index source next)) = attached.project nextOld)
  (nextReads : (nextName.thenMap nextSeed.project).thenMap (retained source next) = (attached.map next).value.thenMap source.name.value)
  (nextSize : Small.{u} nextSeed.total)
  (move : Move (frame source leg firstSeed firstName firstOver) (frame source next nextSeed nextName nextOver))

theorem preserves_left (oldAgrees : P.models.thenDo move.old next = leg)
    (agrees : move.relative.thenMap (retained source next) = retained source leg) :
    (move.native (display source leg small firstSeed firstName firstOver firstSize)
      (display source next small nextSeed nextName nextOver nextSize)).thenDo
    (project source next small nextSeed nextName nextOver nextReads nextSize) =
    project source leg small firstSeed firstName firstOver firstReads firstSize := by
  let first := display source leg small firstSeed firstName firstOver firstSize
  let last := display source next small nextSeed nextName nextOver nextSize
  apply Arrow.ext oldAgrees
  have charts := move.native_reads first last
  have matched : move.completedMap.value.thenMap (free nextSeed).carrier.project =
      (free firstSeed).carrier.project.thenMap move.relative := Map.equal_of_apply_eq move.completedMap.over
  exact (congrArg (fun map => map.thenMap ((free nextSeed).carrier.project.thenMap (retained source next))) charts).trans
    ((congrArg first.chart.forward.thenMap
      (congrArg (fun map => map.thenMap (retained source next)) matched)).trans
      (congrArg (fun map => first.chart.forward.thenMap ((free firstSeed).carrier.project.thenMap map)) agrees))

end LeftComparison

section Roof

variable (target : Model attached)

abbrev Roof := Cocycle (D := category attached) (Marked attached) source target

variable (roof : Roof source target)

private abbrev roofSeed : Object (Match source roof.left.old) := ⟨roof.apex.total, matchingMap roof.left.display⟩

private abbrev roofFrame := frame source roof.left.old (roofSeed source target roof) roof.apex.name.value
  (Map.equal_of_apply_eq roof.apex.name.over)

private abbrev roofDisplay := display source roof.left.old small (roofSeed source target roof) roof.apex.name.value
  (Map.equal_of_apply_eq roof.apex.name.over) (displaySmall small roof.apex)

def left : Arrow (roofDisplay source small target roof).native source :=
  project source roof.left.old small (roofSeed source target roof) roof.apex.name.value
    (Map.equal_of_apply_eq roof.apex.name.over) roof.left.reads (displaySmall small roof.apex)

theorem left_marked : Marked attached (left source small target roof) :=
  project_marked source roof.left.old small (roofSeed source target roof) roof.apex.name.value
    (Map.equal_of_apply_eq roof.apex.name.over) roof.left.reads (displaySmall small roof.apex) roof.cover.1
    (SignatureNativeContractedKanCompletion.uniform (roofSeed source target roof) (Classical.choice roof.cover.2).contractedFibres)

private def rightMove : Move (roofFrame source target roof) (Frame.ordinary target) where
  old := roof.right.old
  relative := (index source roof.left.old).thenMap (arity.change roof.right.old)
  profile := rfl
  seed := ⟨roof.right.value, roof.right.display.value.over⟩
  reads := roof.right.reads

private abbrev targetDisplay := Display.ordinary target small (displaySmall small target)

def right : Arrow (roofDisplay source small target roof).native (targetDisplay small target).native :=
  (rightMove source target roof).native (roofDisplay source small target roof) (targetDisplay small target)

def replacement : Cocycle (D := category attached) (Marked attached) source (targetDisplay small target).native :=
  ⟨(roofDisplay source small target roof).native, left source small target roof, right source small target roof, left_marked source small target roof⟩

section Refine

variable {first next : Roof source target}
  (edge : Cocycle.Refinement (D := category attached) (Marked attached) first next)

private theorem edge_old : P.models.thenDo edge.value.old next.left.old = first.left.old := congrArg Arrow.old edge.left

private def edgeMove : Move (roofFrame source target first) (roofFrame source target next) where
  old := edge.value.old
  relative := change source first.left.old next.left.old edge.value.old (edge_old source target edge)
  profile := rfl
  seed := ⟨edge.value.value, fun point => Subtype.ext (Prod.ext
    (congrArg (fun (map : Arrow first.apex source) => map.value.apply point) edge.left)
    (edge.value.display.value.over point))⟩
  reads := edge.value.reads

def refine : Cocycle.Refinement (D := category attached) (Marked attached)
    (replacement source small target first) (replacement source small target next) where
  value := (edgeMove source target edge).native (roofDisplay source small target first) (roofDisplay source small target next)
  left := preserves_left source first.left.old small next.left.old
    (roofSeed source target first) first.apex.name.value _ first.left.reads (displaySmall small first.apex)
    (roofSeed source target next) next.apex.name.value _ next.left.reads (displaySmall small next.apex)
    (edgeMove source target edge) (edge_old source target edge) rfl
  right := by
    change ((edgeMove source target edge).native (roofDisplay source small target first) (roofDisplay source small target next)).thenDo
      (right source small target next) = right source small target first
    unfold right
    rw [← Move.native_comp]
    apply Move.native_congr
    · exact congrArg Arrow.old edge.right
    · have route := congrArg (fun (map : Arrow first.apex target) => map.old) edge.right
      exact (congrArg (index source first.left.old).thenMap (arity.change_comp edge.value.old next.right.old)).symm.trans
        (congrArg (fun map => (index source first.left.old).thenMap (arity.change map)) route)
    · exact congrArg (fun (map : Arrow first.apex target) => map.value) edge.right

end Refine

def normalize : Functor (Cocycle.category (D := category attached) (Marked attached) source target)
    (Cocycle.category (D := category attached) (Marked attached) source (targetDisplay small target).native) where
  obj := replacement source small target
  map edge := refine source small target edge
  map_id roof := by
    apply Cocycle.Refinement.ext (D := category attached) (Marked attached)
    change (edgeMove source target (Cocycle.Refinement.identity (D := category attached) (Marked attached) roof)).native _ _ = Arrow.id _
    rw [← Move.native_id]
    apply Move.native_congr
    · rfl
    · exact change_id source roof.left.old (P.models.id_then roof.left.old)
    · rfl
  map_comp first next := by
    apply Cocycle.Refinement.ext (D := category attached) (Marked attached)
    change (edgeMove source target (Cocycle.Refinement.compose (D := category attached) (Marked attached) first next)).native _ _ =
      ((edgeMove source target first).native _ _).thenDo ((edgeMove source target next).native _ _)
    rw [← Move.native_comp]
    apply Move.native_congr
    · rfl
    · exact change_comp source _ _ _ (edge_old source target first) _ _ (edge_old source target next)
        (edge_old source target (Cocycle.Refinement.compose (D := category attached) (Marked attached) first next))
    · rfl

private def enter : Arrow roof.apex (roofDisplay source small target roof).native where
  display := ⟨P.models.id roof.apex.old, ⟨(roofDisplay source small target roof).into, fun point =>
    (congrArg (fun map => map.apply point) (roofDisplay source small target roof).into_over).trans
      (congrArg (fun map => map.apply (roof.apex.project.apply point)) (arity.change_id roof.apex.old)).symm⟩⟩
  reads := (congrArg (fun map => map.thenMap (roofDisplay source small target roof).native.name.value)
    (attached.map_id roof.apex.old)).symm

private theorem enter_left : (enter source small target roof).thenDo (left source small target roof) = roof.left :=
  Arrow.ext (P.models.id_then _) (Map.equal_of_apply_eq fun point =>
    (congrArg (fun (map : Map roof.apex.total (roofFrame source target roof).total) =>
      (retained source roof.left.old).apply ((free (roofSeed source target roof)).carrier.project.apply (map.apply point)))
      (roofDisplay source small target roof).into_reads).trans
      (congrArg (fun (map : Map roof.apex.total (Match source roof.left.old)) => (retained source roof.left.old).apply (map.apply point))
        (seedUnit (roofSeed source target roof)).property))

private theorem enter_right : (enter source small target roof).thenDo (right source small target roof) = roof.right.thenDo (unit small target) :=
  Arrow.ext ((P.models.id_then _).trans (P.models.then_id _).symm)
    ((rightMove source target roof).native_into (roofDisplay source small target roof) (targetDisplay small target))

def originalToReplacement : Transformation
    (post (C := category attached) (Marked attached) source (unit small target)) (normalize source small target) where
  component roof := ⟨enter source small target roof, enter_left source small target roof, enter_right source small target roof⟩
  natural {first next} edge := by
    apply Cocycle.Refinement.ext (D := category attached) (Marked attached)
    exact Arrow.ext ((P.models.then_id _).trans (P.models.id_then _).symm)
      ((edgeMove source target edge).native_into (roofDisplay source small target first) (roofDisplay source small target next)).symm

end Roof

section Center

variable (earlier : Initial (D := P.models) source.old)
  (rawSize : Small.{u} (attached.total source.old)) (leftLifts : Lifts source.name.value)

private abbrev ident := P.models.id source.old

private def identityMatching : Iso source.total (Match source (ident source)) where
  forward := matchingMap (Arrow.id source).display
  backward := retained source (ident source)
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext rfl
    (point.property.symm.trans (congrArg (fun map => map.apply point.val.2) (arity.change_id source.old))))

private def centerSeed : Object (Match source (ident source)) :=
  ⟨attached.total source.old, source.name.value.thenMap (identityMatching source).forward⟩

private theorem centerOver : (centerSeed source).project.thenMap (index source (ident source)) = attached.project source.old :=
  Map.equal_of_apply_eq source.name.over

private theorem centerReads : (centerSeed source).project.thenMap (retained source (ident source)) =
    (attached.map (ident source)).value.thenMap source.name.value :=
  (congrArg (fun map => map.thenMap source.name.value) (attached.map_id source.old)).symm

private abbrev centerFrame := frame source (ident source) (centerSeed source) (Map.identityMap _) (centerOver source)

private abbrev centerDisplay := display source (ident source) small (centerSeed source) (Map.identityMap _) (centerOver source) rawSize

def centerLeft : Arrow (centerDisplay source small rawSize).native source :=
  project source (ident source) small (centerSeed source) (Map.identityMap _) (centerOver source) (centerReads source) rawSize

include leftLifts in
theorem centerLeft_marked : Marked attached (centerLeft source small rawSize) :=
  project_marked source (ident source) small (centerSeed source) (Map.identityMap _) (centerOver source) (centerReads source) rawSize
    (P.identityMarked source.old) (SignatureNativeRelativeCompletionMarkedFactor.completedUniform (centerSeed source)
      (comp leftLifts (of_iso (identityMatching source))))

variable (target : Model attached)

private def centerRight : Move (centerFrame source) (Frame.ordinary target) where
  old := earlier.arrow target.old
  relative := (index source (ident source)).thenMap (arity.change (earlier.arrow target.old))
  profile := rfl
  seed := ⟨(request (Y := target) (earlier.arrow target.old)).value, fun point =>
    ((request (Y := target) (earlier.arrow target.old)).over point).trans
      (congrArg (arity.change (earlier.arrow target.old)).apply (source.name.over point)).symm⟩
  reads := rfl

def center : Cocycle (D := category attached) (Marked attached) source (targetDisplay small target).native :=
  ⟨(centerDisplay source small rawSize).native, centerLeft source small rawSize,
    (centerRight source earlier target).native (centerDisplay source small rawSize) (targetDisplay small target),
    centerLeft_marked source small rawSize leftLifts⟩

variable (roof : Roof source target)

private theorem center_leg : P.models.thenDo (earlier.arrow roof.apex.old) roof.left.old = ident source :=
  (earlier.unique source.old _).trans (earlier.unique source.old _).symm

private def centerMove : Move (centerFrame source) (roofFrame source target roof) where
  old := earlier.arrow roof.apex.old
  relative := change source (ident source) roof.left.old (earlier.arrow roof.apex.old) (center_leg source earlier target roof)
  profile := rfl
  seed := ⟨(attached.map (earlier.arrow roof.apex.old)).value.thenMap roof.apex.name.value, fun point => by
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (fun map => map.apply ((attached.map (earlier.arrow roof.apex.old)).value.apply point)) roof.left.reads).trans
        ((congrArg (fun map => source.name.value.apply (map.apply point)) (attached.map_comp (earlier.arrow roof.apex.old) roof.left.old)).symm.trans
          ((congrArg (fun route => source.name.value.apply ((attached.map route).value.apply point)) (center_leg source earlier target roof)).trans
            (congrArg (fun map => source.name.value.apply (map.apply point)) (attached.map_id source.old))))
    · exact (roof.apex.name.over ((attached.map (earlier.arrow roof.apex.old)).value.apply point)).trans
        (((attached.map (earlier.arrow roof.apex.old)).over point).trans
          (congrArg (arity.change (earlier.arrow roof.apex.old)).apply (source.name.over point)).symm)⟩
  reads := rfl

def fromCenter : Cocycle.Refinement (D := category attached) (Marked attached)
    (center source small earlier rawSize leftLifts target) (replacement source small target roof) where
  value := (centerMove source earlier target roof).native (centerDisplay source small rawSize) (roofDisplay source small target roof)
  left := preserves_left source (ident source) small roof.left.old
    (centerSeed source) (Map.identityMap _) (centerOver source) (centerReads source) rawSize
    (roofSeed source target roof) roof.apex.name.value _ roof.left.reads (displaySmall small roof.apex)
    (centerMove source earlier target roof) (center_leg source earlier target roof) rfl
  right := by
    change ((centerMove source earlier target roof).native (centerDisplay source small rawSize) (roofDisplay source small target roof)).thenDo
      (right source small target roof) = (centerRight source earlier target).native (centerDisplay source small rawSize) (targetDisplay small target)
    unfold right
    rw [← Move.native_comp]
    apply Move.native_congr
    · exact earlier.unique target.old _
    · exact (congrArg (index source (ident source)).thenMap (arity.change_comp (earlier.arrow roof.apex.old) roof.right.old)).symm.trans
        (congrArg (fun map => (index source (ident source)).thenMap (arity.change map)) (earlier.unique target.old _))
    · exact (congrArg (attached.map (earlier.arrow roof.apex.old)).value.thenMap roof.right.reads).trans
        ((congrArg (fun map => map.thenMap target.name.value) (attached.map_comp (earlier.arrow roof.apex.old) roof.right.old)).symm.trans
          (congrArg (fun map => (attached.map map).value.thenMap target.name.value) (earlier.unique target.old _)))

def centerToReplacement : Transformation
    (constant (Cocycle.category (D := category attached) (Marked attached) source target)
      (Cocycle.category (D := category attached) (Marked attached) source (targetDisplay small target).native)
      (center source small earlier rawSize leftLifts target))
    (normalize source small target) where
  component roof := fromCenter source small earlier rawSize leftLifts target roof
  natural {first next} edge := by
    apply Cocycle.Refinement.ext (D := category attached) (Marked attached)
    let before := centerMove source earlier target first
    let after := centerMove source earlier target next
    let step := edgeMove source target edge
    let original := centerDisplay source small rawSize
    let nextDisplay := roofDisplay source small target next
    have route : P.models.thenDo (earlier.arrow first.apex.old) edge.value.old = earlier.arrow next.apex.old := earlier.unique next.apex.old _
    change (Arrow.id original.native).thenDo (after.native original nextDisplay) =
      (before.native original (roofDisplay source small target first)).thenDo (step.native (roofDisplay source small target first) nextDisplay)
    rw [show (Arrow.id original.native).thenDo (after.native original nextDisplay) = after.native original nextDisplay from (category attached).id_then _]
    rw [← Move.native_comp]
    apply Move.native_congr
    · exact route.symm
    · let firstLeg := center_leg source earlier target first
      let nextLeg := center_leg source earlier target next
      let edgeLeg := edge_old source target edge
      have combined : P.models.thenDo (P.models.thenDo (earlier.arrow first.apex.old) edge.value.old) next.left.old = ident source :=
        (congrArg (fun move => P.models.thenDo move next.left.old) route).trans nextLeg
      have exactChange : change source (ident source) next.left.old (P.models.thenDo (earlier.arrow first.apex.old) edge.value.old) combined =
          change source (ident source) next.left.old (earlier.arrow next.apex.old) nextLeg :=
        Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
          (congrArg (fun move => (arity.change move).apply point.val.2) route))
      exact exactChange.symm.trans (change_comp source (ident source) first.left.old (earlier.arrow first.apex.old) firstLeg
        next.left.old edge.value.old edgeLeg combined)
    · exact ((congrArg (attached.map (earlier.arrow first.apex.old)).value.thenMap edge.value.reads).trans
        ((congrArg (fun map => map.thenMap next.apex.name.value) (attached.map_comp (earlier.arrow first.apex.old) edge.value.old)).symm.trans
          (congrArg (fun map => (attached.map map).value.thenMap next.apex.name.value) route))).symm

/-- The full original marked roof nerve contracts for arbitrary native
    targets when the source's original attachment is left lifting and
    the reached old model is strictly initial. The normalization uses
    relative completion over each literal left matching parameter. -/
def contract : Contraction (Cocycle.category (D := category attached) (Marked attached) source target) := by
  let moved := SignatureNativeAttachmentRoofPostcomparison.completionUnit attached source small target
  let point := center source small earlier rawSize leftLifts target
  let original := Cocycle.category (D := category attached) (Marked attached) source target
  let reached := Cocycle.category (D := category attached) (Marked attached) source (targetDisplay small target).native
  have comparison : SimplicialZigzag (post (C := category attached) (Marked attached) source (unit small target))
      (constant original reached point) :=
    .trans (.step (Nerve.transformationHomotopy (originalToReplacement source small target)))
      (.reverse (.step (Nerve.transformationHomotopy (centerToReplacement source small earlier rawSize leftLifts target))))
  have constantMap : (constant original reached point).comp moved.back = constant original original (moved.back.obj point) := by
    apply Functor.ext (first := (constant original reached point).comp moved.back)
      (next := constant original original (moved.back.obj point)) rfl
    apply heq_of_eq
    funext _ _ _
    exact moved.back.map_id point
  exact ⟨moved.back.obj point, .trans (.reverse moved.before) (constantMap ▸ comparison.whiskerAfter moved.back)⟩

/-- The actual completed attachment has the required lifting property
    on its original entire constructor name, including signed faces. -/
def contractCandidate {before : P.models.Obj} (initial : Initial (D := P.models) before)
    (size : Small.{u} (attached.total before)) (final : Model attached) :=
  contract (candidate small size) small initial size
    (nativeCompletion (raw attached before).carrier (small before) size) final

end Center

section EarlierRoofs

/-- The raw name over the actual matching object for an earlier left leg.
    Both the name in the source model and the original arity are retained. -/
def matchingSeed : Object (Match source leg) where
  total := attached.total old
  project := ⟨fun point =>
    ⟨(((attached.map leg).value.thenMap source.name.value).apply point, (attached.project old).apply point),
      ((source.name.over ((attached.map leg).value.apply point)).trans ((attached.map leg).over point)).symm⟩,
    fun point sub => Subtype.ext (Prod.ext
      (((attached.map leg).value.thenMap source.name.value).natural point sub) ((attached.project old).natural point sub))⟩

private abbrev matchingFrame := frame source leg (matchingSeed source leg) (Map.identityMap _) rfl
private abbrev matchingDisplay (size : Small.{u} (attached.total old)) :=
  display source leg small (matchingSeed source leg) (Map.identityMap _) rfl size

private def forgetAttachment : Functor (category attached) P.models where
  obj X := X.old
  map f := f.old
  map_id _ := rfl
  map_comp _ _ := rfl

variable (target : Model attached)

abbrev EarlierRoof := Cocycle (D := P.models) P.Marked source.old target.old

/-- The projection keeps the original earlier left leg and its mark. -/
def forgetRoofs : Functor (Cocycle.category (D := category attached) (Marked attached) source target)
    (Cocycle.category (D := P.models) P.Marked source.old target.old) :=
  SignatureGraphRoofPostcomparison.render (forgetAttachment (attached := attached)) (Marked attached)
    P.Marked (fun _ evidence => evidence.1) source target

variable (rawSize : ∀ X : P.models.Obj, Small.{u} (attached.total X))
  (matchingUniform : ∀ {X : P.models.Obj} (map : P.models.Hom X source.old), P.Marked map →
    UniformFillers (over := (free (matchingSeed source map)).carrier.project) Cofibrations.original)

private abbrev liftedDisplay (oldRoof : EarlierRoof source target) :=
  matchingDisplay source oldRoof.left small (rawSize oldRoof.apex)

private def liftedLeft (oldRoof : EarlierRoof source target) :=
  project source oldRoof.left small (matchingSeed source oldRoof.left) (Map.identityMap _) rfl rfl (rawSize oldRoof.apex)

include matchingUniform in
private theorem liftedLeft_marked (oldRoof : EarlierRoof source target) :
    Marked attached (liftedLeft source small target rawSize oldRoof) :=
  project_marked source oldRoof.left small (matchingSeed source oldRoof.left) (Map.identityMap _) rfl rfl
    (rawSize oldRoof.apex) oldRoof.cover
    (matchingUniform oldRoof.left oldRoof.cover)

private def liftedRightMove (oldRoof : EarlierRoof source target) :
    Move (matchingFrame source oldRoof.left) (Frame.ordinary target) where
  old := oldRoof.right
  relative := (index source oldRoof.left).thenMap (arity.change oldRoof.right)
  profile := rfl
  seed := ⟨(request (Y := target) oldRoof.right).value,
    fun point => (request (Y := target) oldRoof.right).over point⟩
  reads := rfl

private def liftedRoof (oldRoof : EarlierRoof source target) :
    Cocycle (D := category attached) (Marked attached) source (targetDisplay small target).native :=
  ⟨(liftedDisplay source small target rawSize oldRoof).native, liftedLeft source small target rawSize oldRoof,
    (liftedRightMove source target oldRoof).native (liftedDisplay source small target rawSize oldRoof) (targetDisplay small target),
    liftedLeft_marked source small target rawSize matchingUniform oldRoof⟩

private def liftedMove {first next : EarlierRoof source target} (move : Cocycle.Refinement P.Marked first next) :
    Move (matchingFrame source first.left) (matchingFrame source next.left) where
  old := move.value
  relative := change source first.left next.left move.value move.left
  profile := rfl
  seed := ⟨(attached.map move.value).value, fun point => by
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (fun map => source.name.value.apply (map.apply point))
        (attached.map_comp move.value next.left)).symm.trans
        (congrArg (fun map => source.name.value.apply ((attached.map map).value.apply point)) move.left)
    · exact (attached.map move.value).over point⟩
  reads := rfl

private def liftedRefinement {first next : EarlierRoof source target} (move : Cocycle.Refinement P.Marked first next) :
    Cocycle.Refinement (D := category attached) (Marked attached) (liftedRoof source small target rawSize matchingUniform first)
      (liftedRoof source small target rawSize matchingUniform next) where
  value := (liftedMove source target move).native
    (liftedDisplay source small target rawSize first) (liftedDisplay source small target rawSize next)
  left := preserves_left source first.left small next.left
    (matchingSeed source first.left) (Map.identityMap _) rfl rfl (rawSize first.apex)
    (matchingSeed source next.left) (Map.identityMap _) rfl rfl (rawSize next.apex)
    (liftedMove source target move) move.left rfl
  right := by
    change ((liftedMove source target move).native _ _).thenDo
      ((liftedRightMove source target next).native _ _) = (liftedRightMove source target first).native _ _
    rw [← Move.native_comp]
    apply Move.native_congr
    · exact move.right
    · have comp := arity.change_comp move.value next.right
      exact (congrArg (index source first.left).thenMap comp).symm.trans
        (congrArg (fun f => (index source first.left).thenMap (arity.change f)) move.right)
    · exact (congrArg (fun f => f.thenMap target.name.value) (attached.map_comp move.value next.right)).symm.trans
        (congrArg (fun f => (attached.map f).value.thenMap target.name.value) move.right)

/-- Lift earlier roofs into the completed target via the literal
    matching objects of their original marked left legs. -/
def liftEarlierRoofs : Functor (Cocycle.category (D := P.models) P.Marked source.old target.old)
    (Cocycle.category (D := category attached) (Marked attached) source (targetDisplay small target).native) where
  obj := liftedRoof source small target rawSize matchingUniform
  map edge := liftedRefinement source small target rawSize matchingUniform edge
  map_id roof := by
    apply Cocycle.Refinement.ext (D := category attached) (Marked attached)
    change (liftedMove source target (Cocycle.Refinement.identity P.Marked roof)).native _ _ = Arrow.id _
    rw [← Move.native_id]
    apply Move.native_congr
    · rfl
    · exact change_id source roof.left (P.models.id_then roof.left)
    · exact attached.map_id roof.apex
  map_comp first next := by
    apply Cocycle.Refinement.ext (D := category attached) (Marked attached)
    change (liftedMove source target (Cocycle.Refinement.compose P.Marked first next)).native _ _ =
      ((liftedMove source target first).native _ _).thenDo ((liftedMove source target next).native _ _)
    rw [← Move.native_comp]
    apply Move.native_congr
    · rfl
    · exact change_comp source _ _ _ first.left _ _ next.left (Cocycle.Refinement.compose P.Marked first next).left
    · exact attached.map_comp first.value next.value

private def fromEarlierMove (roof : Roof source target) :
    Move (matchingFrame source roof.left.old) (roofFrame source target roof) where
  old := P.models.id roof.apex.old
  relative := Map.identityMap _
  profile := (congrArg (index source roof.left.old).thenMap (arity.change_id roof.apex.old)).symm
  seed := ⟨roof.apex.name.value, fun point => by
    apply Subtype.ext
    exact Prod.ext (congrArg (fun f => f.apply point) roof.left.reads) (roof.apex.name.over point)⟩
  reads := (congrArg (fun f => f.thenMap roof.apex.name.value) (attached.map_id roof.apex.old)).symm

/-- The earlier lift of a native roof refines its relative normalization
    by the native roof's entire named constructor. -/
def liftedToNormalization : Transformation
    ((forgetRoofs source target).comp (liftEarlierRoofs source small target rawSize matchingUniform))
    (normalize source small target) where
  component roof := by
    let oldRoof := (forgetRoofs source target).obj roof
    let moved := fromEarlierMove source target roof
    refine ⟨moved.native (liftedDisplay source small target rawSize oldRoof) (roofDisplay source small target roof), ?_, ?_⟩
    · exact preserves_left source roof.left.old small roof.left.old
        (matchingSeed source roof.left.old) (Map.identityMap _) rfl rfl (rawSize roof.apex.old)
        (roofSeed source target roof) roof.apex.name.value _ roof.left.reads (displaySmall small roof.apex)
        moved (P.models.id_then _) rfl
    · change (moved.native _ _).thenDo ((rightMove source target roof).native _ _) =
        (liftedRightMove source target oldRoof).native _ _
      rw [← Move.native_comp]
      exact Move.native_congr _ _ _ (P.models.id_then _) rfl roof.right.reads
  natural {first next} edge := by
    apply Cocycle.Refinement.ext (D := category attached) (Marked attached)
    let oldEdge := (forgetRoofs source target).map edge
    change ((liftedMove source target oldEdge).native _ _).thenDo ((fromEarlierMove source target next).native _ _) =
      ((fromEarlierMove source target first).native _ _).thenDo ((edgeMove source target edge).native _ _)
    rw [← Move.native_comp, ← Move.native_comp]
    exact Move.native_congr _ _ _ ((P.models.then_id _).trans (P.models.id_then _).symm) rfl edge.value.reads.symm

/-- Forgetting the new attachment exhibits its actual roof nerve as a
    simplicial homotopy retract of the earlier roof nerve. -/
structure EarlierRoofRetraction where
  restore : Functor (Cocycle.category (D := P.models) P.Marked source.old target.old)
    (Cocycle.category (D := category attached) (Marked attached) source target)
  retraction : SimplicialZigzag ((forgetRoofs source target).comp restore)
    (Nerve.identity (Cocycle.category (D := category attached) (Marked attached) source target))

def retractToEarlierOfUniform : EarlierRoofRetraction source target := by
  let moved := SignatureNativeAttachmentRoofPostcomparison.completionUnit attached source small target
  let lift := liftEarlierRoofs source small target rawSize matchingUniform
  let toLift := SimplicialZigzag.trans (.step (Nerve.transformationHomotopy (originalToReplacement source small target)))
    (.reverse (.step (Nerve.transformationHomotopy (liftedToNormalization source small target rawSize matchingUniform))))
  exact ⟨lift.comp moved.back, .trans (.reverse (toLift.whiskerAfter moved.back)) moved.before⟩

variable (matchingLifts : ∀ {X : P.models.Obj} (map : P.models.Hom X source.old),
  P.Marked map → Lifts (matchingSeed source map).project)

def retractToEarlier : EarlierRoofRetraction source target :=
  retractToEarlierOfUniform source small target rawSize (fun map mark =>
    SignatureNativeRelativeCompletionMarkedFactor.completedUniform (matchingSeed source map) (matchingLifts map mark))

/-- A contraction of the actual earlier roof nerve gives an all-degree
    contraction for this target under the original native marks. -/
def contractFromEarlier (earlier : Contraction (Cocycle.category (D := P.models) P.Marked source.old target.old)) :
    Contraction (Cocycle.category (D := category attached) (Marked attached) source target) :=
  let comparison := retractToEarlier source small target rawSize matchingLifts
  earlier.retractAlong (forgetRoofs source target) comparison.restore comparison.retraction

end EarlierRoofs

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentRoofCompletion
