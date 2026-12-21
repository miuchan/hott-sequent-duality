import CubicalSignatureNativeRelabelClock
import CubicalSignatureNativeDependentPathSquares

namespace NatCubical.Glue.Sections.SignatureNativeMovingRelabelClock

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow category)
open SignatureNativePrefixPaths (Name)
open SignatureNativeDependentPathNames (ext_at)
open SignatureNativeDependentPathSquares (map map_left map_trajectory mapIndex_left mapIndex_trajectory)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open DependentProduct (matchingArgument)

universe u
noncomputable section
set_option maxHeartbeats 1500000

/-- Read a native strict arrow as a family map over its own varying
    index, using the actual source and target display projections. -/
def relative {B : Context.{u}} {X Y : Model B} (arrow : Arrow X Y) :
    FamilyMap X.projection.value Y.projection.value arrow.index.value :=
  ⟨arrow.total.value, fun point => (arrow.commutes_at point).symm⟩

section SourceFactor

variable {B : Context.{u}} {X U Y : Model B} {f : Arrow X Y} {g : Arrow U Y}
  (source : Arrow X U) (factor : f = source.thenMap g)
  (cartesian : (relative source).Lift)

private abbrev newPath := SignatureNativePrefixPaths.native B f
private abbrev oldPath := SignatureNativePrefixPaths.native B g
private abbrev sourceSquare := ((category B).then_id f).trans factor

/-- The strict comparison of the actual paths along an identity target
    keeps the entire index and total target trajectories. -/
def compare : Arrow (newPath (f := f)).apex (oldPath (g := g)).apex :=
  map source (Arrow.id Y) (sourceSquare source factor)

theorem compare_indexLine :
    (compare source factor).index.value.thenMap (oldPath (g := g)).indexLine =
      (newPath (f := f)).indexLine :=
  mapIndex_trajectory source (Arrow.id Y) (sourceSquare source factor)

theorem compare_totalLine :
    (compare source factor).total.value.thenMap (oldPath (g := g)).totalLine =
      (newPath (f := f)).totalLine :=
  map_trajectory source (Arrow.id Y) (sourceSquare source factor)

private abbrev freshIndex := (newPath (f := f)).apex.index.family.total
private abbrev oldTotal := (oldPath (g := g)).apex.total.family.total
private abbrev oldProjection := (oldPath (g := g)).apex.projection.value
private abbrev change := (compare source factor).index.value
private abbrev Request := (oldProjection (g := g)).pullback (change source factor)
private abbrev parameter := (oldProjection (g := g)).pullbackProjection (change source factor)
private abbrev member := (oldProjection (g := g)).pullbackForget (change source factor)
private abbrev sourceIndex := (parameter source factor).thenMap (newPath (f := f)).left.index.value
private abbrev oldCap := (member source factor).thenMap (oldPath (g := g)).left.total.value
private abbrev line := (member source factor).thenMap (oldPath (g := g)).totalLine

private theorem cap_fits {d : Nat} (point : (Request source factor).At d) :
    U.projection.value.apply ((oldCap source factor).apply point) =
      source.index.value.apply ((sourceIndex source factor).apply point) :=
  (((oldPath (g := g)).left.commutes_at point.val.2).symm.trans
    ((congrArg (oldPath (g := g)).left.index.value.apply point.property).trans
      (congrArg (fun comparison => comparison.value.apply point.val.1)
        (mapIndex_left source (Arrow.id Y) (sourceSquare source factor)))))

private def cap : Map (Request source factor) X.total.family.total :=
  liftMap cartesian (sourceIndex source factor) (oldCap source factor) (cap_fits source factor)

private theorem cap_parameter :
    (cap source factor cartesian).thenMap X.projection.value = sourceIndex source factor :=
  Map.equal_of_apply_eq fun point => cartesian.lift_parameter _ _ (cap_fits source factor point)

private theorem cap_value : (cap source factor cartesian).thenMap source.total.value = oldCap source factor :=
  Map.equal_of_apply_eq fun point => cartesian.lift_value _ _ (cap_fits source factor point)

private theorem cap_endpoint :
    (line source factor).thenMap (endpoint Y.total.family.total false) = (cap source factor cartesian).thenMap f.total.value :=
  (congrArg (member source factor).thenMap (oldPath (g := g)).total_lower).trans
    ((congrArg (fun map : Map (Request source factor) U.total.family.total => map.thenMap g.total.value)
      (cap_value source factor cartesian).symm).trans
      (congrArg (fun arrow : Arrow X Y => (cap source factor cartesian).thenMap arrow.total.value) factor.symm))

private theorem line_index :
    (line source factor).thenMap (applyPaths Y.projection.value) =
      (parameter source factor).thenMap (newPath (f := f)).indexLine := by
  apply Map.equal_of_apply_eq
  intro d point
  refine (congrArg (fun map => map.apply point.val.2) (oldPath (g := g)).projects).trans ?_
  exact (congrArg (oldPath (g := g)).indexLine.apply point.property).trans
    (congrArg (fun map => map.apply point.val.1) (compare_indexLine source factor))

private def named : Name f (newPath (f := f)).left (newPath (f := f)).indexLine (Request source factor) where
  index := parameter source factor
  value := cap source factor cartesian
  line := line source factor
  over := cap_parameter source factor cartesian
  starts := cap_endpoint source factor cartesian
  projects := line_index source factor

private abbrev put := (newPath (f := f)).read (named source factor cartesian)

private theorem put_parameter {d : Nat} (point : (Request source factor).At d) :
    (newPath (f := f)).apex.projection.value.apply ((put source factor cartesian).apply point) = point.val.1 :=
  congrArg (fun map => map.apply point) ((newPath (f := f)).read_index (named source factor cartesian))

private theorem put_value {d : Nat} (point : (Request source factor).At d) :
    (compare source factor).total.value.apply ((put source factor cartesian).apply point) = point.val.2 := by
  apply ext_at g
  · exact (((compare source factor).commutes_at ((put source factor cartesian).apply point)).symm).trans
      ((congrArg (change source factor).apply (put_parameter source factor cartesian point)).trans point.property.symm)
  · refine (congrArg (fun (value : Arrow (newPath (f := f)).apex U) =>
      value.total.value.apply ((put source factor cartesian).apply point))
        (map_left source (Arrow.id Y) (sourceSquare source factor))).trans ?_
    exact (congrArg source.total.value.apply (congrArg (fun map => map.apply point)
      ((newPath (f := f)).read_left (named source factor cartesian)))).trans
      (congrArg (fun map => map.apply point) (cap_value source factor cartesian))
  · exact (congrArg (fun map => map.apply ((put source factor cartesian).apply point)) (compare_totalLine source factor)).trans
      (congrArg (fun map => map.apply point) ((newPath (f := f)).read_line (named source factor cartesian)))

/-- Cartesian source comparison in a strict factorization remains
    Cartesian on the actual native mapping paths. The new cap is
    uniquely lifted, while the old complete target trajectory is kept. -/
def compareLift : (relative (compare source factor)).Lift where
  lift index old fits := (put source factor cartesian).apply ⟨(index, old), fits⟩
  lift_parameter index old fits := put_parameter source factor cartesian ⟨(index, old), fits⟩
  lift_value index old fits := put_value source factor cartesian ⟨(index, old), fits⟩
  ext {_ first next} indices pathsEqual := by
    apply ext_at f indices
    · apply cartesian.ext
      · exact (((newPath (f := f)).left.commutes_at first).symm.trans
          (congrArg (newPath (f := f)).left.index.value.apply indices)).trans ((newPath (f := f)).left.commutes_at next)
      · let read := congrArg (fun (move : Arrow (newPath (f := f)).apex U) => move.total.value)
          (map_left source (Arrow.id Y) (sourceSquare source factor))
        exact (congrArg (fun move => move.apply first) read).symm.trans
          ((congrArg (oldPath (g := g)).left.total.value.apply pathsEqual).trans (congrArg (fun move => move.apply next) read))
    · exact (congrArg (fun map => map.apply first) (compare_totalLine source factor)).symm.trans
        ((congrArg (oldPath (g := g)).totalLine.apply pathsEqual).trans
          (congrArg (fun map => map.apply next) (compare_totalLine source factor)))

end SourceFactor

section ClockTransfer

open SignatureIdentityCompiler (Context)
open SignatureNativePiClockComparison (evaluate evaluate_pre clocked lowerDrop lowerDropLift argumentClock clockLower)
open SignatureNativePiClockReindex (cartesianFourth)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineGeometry (cylinderMap)

variable {A D T : Context.{u}} {X : Fibrant.{u+1,u} A} {U : Fibrant.{u+1,u} D} {Y : Fibrant.{u+1,u} T}
  {change : Map A D} (comparison : FamilyMap X.family.projection U.family.projection change)

private theorem clockFits {d : Nat} (point : (clocked X).family.total.At d) :
    U.family.projection.apply (comparison.value.apply ((lowerDrop X).value.apply point)) =
      ((cylinderMap change).apply point.1).1 :=
  comparison.over ((lowerDrop X).value.apply point)

private def clockComparison : FamilyMap (clocked X).family.projection (clocked U).family.projection (cylinderMap change) where
  value := liftMap (lowerDropLift U) ((clocked X).family.projection.thenMap (cylinderMap change))
    ((lowerDrop X).value.thenMap comparison.value) (clockFits comparison)
  over point := (lowerDropLift U).lift_parameter _ _ (clockFits comparison point)

private theorem clockComparison_cap :
    (clockComparison comparison).value.thenMap (lowerDrop U).value = (lowerDrop X).value.thenMap comparison.value :=
  Map.equal_of_apply_eq fun point => (lowerDropLift U).lift_value _ _ (clockFits comparison point)

private def clockComparisonLift (cartesian : comparison.Lift) : (clockComparison comparison).Lift :=
  cartesianFourth (lowerDrop X) comparison (lowerDrop U) (clockComparison comparison)
    (Map.equal_of_apply_eq fun _ => rfl) (clockComparison_cap comparison).symm
    (lowerDropLift X) cartesian (lowerDropLift U)

private theorem clockComparison_coordinates :
    (clockComparison comparison).value.thenMap (argumentClock U) = (argumentClock X).thenMap (cylinderMap comparison.value) :=
  Map.equal_of_apply_eq fun point => Prod.ext (congrArg (fun map => map.apply point) (clockComparison_cap comparison))
    (congrArg (fun named : (Cylinder D).At _ => named.2) ((clockComparison comparison).over point))

variable (newIndex : Map A (paths T)) (oldIndex : Map D (paths T))
  (newLine : Map X.family.total (paths Y.family.total)) (oldLine : Map U.family.total (paths Y.family.total))
  (newProjects : newLine.thenMap (applyPaths Y.family.projection) = X.family.projection.thenMap newIndex)
  (oldProjects : oldLine.thenMap (applyPaths Y.family.projection) = U.family.projection.thenMap oldIndex)
  (sameIndex : change.thenMap oldIndex = newIndex) (sameLine : comparison.value.thenMap oldLine = newLine)

private abbrev newClock := clockLower newIndex newLine newProjects
private abbrev oldClock := clockLower oldIndex oldLine oldProjects
private abbrev NewRequest := Y.family.projection.pullback (evaluate newIndex)
private abbrev OldRequest := Y.family.projection.pullback (evaluate oldIndex)

include sameIndex in
private theorem base_evaluate : (cylinderMap change).thenMap (evaluate oldIndex) = evaluate newIndex :=
  (evaluate_pre change oldIndex).symm.trans (congrArg evaluate sameIndex)

private def compareRequests : Map (NewRequest (Y := Y) newIndex) (OldRequest (Y := Y) oldIndex) where
  apply point := ⟨((cylinderMap change).apply point.val.1, point.val.2), point.property.trans
    (congrArg (fun map => map.apply point.val.1) (base_evaluate newIndex oldIndex sameIndex)).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((cylinderMap change).natural point.val.1 sub) rfl)

include sameLine in
private theorem clock_values :
    (clockComparison comparison).value.thenMap (oldClock oldIndex oldLine oldProjects).value =
      (newClock newIndex newLine newProjects).value :=
  (congrArg (fun map => map.thenMap (evaluate oldLine)) (clockComparison_coordinates comparison)).trans
    (congrArg (argumentClock X).thenMap
      ((evaluate_pre comparison.value oldLine).symm.trans (congrArg evaluate sameLine)))

private def clockMatchingComparison :
    FamilyMap (matchingArgument (newClock newIndex newLine newProjects))
      (matchingArgument (oldClock oldIndex oldLine oldProjects)) (compareRequests (Y := Y) newIndex oldIndex sameIndex) where
  value := (clockComparison comparison).value
  over point := Subtype.ext (Prod.ext ((clockComparison comparison).over point)
    (congrArg (fun map => map.apply point) (clock_values comparison newIndex oldIndex newLine oldLine newProjects oldProjects sameLine)))

private abbrev clockCapFit {d : Nat} {request : (NewRequest (Y := Y) newIndex).At d}
    {old : (clocked U).family.total.At d}
    (fit : (matchingArgument (oldClock oldIndex oldLine oldProjects)).apply old =
      (compareRequests (Y := Y) newIndex oldIndex sameIndex).apply request) :
    (clocked U).family.projection.apply old = (cylinderMap change).apply request.val.1 :=
  congrArg (fun measured : (OldRequest (Y := Y) oldIndex).At d => measured.val.1) fit

/-- A Cartesian comparison of argument families preserving both whole
    trajectories exhibits the actual clock matching as a pullback. -/
def clockMatchingLift (cartesian : comparison.Lift) :
    (clockMatchingComparison comparison newIndex oldIndex newLine oldLine newProjects oldProjects sameIndex sameLine).Lift where
  lift request old fit :=
    (clockComparisonLift comparison cartesian).lift request.val.1 old (clockCapFit newIndex oldIndex oldLine oldProjects sameIndex fit)
  lift_parameter request old fit := by
    let lift := clockComparisonLift comparison cartesian
    let fits := clockCapFit newIndex oldIndex oldLine oldProjects sameIndex fit
    let chosen := lift.lift request.val.1 old fits
    refine Subtype.ext (Prod.ext (lift.lift_parameter request.val.1 old fits) ?_)
    exact (congrArg (fun map => map.apply chosen)
      (clock_values comparison newIndex oldIndex newLine oldLine newProjects oldProjects sameLine)).symm.trans
        ((congrArg (oldClock oldIndex oldLine oldProjects).value.apply (lift.lift_value request.val.1 old fits)).trans
          (congrArg (fun measured => measured.val.2) fit))
  lift_value request old fit :=
    (clockComparisonLift comparison cartesian).lift_value request.val.1 old (clockCapFit newIndex oldIndex oldLine oldProjects sameIndex fit)
  ext params images :=
    (clockComparisonLift comparison cartesian).ext (congrArg (fun point => point.val.1) params) images

private def pullbackUniform {A D Q R : Context.{u}} {newProjection : Map A Q} {oldProjection : Map D R} {change : Map Q R}
    (comparison : FamilyMap newProjection oldProjection change) (cartesian : comparison.Lift) (cof : Cofibrations)
    (uniform : UniformFillers (over := oldProjection) cof) : UniformFillers (over := newProjection) cof := by
  let into : Map A (oldProjection.pullback change) :=
    ⟨fun point => ⟨(newProjection.apply point, comparison.value.apply point), comparison.over point⟩,
      fun point sub => Subtype.ext (Prod.ext (newProjection.natural point sub) (comparison.value.natural point sub))⟩
  let back := liftMap cartesian (oldProjection.pullbackProjection change) (oldProjection.pullbackForget change)
    (fun point => point.property)
  exact UniformFillers.retract (larger := oldProjection.pullbackProjection change) {
    intoDomain := into
    backDomain := back
    intoBase := Map.identityMap Q
    backBase := Map.identityMap Q
    intoSquare _ := rfl
    backSquare point := cartesian.lift_parameter point.val.1 point.val.2 point.property
    domainCancel point := cartesian.ext (cartesian.lift_parameter _ _ (comparison.over point))
      (cartesian.lift_value _ _ (comparison.over point))
    baseCancel _ := rfl } (uniform.pullback change)

/-- A relative Cartesian comparison retaining the actual whole index
    and member lines pulls back native clock matching fills. -/
def clockUniformOfCartesian (cartesian : comparison.Lift) (cof : Cofibrations)
    (uniform : UniformFillers (over := matchingArgument (oldClock oldIndex oldLine oldProjects)) cof) :
    UniformFillers (over := matchingArgument (newClock newIndex newLine newProjects)) cof :=
  pullbackUniform (clockMatchingComparison comparison newIndex oldIndex newLine oldLine newProjects oldProjects sameIndex sameLine)
    (clockMatchingLift comparison newIndex oldIndex newLine oldLine newProjects oldProjects sameIndex sameLine cartesian) cof uniform

end ClockTransfer

section NativeTransfer

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePiClockReindex (originalClock)

private def isoFamily {A D K : Context.{u}} (source : Map A K) (target : Map D K) (chart : Iso A D)
    (over : chart.forward.thenMap target = source) : FamilyMap source target (Map.identityMap K) :=
  ⟨chart.forward, fun point => congrArg (fun map => map.apply point) over⟩

private def isoFamilyLift {A D K : Context.{u}} (source : Map A K) (target : Map D K) (chart : Iso A D)
    (over : chart.forward.thenMap target = source) : (isoFamily source target chart over).Lift where
  lift _ point _ := chart.backward.apply point
  lift_parameter _ point fits :=
    (congrArg (fun map => map.apply (chart.backward.apply point)) over).symm.trans
      ((congrArg target.apply (chart.forward_backward point)).trans fits)
  lift_value _ point _ := chart.forward_backward point
  ext {_ first next} _ reads :=
    (chart.backward_forward first).symm.trans ((congrArg chart.backward.apply reads).trans (chart.backward_forward next))

variable {B : Context.{u}} {X U Y : Model B} {f : Arrow X Y} {g : Arrow U Y}
  (source : Arrow X U) (factor : f = source.thenMap g)

private abbrev prefixModel := Prefix.native B
private abbrev presentation := native (prefixModel (B := B)).paths
private abbrev freshFamily := (presentation (B := B)).family (newPath (f := f)).apex
private abbrev oldFamily := (presentation (B := B)).family (oldPath (g := g)).apex
private abbrev readFresh := (presentation (B := B)).read (newPath (f := f)).apex
private abbrev readOld := (presentation (B := B)).read (oldPath (g := g)).apex

private abbrev freshName := isoFamily (freshFamily (f := f)).family.projection (newPath (f := f)).apex.projection.value
  (readFresh (f := f)) ((presentation (B := B)).over (newPath (f := f)).apex)
private abbrev oldName := isoFamily (oldPath (g := g)).apex.projection.value (oldFamily (g := g)).family.projection
  (readOld (g := g)).symm ((presentation (B := B)).backward_over (oldPath (g := g)).apex)

/-- The Cartesian path comparison in the original small decoded displays. -/
def decodedCompare :
    FamilyMap (freshFamily (f := f)).family.projection (oldFamily (g := g)).family.projection (change source factor) :=
  (freshName.thenFamily (relative (compare source factor))).thenFamily oldName

private def decodedCompareLift (cartesian : (relative source).Lift) : (decodedCompare source factor).Lift :=
  ((isoFamilyLift _ _ (readFresh (f := f)) ((presentation (B := B)).over (newPath (f := f)).apex)).thenLift
    (compareLift source factor cartesian)).thenLift
      (isoFamilyLift _ _ (readOld (g := g)).symm ((presentation (B := B)).backward_over (oldPath (g := g)).apex))

private theorem conjugate_trajectory {A D OldA OldD T Target : Context.{u}}
    (source : Iso A OldA) (target : Iso D OldD)
    (map : Map OldA OldD)
    (before : Map OldA (paths T)) (after : Map OldD (paths T))
    (read : Map (paths T) (paths Target)) (keeps : map.thenMap after = before) :
    ((source.forward.thenMap map).thenMap target.backward).thenMap
      ((target.forward.thenMap after).thenMap read) = (source.forward.thenMap before).thenMap read :=
  Map.equal_of_apply_eq fun point =>
    congrArg read.apply ((congrArg after.apply (target.forward_backward (map.apply (source.forward.apply point)))).trans
      (congrArg (fun line => line.apply (source.forward.apply point)) keeps))

private theorem decodedCompare_trajectory :
    (decodedCompare source factor).value.thenMap ((presentation (B := B)).motions.value g) =
      (presentation (B := B)).motions.value f :=
  conjugate_trajectory (readFresh (f := f)) (readOld (g := g)) (compare source factor).total.value
    (newPath (f := f)).totalLine (oldPath (g := g)).totalLine
    (applyPaths ((presentation (B := B)).read Y).backward) (compare_totalLine source factor)

/-- Exact native factorization: an argument family pulled back on the
    source side inherits the full relative clock matching fills from
    the later arrow, without a splitting hypothesis on the index map. -/
def uniformOfSourceFactor (cartesian : (relative source).Lift) (cof : Cofibrations)
    (old : UniformFillers (over := matchingArgument (originalClock (presentation (B := B)).endpoint
      (presentation (B := B)).motions g)) cof) :
    UniformFillers (over := matchingArgument (originalClock (presentation (B := B)).endpoint
      (presentation (B := B)).motions f)) cof :=
  clockUniformOfCartesian (decodedCompare source factor) (newPath (f := f)).indexLine (oldPath (g := g)).indexLine
    ((presentation (B := B)).motions.value f) ((presentation (B := B)).motions.value g)
    ((presentation (B := B)).motions.projects f) ((presentation (B := B)).motions.projects g)
    (compare_indexLine source factor) (decodedCompare_trajectory source factor)
    (decodedCompareLift source factor cartesian) cof old

end NativeTransfer

section LabelRelabelling

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSortDisplays (sigmaIso)
open SignatureNativeVertexExtentFilling (family)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePiClockReindex (originalClock)

variable {B : Context.{0}} {I J : Fibrant.{1,0} B}
  (move : FamilyMap I.family.projection J.family.projection (Map.identityMap B)) (L : Type)

private abbrev labelModel (I : Fibrant.{1,0} B) (Label : Type) := SignatureNativeRelabelClock.model I Label
private abbrev chart (I : Fibrant.{1,0} B) (Label : Type) := sigmaIso I (family I.family.total Label)

private def movedTable : Map (family I.family.total L).family.total (family J.family.total L).family.total :=
  ⟨fun point => ⟨move.value.apply point.1, point.2⟩, fun point sub => Sigma.ext (move.value.natural point.1 sub) HEq.rfl⟩

/-- Change the native index by the actual supplied arrow while keeping
    every source vertex label. -/
def changeIndex : Arrow (labelModel I L) (labelModel J L) where
  index := move
  total := ⟨((chart I L).backward.thenMap (movedTable move L)).thenMap (chart J L).forward,
    fun point => move.over ((chart I L).backward.apply point).1⟩
  commutes := FamilyMap.equal_of_value_eq fun _ => rfl

private theorem changeIndex_read {d : Nat} (point : (labelModel I L).total.family.total.At d) :
    (chart J L).backward.apply ((changeIndex move L).total.value.apply point) =
      (movedTable move L).apply ((chart I L).backward.apply point) :=
  (chart J L).backward_forward _

/-- Moving along an arbitrary index substitution is Cartesian for the
    independent vertex label display. The index arrow need not split. -/
def changeIndexLift : (relative (changeIndex move L)).Lift where
  lift index member _ := (chart I L).forward.apply ⟨index, ((chart J L).backward.apply member).2⟩
  lift_parameter _ _ _ := rfl
  lift_value {d} index member fits := by
    let named : (family I.family.total L).family.total.At d :=
      ⟨index, ((chart J L).backward.apply member).2⟩
    have read : (movedTable move L).apply named = (chart J L).backward.apply member :=
      Sigma.ext fits.symm HEq.rfl
    exact (congrArg (chart J L).forward.apply
      ((congrArg (movedTable move L).apply ((chart I L).backward_forward named)).trans read)).trans
        ((chart J L).forward_backward member)
  ext {_ first next} indices images := by
    have labels : ((chart I L).backward.apply first).2 = ((chart I L).backward.apply next).2 := by
      have reads := (changeIndex_read move L first).symm.trans
        ((congrArg (chart J L).backward.apply images).trans (changeIndex_read move L next))
      exact congrArg (fun value => value.2) reads
    exact ((chart I L).forward_backward first).symm.trans
      ((congrArg (chart I L).forward.apply (Sigma.ext indices (heq_of_eq labels))).trans
        ((chart I L).forward_backward next))

variable {L} {M : Type} (relabel : L → M)

/-- First change the actual index, then relabel the transported member
    table. This strict native arrow has the originally supplied index. -/
def arrow : Arrow (labelModel I L) (labelModel J M) :=
  (changeIndex move L).thenMap (SignatureNativeRelabelClock.arrow J relabel)

theorem arrow_index : (arrow move relabel).index = move :=
  FamilyMap.equal_of_value_eq fun _ => rfl

private abbrev nativeDisplay := native (Prefix.native B).paths

/-- Actual matching at every generalized clock for a split relabelling
    over any strict native index arrow. It is a pullback of the known
    uniform matching over the target index, along the whole path square. -/
def clockUniform (sectionValue : M → L) (reads : ∀ label, relabel (sectionValue label) = label)
    (cof : Cofibrations) :
    UniformFillers (over := matchingArgument (originalClock (nativeDisplay (B := B)).endpoint
      (nativeDisplay (B := B)).motions (arrow move relabel))) cof :=
  uniformOfSourceFactor (f := arrow move relabel) (g := SignatureNativeRelabelClock.arrow J relabel)
    (changeIndex move L) rfl (changeIndexLift move L) cof
    (SignatureNativeRelabelClock.clockUniform J relabel sectionValue reads cof)

end LabelRelabelling

end
end NatCubical.Glue.Sections.SignatureNativeMovingRelabelClock
