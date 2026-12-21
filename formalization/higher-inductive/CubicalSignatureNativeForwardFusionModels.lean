import CubicalSignatureNativeSquareLiftDisplays
import CubicalSignatureNativeCodeLinePairedMatching
import CubicalSignatureNativePrefixExternalBindings

namespace NatCubical.Glue.Sections.SignatureNativeForwardFusionModels

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeUniverseMappingPaths (triples first last firstUniform leftPoint rightPoint paired)
open SignatureNativeDependentSortDisplays (sigmaIso)
open SignatureNativeForwardPathFusion (parameters squares sides source_reads target_reads compositeUniform pairedUniform)
open SignatureNativePrefixExternalBindings (reindexIso reindexIso_old reindexIso_external)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u
noncomputable section

private def thenIso {A B D : Presheaf.{u}} (a : Iso A B) (b : Iso B D) : Iso A D :=
  ⟨a.forward.thenMap b.forward, b.backward.thenMap a.backward,
    fun x => (congrArg a.backward.apply (b.backward_forward (a.forward.apply x))).trans (a.backward_forward x),
    fun x => (congrArg b.forward.apply (a.forward_backward (b.backward.apply x))).trans (b.forward_backward x)⟩

private def isoUniform {A B : Presheaf.{u}} (e : Iso A B) :
    UniformFillers (over := e.forward) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap _)
    { intoDomain := e.forward
      backDomain := e.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare := e.forward_backward
      domainCancel := e.backward_forward
      baseCancel _ := rfl } (UniformFillers.identity _ _)

private def forgottenParameter {A B : Context.{u}} (D : Fibrant.{u+1,u} B)
    (e : Iso A B) : Iso (D.family.projection.pullback e.forward) D.family.total where
  forward := D.family.projection.pullbackForget e.forward
  backward := ⟨fun x => ⟨(e.backward.apply x.1, x), (e.forward_backward x.1).symm⟩,
    fun x sub => Subtype.ext (Prod.ext (e.backward.natural x.1 sub) rfl)⟩
  backward_forward x := Subtype.ext (Prod.ext
    ((congrArg e.backward.apply x.property).trans (e.backward_forward x.val.1)) rfl)
  forward_backward _ := rfl

variable {K : Context.{u}} {X Y Z : Model K} (f : Arrow X Y) (g : Arrow Y Z)

private abbrev firstPath := triples f
private abbrev parameterModel := paired (firstPath f) Z

private abbrev liftZ := Z.family.reindexLift (firstPath f).family.projection

private def readParam : Map (parameterModel f (Z := Z)).family.total (parameters f (Z := Z)) where
  apply point := ⟨(leftPoint.apply point, rightPoint.apply point), rfl⟩
  natural point sub := Subtype.ext (Prod.ext (leftPoint.natural point sub) (rightPoint.natural point sub))

private def nameParam : Map (parameters f (Z := Z)) (parameterModel f (Z := Z)).family.total :=
  (liftMap (liftZ f (Z := Z)) ((Z.family.projection.pullbackProjection (firstPath f).family.projection))
    (Z.family.projection.pullbackForget (firstPath f).family.projection) (fun point => point.property)).thenMap
      (sigmaIso (firstPath f) (Z.reindex (firstPath f).family.projection)).forward

private theorem read_name_param_left {d : Nat} (p : (parameters f (Z := Z)).At d) :
    (leftPoint (source := firstPath f) (target := Z)).apply ((nameParam f).apply p) = p.val.1 :=
  (liftZ f (Z := Z)).lift_parameter p.val.1 p.val.2 p.property

private theorem read_name_param_right {d : Nat} (p : (parameters f (Z := Z)).At d) :
    (rightPoint (source := firstPath f) (target := Z)).apply ((nameParam f).apply p) = p.val.2 :=
  (liftZ f (Z := Z)).lift_value p.val.1 p.val.2 p.property

private abbrev pairEnds (side : Bool) : Model K := if side then Z else firstPath f

private def parameterChart : Iso (parameterModel f (Z := Z)).family.total (parameters f (Z := Z)) where
  forward := readParam f
  backward := nameParam f
  backward_forward point := SignatureNativeCodeLinePairedMatching.pair_ext (K := pairEnds f (Z := Z))
    (read_name_param_left f ((readParam f).apply point)) (read_name_param_right f ((readParam f).apply point))
  forward_backward point := Subtype.ext (Prod.ext (read_name_param_left f point) (read_name_param_right f point))

private abbrev displayed := SignatureNativeSquareLiftDisplays.model Z (sides f g)
private abbrev overParameter := (displayed f g).reindex (parameterChart f).forward

/-- The common square is an actual small fibrant family over the
    same fixed original profile, constructed from its two genuine
    displays and their existing Kan operations. -/
def model : Model K := (parameterModel f).sigma (overParameter f g)

def chart : Iso (model f g).family.total (squares f g) :=
  thenIso (sigmaIso (parameterModel f) (overParameter f g)).symm
    (thenIso (reindexIso (displayed f g) (parameterChart f).forward).symm
      (thenIso (forgottenParameter (displayed f g) (parameterChart f))
        (SignatureNativeSquareLiftDisplays.chart Z (sides f g))))

private theorem chart_profile {d : Nat} (x : (model f g).family.total.At d) :
    ((chart f g).forward.apply x).val.1.val.1.1 = x.1 := rfl

/-- Projection to the actual chosen mapping-path model of the
    composite. This is one originally marked refinement. -/
def composite : Arrow (model f g) (triples (f.thenFamily g)) :=
  ⟨(chart f g).forward.thenMap (SignatureNativeForwardPathFusion.composite f g), chart_profile f g⟩

theorem composite_marked : Marked (composite f g) :=
  ⟨(isoUniform (chart f g)).compose (compositeUniform f g)⟩

private abbrev chosenPair := SignatureNativeUniverseRoofs.pullbackModel (last f) (first g) (firstUniform g)

private def swap : Iso ((last f).value.pullback (first g).value)
    (SignatureNativeUniverseRoofs.literal (last f) (first g)) :=
  ⟨⟨fun x => ⟨(x.val.2, x.val.1), x.property.symm⟩, fun _ _ => rfl⟩,
    ⟨fun x => ⟨(x.val.2, x.val.1), x.property.symm⟩, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

private def namePair : Iso ((last f).value.pullback (first g).value) (chosenPair f g).family.total :=
  thenIso (swap f g)
    ⟨SignatureNativeUniverseRoofs.unpack (last f) (first g), SignatureNativeUniverseRoofs.pack (last f) (first g),
      SignatureNativeUniverseRoofs.pack_unpack (last f) (first g), SignatureNativeUniverseRoofs.unpack_pack (last f) (first g)⟩

/-- Projection to the literal chosen native pullback of the two
    original mappings paths. -/
def composed : Arrow (model f g) (chosenPair f g) :=
  ⟨(chart f g).forward.thenMap ((SignatureNativeForwardPathFusion.paired f g).thenMap (namePair f g).forward),
    chart_profile f g⟩

theorem composed_marked : Marked (composed f g) :=
  ⟨((isoUniform (chart f g)).compose (pairedUniform f g)).compose (isoUniform (namePair f g))⟩

private theorem pairedLeft {d : Nat} (x : ((last f).value.pullback (first g).value).At d) :
    (SignatureNativeUniverseRoofs.toLeft (last f) (first g) (firstUniform g)).value.apply
      ((namePair f g).forward.apply x) = x.val.2 :=
  congrArg (fun p => p.val.1) (SignatureNativeUniverseRoofs.pack_unpack (last f) (first g) ((swap f g).forward.apply x))

private theorem pairedRight {d : Nat} (x : ((last f).value.pullback (first g).value).At d) :
    (SignatureNativeUniverseRoofs.toRight (last f) (first g) (firstUniform g)).value.apply
      ((namePair f g).forward.apply x) = x.val.1 :=
  congrArg (fun p => p.val.2) (SignatureNativeUniverseRoofs.pack_unpack (last f) (first g) ((swap f g).forward.apply x))

/-- The two marked refinements have the identical old source leg in
    the actual native maps over the fixed profile. -/
theorem source :
    (composite f g).thenFamily (first (f.thenFamily g)) =
      ((composed f g).thenFamily (SignatureNativeUniverseRoofs.toLeft (last f) (first g) (firstUniform g))).thenFamily (first f) :=
  FamilyMap.equal_of_value_eq fun point => (source_reads f g ((chart f g).forward.apply point)).trans
    (congrArg (first f).value.apply (pairedLeft f g _)).symm

/-- The two marked refinements have the identical final leg. -/
theorem target :
    (composite f g).thenFamily (last (f.thenFamily g)) =
      ((composed f g).thenFamily (SignatureNativeUniverseRoofs.toRight (last f) (first g) (firstUniform g))).thenFamily (last g) :=
  FamilyMap.equal_of_value_eq fun point => (target_reads f g ((chart f g).forward.apply point)).trans
    (congrArg (last g).value.apply (pairedRight f g _)).symm

section Moving

open SignatureNativeForwardPathFusion (Move firstSquare secondSquare compositeSquare)
open SignatureNativeMappingPathBaseChange (mapped)

variable {X' Y' Z' : Model K} {f' : Arrow X' Y'} {g' : Arrow Y' Z'}
  (change : Move f g (f' := f') (g' := g'))

/-- Transport the actual whole fusion square between the small native
    models, always over the fixed common profile. -/
def move : Arrow (model f g) (model f' g') where
  value := (chart f g).forward.thenMap ((SignatureNativeForwardPathFusion.map f g change).thenMap (chart f' g').backward)
  over point :=
    let before := (chart f g).forward.apply point
    let after := (SignatureNativeForwardPathFusion.map f g change).apply before
    (chart_profile f' g' ((chart f' g').backward.apply after)).symm.trans
      ((congrArg (fun s : (squares f' g').At _ => s.val.1.val.1.1) ((chart f' g').forward_backward after)).trans
        (((mapped (firstSquare f g change)).over before.val.1.val.1).trans (chart_profile f g point)))

theorem move_reads {d : Nat} (point : (model f g).family.total.At d) :
    (chart f' g').forward.apply ((move f g change).value.apply point) =
      (SignatureNativeForwardPathFusion.map f g change).apply ((chart f g).forward.apply point) :=
  (chart f' g').forward_backward _

/-- The small native chart retains the original uniform marking of
    the moving square, with the exact chosen raw square operations. -/
theorem move_marked (first : Marked change.source) (middle : Marked change.middle) (last : Marked change.target) :
    Marked (move f g change) :=
  ⟨((isoUniform (chart f g)).compose (SignatureNativeForwardPathFusion.mapUniform f g change
    (Classical.choice first) (Classical.choice middle) (Classical.choice last))).compose
      (isoUniform (chart f' g').symm)⟩

private theorem chart_injective (d : Nat) : Function.Injective ((chart f g).forward.apply (d := d)) := by
  intro a b same
  exact ((chart f g).backward_forward a).symm.trans
    ((congrArg (chart f g).backward.apply same).trans ((chart f g).backward_forward b))

theorem move_id : move f g (Move.identity f g) = FamilyMap.identityFamily (model f g).family.projection := by
  apply FamilyMap.equal_of_value_eq
  intro d x
  apply chart_injective f g d
  exact (move_reads f g (Move.identity f g) x).trans
    (congrArg (fun m : Map (squares f g) (squares f g) => m.apply ((chart f g).forward.apply x))
      (SignatureNativeForwardPathFusion.map_identity f g))

variable {X'' Y'' Z'' : Model K} {f'' : Arrow X'' Y''} {g'' : Arrow Y'' Z''}
  (next : Move f' g' (f' := f'') (g' := g''))

theorem move_comp :
    move f g (Move.thenMove f g change next) = (move f g change).thenFamily (move f' g' next) := by
  apply FamilyMap.equal_of_value_eq
  intro d x
  apply chart_injective f'' g'' d
  let a := (move f g change).value.apply x
  have both := congrArg (fun m : Map (squares f g) (squares f'' g'') => m.apply ((chart f g).forward.apply x))
    (SignatureNativeForwardPathFusion.map_comp f g change next)
  exact (move_reads f g (Move.thenMove f g change next) x).trans
    (both.trans ((congrArg (SignatureNativeForwardPathFusion.map f' g' next).apply (move_reads f g change x)).symm.trans
      (move_reads f' g' next a).symm))

/-- Refining to the chosen composite mapping path commutes with the
    strict moving square on actual native arrows. -/
theorem composite_natural :
    (move f g change).thenFamily (composite f' g') =
      (composite f g).thenFamily (mapped (compositeSquare f g change)) :=
  FamilyMap.equal_of_value_eq fun point =>
    (congrArg (SignatureNativeForwardPathFusion.composite f' g').apply (move_reads f g change point)).trans
      (congrArg (fun map : Map (squares f g) (triples (f'.thenFamily g')).family.total =>
        map.apply ((chart f g).forward.apply point)) (SignatureNativeForwardPathFusion.composite_natural f g change))

/-- Refining to the two-path pullback commutes at both actual original
    projections, retaining each literal mapping path. -/
theorem composed_natural {d : Nat} (point : (model f g).family.total.At d) :
    (SignatureNativeUniverseRoofs.toLeft (last f') (first g') (firstUniform g')).value.apply
      ((composed f' g').value.apply ((move f g change).value.apply point)) =
      (mapped (firstSquare f g change)).value.apply
        ((SignatureNativeUniverseRoofs.toLeft (last f) (first g) (firstUniform g)).value.apply ((composed f g).value.apply point)) ∧
    (SignatureNativeUniverseRoofs.toRight (last f') (first g') (firstUniform g')).value.apply
      ((composed f' g').value.apply ((move f g change).value.apply point)) =
      (mapped (secondSquare f g change)).value.apply
        ((SignatureNativeUniverseRoofs.toRight (last f) (first g) (firstUniform g)).value.apply ((composed f g).value.apply point)) := by
  have next := SignatureNativeForwardPathFusion.paired_natural f g change ((chart f g).forward.apply point)
  exact ⟨(pairedLeft f' g' _).trans
      ((congrArg (fun z => ((SignatureNativeForwardPathFusion.paired f' g').apply z).val.2) (move_reads f g change point)).trans
        (next.2.trans (congrArg (mapped (firstSquare f g change)).value.apply (pairedLeft f g _)).symm)),
    (pairedRight f' g' _).trans
      ((congrArg (fun z => ((SignatureNativeForwardPathFusion.paired f' g').apply z).val.1) (move_reads f g change point)).trans
        (next.1.trans (congrArg (mapped (secondSquare f g change)).value.apply (pairedRight f g _)).symm))⟩

end Moving

end
end NatCubical.Glue.Sections.SignatureNativeForwardFusionModels
