import CubicalSignatureTableUniformRoofs
import CubicalSignatureAdaptiveReflectedEndpointRoofs

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ComponentRoofFactorization

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Inverse)
open BrownDenominators (UniformLeg UniformFillers)
open CoherentTableSeedComparison (TableMap componentFunctor discrete project space)
open TableUniformRoofs (TableCarrier tableMap uniformOfLabels)
open ReflectedEndpointRoofs (mixedPullback projectLeft projectRight mixedLift)
open CubicalMaps (Iso)

universe m u v

section Carriers

variable {A B C : Presheaf.{m}}

private def uniformInOriginalCoordinates (arrow : Map A B)
    (source : TableCarrier A) (target : TableCarrier B)
    (uniform : UniformFillers (over := tableMap arrow source target) Cofibrations.original) :
    UniformFillers (over := arrow) Cofibrations.original :=
  BrownDenominators.UniformFillers.retract {
    intoDomain := source.coordinates.forward
    backDomain := source.coordinates.backward
    intoBase := target.coordinates.forward
    backBase := target.coordinates.backward
    intoSquare value := congrArg (arrow.thenMap target.coordinates.forward).apply
      (source.coordinates.backward_forward value)
    backSquare value := (target.coordinates.backward_forward (arrow.apply (source.coordinates.backward.apply value))).symm
    domainCancel := source.coordinates.backward_forward
    baseCancel := target.coordinates.backward_forward } uniform

private theorem tableMap_comp (first : Map A B) (next : Map B C)
    (source : TableCarrier A) (middle : TableCarrier B) (target : TableCarrier C) :
    tableMap (first.thenMap next) source target =
      (tableMap first source middle).thenMap (tableMap next middle target) := by
  apply Map.equal_of_apply_eq
  intro d point
  change target.coordinates.forward.apply (next.apply (first.apply (source.coordinates.backward.apply point))) =
    target.coordinates.forward.apply (next.apply
      (middle.coordinates.backward.apply (middle.coordinates.forward.apply
        (first.apply (source.coordinates.backward.apply point)))))
  rw [middle.coordinates.backward_forward]

private noncomputable def projectedMapUniform {X Y : CoherentTableSeedComparison.Table.{m}}
    (map : TableMap X Y) (components : Inverse (componentFunctor.map map)) :
    UniformFillers (over := map.cubical.thenMap (project Y).cubical) Cofibrations.original :=
  uniformOfLabels (map.comp (project Y)) components
    (fun _ _ => ⟨Classical.choice X.present,rfl⟩) Cofibrations.original

/-- The right projection of the actual pullback inherits uniform
    lifts from the left map, by swapping the two coordinates. -/
def pullbackRightUniform {f : Map A C} {g : Map B C}
    (uniform : UniformFillers (over := f) Cofibrations.original) :
    UniformFillers
      (over := (⟨fun point => point.val.2,fun _ _ => rfl⟩ : Map (g.pullback f) B))
      Cofibrations.original :=
  let swap : BrownDenominators.UniformFillers.ArrowRetract
      (⟨fun point => point.val.2,fun _ _ => rfl⟩ : Map (g.pullback f) B) (f.pullbackProjection g) := {
    intoDomain := ⟨fun point => ⟨(point.val.2,point.val.1),point.property.symm⟩,fun _ _ => rfl⟩
    backDomain := ⟨fun point => ⟨(point.val.2,point.val.1),point.property.symm⟩,fun _ _ => rfl⟩
    intoBase := Map.identityMap B
    backBase := Map.identityMap B
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel _ := rfl
    baseCancel _ := rfl }
  BrownDenominators.UniformFillers.retract swap (uniform.pullback g)

end Carriers

section FullModels

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "Faces" => Cofibrations.original
set_option hygiene false in
local infixl:70 " ≫ₘ " => (ModelCat).thenDo

/-- The discrete components of the target must themselves be an
    actual full model of the written signature. The projection keeps
    its original strict row function. -/
structure ComponentProjection (target : Models) where
  coordinates : ∀ sort, TableCarrier (target.carrier.carrier sort)
  quotient : Models
  projection : (ModelCat).Hom target quotient
  discreteCoordinates : ∀ sort, Iso (quotient.carrier.carrier sort) (space (discrete (coordinates sort).data.Component))
  reads : ∀ sort, tableMap (projection.carrier.component sort) (coordinates sort)
    ⟨discrete (coordinates sort).data.Component, discreteCoordinates sort⟩ = (project (coordinates sort).data).cubical

namespace ComponentProjection

variable {source target : Models} (reflection : ComponentProjection covers target)

noncomputable def uniform : UniformLeg reflection.projection.carrier Faces :=
  fun sort => uniformInOriginalCoordinates (reflection.projection.carrier.component sort)
    (reflection.coordinates sort)
    ⟨discrete (reflection.coordinates sort).data.Component, reflection.discreteCoordinates sort⟩
    (by
      rw [reflection.reads sort]
      exact projectedMapUniform (TableMap.identity (reflection.coordinates sort).data) ⟨id,rfl,rfl⟩)

variable (arrow : (ModelCat).Hom source target)
  (sourceCoordinates : ∀ sort, TableCarrier (source.carrier.carrier sort))

/-- Reconstruct the component arrow from the actual cubical map in
    the chosen coordinates. -/
noncomputable def readArrow (sort : J.Obj) :=
  TableMap.decode (tableMap (arrow.carrier.component sort) (sourceCoordinates sort) (reflection.coordinates sort))

variable (bijective : ∀ sort, Inverse (componentFunctor.map (reflection.readArrow covers arrow sourceCoordinates sort)))

noncomputable def compositeUniform : UniformLeg (arrow ≫ₘ reflection.projection).carrier Faces := by
  intro sort
  let targetCoordinates : TableCarrier (reflection.quotient.carrier.carrier sort) :=
    ⟨discrete (reflection.coordinates sort).data.Component, reflection.discreteCoordinates sort⟩
  apply uniformInOriginalCoordinates _ (sourceCoordinates sort) targetCoordinates
  change UniformFillers (over := tableMap ((arrow.carrier.component sort).thenMap
    (reflection.projection.carrier.component sort)) (sourceCoordinates sort) targetCoordinates) Faces
  rw [tableMap_comp _ _ _ (reflection.coordinates sort), reflection.reads sort,
    ← TableMap.cubical_decode (tableMap (arrow.carrier.component sort) (sourceCoordinates sort) (reflection.coordinates sort))]
  exact projectedMapUniform (reflection.readArrow covers arrow sourceCoordinates sort) (bijective sort)

set_option hygiene false in
local notation "FullArrow" => arrow ≫ₘ reflection.projection

/-- The literal model pullback pairs actual rows over the discrete
    target. Its two projections preserve those rows and laws. -/
noncomputable def joint : Models := mixedPullback covers (FullArrow) reflection.projection

noncomputable def toSource : (ModelCat).Hom (reflection.joint covers arrow) source :=
  projectLeft covers (FullArrow) reflection.projection

noncomputable def toTarget : (ModelCat).Hom (reflection.joint covers arrow) target :=
  projectRight covers (FullArrow) reflection.projection

noncomputable def sourceUniform : UniformLeg (reflection.toSource covers arrow).carrier Faces :=
  fun sort => (reflection.uniform covers sort).pullback ((FullArrow).carrier.component sort)

noncomputable def targetUniform : UniformLeg (reflection.toTarget covers arrow).carrier Faces :=
  fun sort => pullbackRightUniform (reflection.compositeUniform covers arrow sourceCoordinates bijective sort)

/-- The graph section chooses the actual source row and its image
    under the supplied arrow. -/
noncomputable def graphSection : (ModelCat).Hom source (reflection.joint covers arrow) :=
  mixedLift covers (FullArrow) reflection.projection ((ModelCat).id source) arrow rfl

theorem section_toSource :
    reflection.graphSection covers arrow ≫ₘ reflection.toSource covers arrow = (ModelCat).id source := rfl

theorem section_toTarget :
    reflection.graphSection covers arrow ≫ₘ reflection.toTarget covers arrow = arrow := rfl

variable {E : SortCategory.{u,v}} (F : Functor (ModelCat) E)
  (inverts : ∀ {a b : Models} (map : (ModelCat).Hom a b),
    UniformLeg map.carrier Faces → Inverse (F.map map))

set_option hygiene false in
local infixl:65 " ≫ " => E.thenDo

/-- In any category inverting uniform legs, the honest graph
    factorization inverts the original map. The inverse is the left
    projection after the inverse right projection. -/
noncomputable def inverseIn : Inverse (F.map arrow) := by
  let left := reflection.toSource covers arrow
  let right := reflection.toTarget covers arrow
  let join := reflection.graphSection covers arrow
  let invLeft := inverts left (reflection.sourceUniform covers arrow)
  let invRight := inverts right (reflection.targetUniform covers arrow sourceCoordinates bijective)
  have unit : F.map join ≫ F.map left = E.id (F.obj source) :=
    (F.map_comp join left).symm.trans
      ((congrArg F.map (reflection.section_toSource covers arrow)).trans (F.map_id _))
  have opposite : F.map left ≫ F.map join = E.id (F.obj (reflection.joint covers arrow)) := by
    apply Inverse.cancel_right invLeft
    rw [E.assoc, unit, E.then_id, E.id_then]
  have factor : F.map join ≫ F.map right = F.map arrow :=
    (F.map_comp join right).symm.trans (congrArg F.map (reflection.section_toTarget covers arrow))
  refine ⟨invRight.inv ≫ F.map left, ?_, ?_⟩
  · calc
      F.map arrow ≫ (invRight.inv ≫ F.map left)
          = (F.map join ≫ F.map right) ≫ (invRight.inv ≫ F.map left) := by rw [factor]
      _ = F.map join ≫ (F.map right ≫ (invRight.inv ≫ F.map left)) := E.assoc _ _ _
      _ = F.map join ≫ ((F.map right ≫ invRight.inv) ≫ F.map left) :=
        congrArg (E.thenDo (F.map join)) (E.assoc _ _ _).symm
      _ = F.map join ≫ F.map left := by rw [invRight.forward_inv, E.id_then]
      _ = E.id (F.obj source) := unit
  · calc
      (invRight.inv ≫ F.map left) ≫ F.map arrow
          = (invRight.inv ≫ F.map left) ≫ (F.map join ≫ F.map right) := by rw [factor]
      _ = invRight.inv ≫ (F.map left ≫ (F.map join ≫ F.map right)) := E.assoc _ _ _
      _ = invRight.inv ≫ ((F.map left ≫ F.map join) ≫ F.map right) :=
        congrArg (E.thenDo invRight.inv) (E.assoc _ _ _).symm
      _ = invRight.inv ≫ F.map right := by rw [opposite, E.id_then]
      _ = E.id (F.obj target) := invRight.inv_forward

/-- The inverse roof keeps the same paired apex and reads its two
    literal row projections in reverse order. -/
noncomputable def inverseRoof : WholeRoof (sortEq := sortEq) covers Faces target.rows source.rows :=
  let joint := reflection.joint covers arrow
  let toSource := reflection.toSource covers arrow
  let toTarget := reflection.toTarget covers arrow
  let uniform := reflection.targetUniform covers arrow sourceCoordinates bijective
  ⟨⟨joint.carrier,toTarget.carrier,toSource.carrier,fun sort => (uniform sort).lifts⟩,
    ⟨joint.rows,joint.full,toTarget.rows,toSource.rows⟩⟩

set_option hygiene false in
local notation "Graph" => RoofLocalization.graph (sortEq := sortEq) covers Faces

noncomputable def graphInverse : Inverse ((Graph).map arrow) :=
  reflection.inverseIn covers arrow sourceCoordinates bijective (Graph)
    (fun map fill => RoofLocalization.graph_inverts covers Faces map (fun sort => (fill sort).lifts))

theorem exact_inverse_roof :
    (reflection.graphInverse covers arrow sourceCoordinates bijective).inv =
      Quot.mk _ (reflection.inverseRoof covers arrow sourceCoordinates bijective) :=
  (roofClass_eq_fraction covers (reflection.inverseRoof covers arrow sourceCoordinates bijective)).symm

end ComponentProjection

end FullModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ComponentRoofFactorization
