import CubicalSignatureBrownWellFoundedMatching
import CubicalSignatureAdaptiveReflectedEndpointRoofs
import CubicalPresheafFilling

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths

open BoundSides (CubeSub)
open BrownDenominators
open Signature LedgerIteration ConstructorCharts ScheduledTarget

universe m

section Carriers

def paths (A : Presheaf.{m}) : Presheaf.{m} where
  At d := A.At (d+1)
  restrict value sub := A.restrict value sub.lift
  identity value := by rw [cube_lift_identity, A.identity]
  compose value first next := by rw [A.compose, CubeSub.lift_compose]
  congruent value _ _ same := A.congruent value same.lift

def applyPaths {A B : Presheaf.{m}} (over : Map A B) : Map (paths A) (paths B) where
  apply := over.apply
  natural value sub := over.natural value sub.lift

def endpoint (A : Presheaf.{m}) (side : Bool) : Map (paths A) A where
  apply value := A.restrict value (CubeSub.close side)
  natural value sub := Box.end_restrict value sub side

def constant (A : Presheaf.{m}) : Map A (paths A) where
  apply value := A.restrict value CubeSub.weaken
  natural value sub := restrict_weaken_lift A value sub

theorem constant_endpoint (A : Presheaf.{m}) (side : Bool) :
    (constant A).thenMap (endpoint A side) = Map.identityMap A :=
  Map.equal_of_apply_eq fun {_} value => restrict_weaken_close A value side

variable {A B : Presheaf.{m}} (over : Map A B)

/-- The literal relative lower endpoint remembers an entire base
path together with its specified lift at the lower end. -/
def relativeLower : Map (paths A) ((endpoint B false).pullback over) where
  apply value := ⟨((endpoint A false).apply value,(applyPaths over).apply value),
    over.natural value (CubeSub.close false)⟩
  natural value sub := Subtype.ext (Prod.ext ((endpoint A false).natural value sub) ((applyPaths over).natural value sub))

private def partialWall {d : Nat} {extent : Extent d} (boundary : Partial (paths A) extent) : Wall A extent :=
  ⟨boundary.value, boundary.natural, boundary.congruent⟩

private def liftingBox {d : Nat} {extent : Extent d}
    (base : ((endpoint B false).pullback over).At d)
    (boundary : Partial (paths A) extent) (onBase : CubeLifting.OnCube (relativeLower over) base boundary) :
    Box over d where
  parameter := base.val.2
  extent := extent
  cap := base.val.1
  side := partialWall boundary
  capAt := base.property.symm
  sideAt sub visible := congrArg (fun q => q.val.2) (onBase sub visible)
  lower sub visible := congrArg (fun q => q.val.1) (onBase sub visible)

private theorem liftingBox_pull {d e : Nat} {extent : Extent d}
    (base : ((endpoint B false).pullback over).At d)
    (boundary : Partial (paths A) extent) (onBase : CubeLifting.OnCube (relativeLower over) base boundary)
    (sub : CubeSub d e)
    (restricted : CubeLifting.OnCube (relativeLower over)
      (((endpoint B false).pullback over).restrict base sub) (boundary.pull sub)) :
    (liftingBox over base boundary onBase).pull sub =
      liftingBox over (((endpoint B false).pullback over).restrict base sub) (boundary.pull sub) restricted :=
  Box.ext_components rfl rfl rfl fun _ _ _ => rfl

/-- A Kan operation extends an entire path with its lower value fixed.
The extension respects all signed substitutions, as it is a whole
line filler for the exact same relative CCHM box. -/
def relativeLowerUniform (kan : Kan Cofibrations.original over) :
    UniformFillers (over := relativeLower over) Cofibrations.original where
  lifts extent allowed base boundary onBase := by
    let box := liftingBox over base boundary onBase
    let filling := kan.cchmFilling
    refine ⟨filling.fill box allowed, Subtype.ext (Prod.ext (filling.lower box allowed)
      (filling.atParameter box allowed)), ?_⟩
    intro e sub visible
    exact filling.onSide box allowed sub visible
  natural allowed base boundary onBase sub restricted := by
    let derived := kan.cchmFilling
    let target := (endpoint B false).pullback over
    change A.restrict (derived.fill (liftingBox over base boundary onBase) allowed) sub.lift =
      derived.fill (liftingBox over (target.restrict base sub) (boundary.pull sub) restricted)
        (Cofibrations.original.pull allowed sub)
    exact (derived.natural (liftingBox over base boundary onBase) allowed sub).trans
      (derived.fill_equal (liftingBox_pull over base boundary onBase sub restricted) _ _)

section JointEndpoint

private structure EndData (d : Nat) where
  named : B.At (d+1)
  point : Bool → A.At d
  atEnd : ∀ side, over.apply (point side) = B.restrict named (CubeSub.close side)

private theorem EndData.ext {d : Nat} {first next : EndData over d}
    (named : first.named = next.named) (point : first.point = next.point) : first = next := by
  cases first
  cases next
  cases named
  cases point
  rfl

/-- Both endpoints of a relative line, in their exact endpoint fibres
over its specified entire base line. -/
def endpointData : Presheaf.{m} where
  At := EndData over
  restrict value sub := ⟨B.restrict value.named sub.lift, fun side => A.restrict (value.point side) sub,
    fun side => (over.natural (value.point side) sub).symm.trans
      ((congrArg (fun point => B.restrict point sub) (value.atEnd side)).trans
        (Box.end_restrict value.named sub side))⟩
  identity value := EndData.ext over
    ((congrArg (B.restrict value.named) (cube_lift_identity _)).trans (B.identity value.named))
    (funext fun side => A.identity (value.point side))
  compose value first next := EndData.ext over
    ((B.compose value.named first.lift next.lift).trans (congrArg (B.restrict value.named) (CubeSub.lift_compose first next)))
    (funext fun side => A.compose (value.point side) first next)
  congruent value _ _ same := EndData.ext over (B.congruent value.named same.lift)
    (funext fun side => A.congruent (value.point side) same)

def bothEndpoints : Map (paths A) (endpointData over) where
  apply value := ⟨over.apply value, fun side => (endpoint A side).apply value,
    fun side => (over.natural value (CubeSub.close side)).symm⟩
  natural value sub := EndData.ext over (over.natural value sub.lift)
    (funext fun side => (endpoint A side).natural value sub)

private def endpointLine : PathLine (endpointData over) over where
  line value := value.named
  natural _ _ := rfl
  endpoint side := ⟨fun value => value.point side, fun _ _ => rfl⟩
  endpoint_at side value := value.atEnd side

private def endpointIso : CubicalMaps.Iso (paths A) (endpointLine over).displayed.total where
  forward :=
    ⟨fun value => ⟨(bothEndpoints over).apply value, ⟨value, rfl, fun _ => rfl⟩⟩, fun value sub =>
      Sigma.ext ((bothEndpoints over).natural value sub) (PathLine.Member.heq_value ((bothEndpoints over).natural value sub) rfl)⟩
  backward := ⟨fun value => value.2.value, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward value := by
    have baseEq : (bothEndpoints over).apply value.2.value = value.1 :=
      EndData.ext over value.2.atLine (funext value.2.endpoint)
    exact Sigma.ext baseEq (PathLine.Member.heq_value baseEq rfl)

/-- Uniform composition for a relative map induces the actual joint
endpoint fibration. The existing dependent-path composition computes
in the same fibres after the literal cubical isomorphism. -/
def bothEndpointsKan (kan : Kan Cofibrations.original over) :
    Kan Cofibrations.original (bothEndpoints over) := by
  let iso := endpointIso over
  have reads : iso.over (bothEndpoints over) = (endpointLine over).displayed.projection :=
    Map.equal_of_apply_eq fun {_} value => congrArg Sigma.fst (iso.forward_backward value)
  exact iso.readKan (bothEndpoints over) (reads.symm ▸ (endpointLine over).kan kan)

end JointEndpoint

end Carriers

section Diagrams

variable {J : SortCategory.{m,m}} (X : Diagram.{m,m,m} J)

def pathDiagram : Diagram.{m,m,m} J where
  carrier sort := paths (X.carrier sort)
  arrow move := applyPaths (X.arrow move)
  identity value := X.identity value
  compose first next value := X.compose first next value

def endpointDiagram (side : Bool) : DiagramMap (pathDiagram X) X where
  component sort := endpoint (X.carrier sort) side
  commutes move value := ((X.arrow move).natural value (CubeSub.close side)).symm

def constantDiagram : DiagramMap X (pathDiagram X) where
  component sort := constant (X.carrier sort)
  commutes move value := ((X.arrow move).natural value CubeSub.weaken).symm

theorem constant_endpointDiagram (side : Bool) :
    composeMap (constantDiagram X) (endpointDiagram X side) = CoverModels.identity X :=
  DiagramMap.ext_components fun sort _ value => restrict_weaken_close (X.carrier sort) value side

open BrownWellFoundedMatching

variable (shape : BrownWellFoundedMatching.Shape J)

theorem matching_paths (node : shape.Node) :
    matching shape (pathDiagram X) node = paths (matching shape X node) :=
  rfl

theorem relative_matching_endpoint (node : shape.Node) :
    relativeMatching shape (endpointDiagram X false) node = relativeLower (matchingCone shape X node) :=
  rfl

/-- Uniform relative endpoint extensions are assembled along each
checked rooted diagram of indices, retaining all compatibility
equations between projections. -/
noncomputable def endpointZeroUniform
    (charts : ∀ sort, RootedChart J sort)
    (kan : ∀ sort (node : (charts sort).shape.Node),
      Kan Cofibrations.original (matchingCone (charts sort).shape X node)) :
    UniformLeg (endpointDiagram X false) Cofibrations.original :=
  chartsUniformLeg (endpointDiagram X false) charts fun sort node => relativeLowerUniform _ (kan sort node)

end Diagrams

section StrictModels

open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)
open RoofFillerIndependence (BareRoof)
open ReflectedEndpointRoofs (mixedPullback projectLeft projectRight mixedLift)
open BrownWellFoundedMatching (RootedChart matchingCone)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local infixl:70 " ≫ₘ " => (ModelCat).thenDo

variable {source target : Models}

/-- Data verified by a path interpretation of the signature. Its
carrier is the literal cubical path object, and the row maps record
the exact strict endpoint and constant-path equations. -/
structure CheckedPathRows (target : Models) where
  rows : Rows (C := C) header.signature (pathDiagram target.carrier)
  full : Full Written rows
  atEnd : ∀ side, DemandInterpretation.Map rows target.rows (endpointDiagram target.carrier side)
  reflexive : DemandInterpretation.Map target.rows rows (constantDiagram target.carrier)
  constantEnds : ∀ side op row, (atEnd side).row (op := op) (reflexive.row row) = row

namespace CheckedPathRows

/-- For a separated target, the endpoint equations already follow
from the carrier and the ordinary structure-preserving row maps. -/
def ofSeparated (separated : RoofNerves.RowSeparated target.rows)
    (rows : Rows (C := C) header.signature (pathDiagram target.carrier)) (full : Full Written rows)
    (atEnd : ∀ side, DemandInterpretation.Map rows target.rows (endpointDiagram target.carrier side))
    (reflexive : DemandInterpretation.Map target.rows rows (constantDiagram target.carrier)) :
    CheckedPathRows covers target where
  rows := rows
  full := full
  atEnd := atEnd
  reflexive := reflexive
  constantEnds side op row := by
    apply separated
    intro slot
    exact ((atEnd side).input (reflexive.row row) slot).trans
      ((congrArg ((endpointDiagram target.carrier side).component _).apply (reflexive.input row slot)).trans
        (restrict_weaken_close _ _ side))

variable (checked : CheckedPathRows covers target)

def model : Models := ⟨pathDiagram target.carrier, checked.rows, checked.full⟩

def evaluate (side : Bool) : (ModelCat).Hom (checked.model covers) target :=
  ⟨endpointDiagram target.carrier side, checked.atEnd side⟩

def reflexivity : (ModelCat).Hom target (checked.model covers) :=
  ⟨constantDiagram target.carrier, checked.reflexive⟩

theorem reflexivity_evaluate (side : Bool) :
    checked.reflexivity covers ≫ₘ checked.evaluate covers side = (ModelCat).id target :=
  Strict.ext covers (constant_endpointDiagram target.carrier side) (checked.constantEnds side)

variable (arrow : (ModelCat).Hom source target)

noncomputable def mappingPath : Models :=
  mixedPullback covers arrow (checked.evaluate covers false)

noncomputable def project : (ModelCat).Hom (checked.mappingPath covers arrow) source :=
  projectLeft covers arrow (checked.evaluate covers false)

noncomputable def value : (ModelCat).Hom (checked.mappingPath covers arrow) target :=
  projectRight covers arrow (checked.evaluate covers false) ≫ₘ checked.evaluate covers true

private theorem square :
    (ModelCat).id source ≫ₘ arrow =
      (arrow ≫ₘ checked.reflexivity covers) ≫ₘ checked.evaluate covers false := by
  calc
    (ModelCat).id source ≫ₘ arrow = arrow := (ModelCat).id_then arrow
    _ = arrow ≫ₘ (ModelCat).id target := ((ModelCat).then_id arrow).symm
    _ = arrow ≫ₘ (checked.reflexivity covers ≫ₘ checked.evaluate covers false) :=
      congrArg ((ModelCat).thenDo arrow) (checked.reflexivity_evaluate covers false).symm
    _ = (arrow ≫ₘ checked.reflexivity covers) ≫ₘ checked.evaluate covers false :=
      ((ModelCat).assoc arrow (checked.reflexivity covers) (checked.evaluate covers false)).symm

/-- The strict section of the initial endpoint pullback assigns the
original arrow its actual constant path and preserves all rows. -/
noncomputable def sectionMap : (ModelCat).Hom source (checked.mappingPath covers arrow) :=
  mixedLift covers arrow (checked.evaluate covers false) ((ModelCat).id source)
    (arrow ≫ₘ checked.reflexivity covers) (checked.square covers arrow)

theorem section_project :
    checked.sectionMap covers arrow ≫ₘ checked.project covers arrow = (ModelCat).id source :=
  rfl

theorem section_value :
    checked.sectionMap covers arrow ≫ₘ checked.value covers arrow = arrow := by
  let project := projectRight covers arrow (checked.evaluate covers false)
  let enter := checked.sectionMap covers arrow
  let final := checked.evaluate covers true
  calc
    enter ≫ₘ (project ≫ₘ final) = (enter ≫ₘ project) ≫ₘ final := ((ModelCat).assoc enter project final).symm
    _ = (arrow ≫ₘ checked.reflexivity covers) ≫ₘ final := rfl
    _ = arrow ≫ₘ (checked.reflexivity covers ≫ₘ final) := (ModelCat).assoc arrow (checked.reflexivity covers) final
    _ = arrow ≫ₘ (ModelCat).id target :=
      congrArg ((ModelCat).thenDo arrow) (checked.reflexivity_evaluate covers true)
    _ = arrow := (ModelCat).then_id arrow

variable (charts : ∀ sort, RootedChart J sort)
  (kan : ∀ sort (node : (charts sort).shape.Node),
    Kan Cofibrations.original (matchingCone (charts sort).shape target.carrier node))

noncomputable def project_uniform :
    UniformLeg (checked.project covers arrow).carrier Cofibrations.original :=
  UniformLeg.pullback (endpointDiagram target.carrier false) (endpointZeroUniform target.carrier charts kan) arrow.carrier

noncomputable def project_certified : LeftLeg Cofibrations.original (checked.project covers arrow).carrier :=
  fun sort => (checked.project_uniform covers arrow charts kan sort).lifts

/-- The mapping path model is a certified roof over the actual arrow. -/
noncomputable def roof : BareRoof covers Cofibrations.original source target :=
  ⟨checked.mappingPath covers arrow, checked.project covers arrow, checked.value covers arrow,
    ⟨checked.project_certified covers arrow charts kan⟩⟩

/-- The strict section is a literal refinement from the graph roof.
Its two triangles are the section and factorization equations. -/
noncomputable def graphRefinement : BareRoof.Arrow covers Cofibrations.original
    (RoofFillerIndependence.bareGraph covers Cofibrations.original arrow) (checked.roof covers arrow charts kan) :=
  ⟨checked.sectionMap covers arrow, checked.section_project covers arrow, checked.section_value covers arrow⟩

theorem graph_class :
    (Quot.mk _ (RoofFillerIndependence.bareGraph covers Cofibrations.original arrow) :
      RoofFillerIndependence.BareClasses covers Cofibrations.original source target) =
      Quot.mk _ (checked.roof covers arrow charts kan) :=
  Quot.sound (.step ⟨checked.graphRefinement covers arrow charts kan⟩)

end CheckedPathRows
end StrictModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
