import CubicalSignatureBrownMappingPaths
import CubicalPresheafSigmaKan
import CubicalHomotopyFibre

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration

open BoundSides (CubeSub)
open BrownDenominators
open BrownWellFoundedMatching
open BrownMappingPaths

universe m

section Pullback

variable {A B C : Presheaf.{m}} (over : Map A B) (change : Map C B)

private def pullBox {d : Nat} (box : Box (over.pullbackProjection change) d) : Box over d where
  parameter := change.apply box.parameter
  extent := box.extent
  cap := box.cap.val.2
  side := box.side.map (over.pullbackForget change)
  capAt := box.cap.property.trans ((congrArg change.apply box.capAt).trans (change.natural box.parameter _).symm)
  sideAt sub active := (box.side.value sub active).property.trans
    ((congrArg change.apply (box.sideAt sub active)).trans (change.natural box.parameter _).symm)
  lower sub active := congrArg (fun point => point.val.2) (box.lower sub active)

private theorem pullBox_restrict {d e : Nat} (box : Box (over.pullbackProjection change) d) (sub : CubeSub d e) :
    (pullBox over change box).pull sub = pullBox over change (box.pull sub) :=
  Box.ext_components (change.natural box.parameter sub.lift) rfl rfl fun _ _ _ => rfl

private theorem pullBox_upper {d : Nat} (box : Box (over.pullbackProjection change) d) :
    (pullBox over change box).upper = change.apply box.upper :=
  change.natural box.parameter (CubeSub.close true)

/-- Kan operations pull back to the literal subtype pullback of the
actual presheaf maps. All faces are filled using the original box. -/
def pullbackKan (kan : Kan Cofibrations.original over) :
    Kan Cofibrations.original (over.pullbackProjection change) where
  compose box allowed := ⟨(box.upper, kan.compose (pullBox over change box) allowed),
    (kan.atUpper (pullBox over change box) allowed).trans (pullBox_upper over change box)⟩
  atUpper _ _ := rfl
  natural box allowed sub := Subtype.ext (Prod.ext (Box.end_restrict box.parameter sub true)
    ((kan.natural (pullBox over change box) allowed sub).trans
      (kan.compose_equal (pullBox_restrict over change box sub) _ _)))
  full box allowed active := Subtype.ext (Prod.ext (by
      have side := box.sideAt CubeSub.identity active
      rw [cube_lift_identity, C.identity] at side
      exact congrArg (fun value => C.restrict value (CubeSub.close true)) side.symm)
    (kan.full (pullBox over change box) allowed active))

end Pullback

section ExplicitEndpoints

variable {A B : Presheaf.{m}} (over : Map A B)

structure RelativeEnds (d : Nat) where
  named : B.At (d+1)
  point : Bool → A.At d
  atEnd : ∀ side, over.apply (point side) = B.restrict named (CubeSub.close side)

theorem RelativeEnds.ext {d : Nat} {first next : RelativeEnds over d}
    (named : first.named = next.named) (point : first.point = next.point) : first = next := by
  cases first
  cases next
  cases named
  cases point
  rfl

/-- Both endpoints of a relative line, in their exact endpoint fibres
over its specified entire base line. -/
def relativeEnds : Presheaf.{m} where
  At := RelativeEnds over
  restrict value sub := ⟨B.restrict value.named sub.lift, fun side => A.restrict (value.point side) sub,
    fun side => (over.natural (value.point side) sub).symm.trans
      ((congrArg (fun point => B.restrict point sub) (value.atEnd side)).trans
        (Box.end_restrict value.named sub side))⟩
  identity value := RelativeEnds.ext over
    ((congrArg (B.restrict value.named) (cube_lift_identity _)).trans (B.identity value.named))
    (funext fun side => A.identity (value.point side))
  compose value first next := RelativeEnds.ext over
    ((B.compose value.named first.lift next.lift).trans (congrArg (B.restrict value.named) (CubeSub.lift_compose first next)))
    (funext fun side => A.compose (value.point side) first next)
  congruent value _ _ same := RelativeEnds.ext over (B.congruent value.named same.lift)
    (funext fun side => A.congruent (value.point side) same)

def relativeEndsMap : Map (paths A) (relativeEnds over) where
  apply value := ⟨over.apply value, fun side => (endpoint A side).apply value,
    fun side => (over.natural value (CubeSub.close side)).symm⟩
  natural value sub := RelativeEnds.ext over (over.natural value sub.lift)
    (funext fun side => (endpoint A side).natural value sub)

private def endpointLine : PathLine (relativeEnds over) over where
  line value := value.named
  natural _ _ := rfl
  endpoint side := ⟨fun value => value.point side, fun _ _ => rfl⟩
  endpoint_at side value := value.atEnd side

private def endpointIso : CubicalMaps.Iso (paths A) (endpointLine over).displayed.total where
  forward :=
    ⟨fun value => ⟨(relativeEndsMap over).apply value, ⟨value, rfl, fun _ => rfl⟩⟩, fun value sub =>
      Sigma.ext ((relativeEndsMap over).natural value sub) (PathLine.Member.heq_value ((relativeEndsMap over).natural value sub) rfl)⟩
  backward := ⟨fun value => value.2.value, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward value := by
    have baseEq : (relativeEndsMap over).apply value.2.value = value.1 :=
      RelativeEnds.ext over value.2.atLine (funext value.2.endpoint)
    exact Sigma.ext baseEq (PathLine.Member.heq_value baseEq rfl)

/-- Uniform composition for a relative map induces the actual joint
endpoint fibration. The existing dependent-path composition computes
in the same fibres after the literal cubical isomorphism. -/
def relativeEndsKan (kan : Kan Cofibrations.original over) :
    Kan Cofibrations.original (relativeEndsMap over) := by
  let iso := endpointIso over
  have reads : iso.over (relativeEndsMap over) = (endpointLine over).displayed.projection :=
    Map.equal_of_apply_eq fun {_} value => congrArg Sigma.fst (iso.forward_backward value)
  exact iso.readKan (relativeEndsMap over) (reads.symm ▸ (endpointLine over).kan kan)

end ExplicitEndpoints

section MatchingFactorization

open LedgerIteration ConstructorCharts ScheduledTarget

variable {J : SortCategory.{m,m}} {X Y : Diagram.{m,m,m} J} (f : DiagramMap X Y)

/-- The carrier of the actual paired-row path model. -/
abbrev mappingDiagram :=
  DiagramPullback.diagram f (endpointDiagram Y false)

def rightDiagram : DiagramMap (mappingDiagram f) Y :=
  composeMap (DiagramPullback.right f (endpointDiagram Y false)) (endpointDiagram Y true)

section Squares

variable {X' Y' : Diagram.{m,m,m} J} (next : DiagramMap X' Y')
  (domain : DiagramMap X X') (codomain : DiagramMap Y Y')
  (square : composeMap f codomain = composeMap domain next)

/-- A commuting square sends a path by the actual postcomposition
map on its entire line, preserving the source and both restrictions. -/
def mapSquare : DiagramMap (mappingDiagram f) (mappingDiagram next) where
  component i := {
    apply p := ⟨((domain.component i).apply p.val.1, (codomain.component i).apply p.val.2),
      ((codomain.component i).natural p.val.2 (CubeSub.close false)).trans
        ((congrArg (codomain.component i).apply p.property).trans
          (congrArg (fun move : DiagramMap X Y' => (move.component i).apply p.val.1) square))⟩
    natural p sub := Subtype.ext (Prod.ext ((domain.component i).natural p.val.1 sub)
      ((codomain.component i).natural p.val.2 sub.lift)) }
  commutes arrow p := Subtype.ext (Prod.ext (domain.commutes arrow p.val.1) (codomain.commutes arrow p.val.2))

theorem mapSquare_left :
    composeMap (mapSquare f next domain codomain square) (DiagramPullback.left next (endpointDiagram Y' false)) =
      composeMap (DiagramPullback.left f (endpointDiagram Y false)) domain :=
  DiagramMap.ext_components fun _ _ _ => rfl

theorem mapSquare_right :
    composeMap (mapSquare f next domain codomain square) (rightDiagram next) =
      composeMap (rightDiagram f) codomain :=
  DiagramMap.ext_components fun sort _ cube => (codomain.component sort).natural cube.val.2 (CubeSub.close true)

theorem mapSquare_id :
    mapSquare f f (CoverModels.identity X) (CoverModels.identity Y) rfl =
      CoverModels.identity (mappingDiagram f) :=
  DiagramMap.ext_components fun _ _ _ => Subtype.ext rfl

variable {X'' Y'' : Diagram.{m,m,m} J} (last : DiagramMap X'' Y'')
  (thenDomain : DiagramMap X' X'') (thenCodomain : DiagramMap Y' Y'')
  (thenSquare : composeMap next thenCodomain = composeMap thenDomain last)
  (composite : composeMap f (composeMap codomain thenCodomain) =
    composeMap (composeMap domain thenDomain) last)

theorem mapSquare_compose :
    composeMap (mapSquare f next domain codomain square) (mapSquare next last thenDomain thenCodomain thenSquare) =
      mapSquare f last (composeMap domain thenDomain) (composeMap codomain thenCodomain) composite :=
  DiagramMap.ext_components fun _ _ _ => Subtype.ext rfl

end Squares

variable (shape : BrownWellFoundedMatching.Shape J) (node : shape.Node)

private abbrev oldInputs := matching shape X node
private abbrev oldTargets := matching shape Y node
private abbrev targetCarrier := Y.carrier (shape.sort node)
private abbrev sourceCarrier := X.carrier (shape.sort node)
private abbrev named := matchingCone shape Y node
private abbrev sourceMatching := matchingCone shape X node
private abbrev mapAt := f.component (shape.sort node)
private abbrev mixed :=
  (matchingMap shape (rightDiagram f) node).pullback (matchingCone shape Y node)

private def priorSource : Map (mixed f shape node) (oldInputs (X:=X) shape node) where
  apply value := (matchingMap shape (DiagramPullback.left f (endpointDiagram Y false)) node).apply value.val.2
  natural value sub := (matchingMap shape (DiagramPullback.left f (endpointDiagram Y false)) node).natural value.val.2 sub

private def priorLine : Map (mixed f shape node) (paths (oldTargets (Y:=Y) shape node)) where
  apply value := (matchingMap shape (DiagramPullback.right f (endpointDiagram Y false)) node).apply value.val.2
  natural value sub := (matchingMap shape (DiagramPullback.right f (endpointDiagram Y false)) node).natural value.val.2 sub

private def finalTarget : Map (mixed f shape node) (targetCarrier (Y:=Y) shape node) :=
  ⟨fun value => value.val.1,fun _ _ => rfl⟩

private abbrev withSource :=
  (sourceMatching (X:=X) shape node).pullback (priorSource f shape node)

private abbrev forgetSource :=
  (sourceMatching (X:=X) shape node).pullbackProjection (priorSource f shape node)

private abbrev liftMatch := relativeMatching shape (rightDiagram f) node

private theorem lower_prior {d : Nat} (point : (withSource f shape node).At d) :
    (named (Y:=Y) shape node).apply ((mapAt f shape node).apply point.val.2) =
      (endpoint (oldTargets (Y:=Y) shape node) false).apply ((priorLine f shape node).apply point.val.1) := by
  apply Subtype.ext
  funext b edge
  let p := (point.val.1.val.2.val edge)
  have oldSource : (X.arrow (shape.arrow edge)).apply point.val.2 = p.val.1 :=
    congrArg (fun value : (oldInputs (X:=X) shape node).At d => value.val edge) point.property
  exact (f.commutes (shape.arrow edge) point.val.2).trans
    ((congrArg (f.component (shape.sort b)).apply oldSource).trans p.property.symm)

private theorem upper_prior {d : Nat} (point : (withSource f shape node).At d) :
    (named (Y:=Y) shape node).apply ((finalTarget f shape node).apply point.val.1) =
      (endpoint (oldTargets (Y:=Y) shape node) true).apply ((priorLine f shape node).apply point.val.1) :=
  point.val.1.property.symm

private def requiredEndpoints : Map (withSource f shape node) (relativeEnds (named (Y:=Y) shape node)) where
  apply point := ⟨(priorLine f shape node).apply point.val.1,
    fun side => if side then (finalTarget f shape node).apply point.val.1 else (mapAt f shape node).apply point.val.2,
    fun side => by
      cases side
      · exact lower_prior f shape node point
      · exact upper_prior f shape node point⟩
  natural point sub := by
    have line := (priorLine f shape node).natural point.val.1 sub
    have ends : (fun side : Bool => (targetCarrier (Y:=Y) shape node).restrict
        (if side then point.val.1.val.1 else (mapAt f shape node).apply point.val.2) sub) =
        (fun side : Bool => if side then (targetCarrier (Y:=Y) shape node).restrict point.val.1.val.1 sub
          else (mapAt f shape node).apply ((sourceCarrier (X:=X) shape node).restrict point.val.2 sub)) := by
      funext side
      cases side
      · exact (mapAt f shape node).natural point.val.2 sub
      · rfl
    exact RelativeEnds.ext (named (Y:=Y) shape node) line ends

private abbrev withLine :=
  (relativeEndsMap (named (Y:=Y) shape node)).pullback (requiredEndpoints f shape node)

private abbrev forgetLine :=
  (relativeEndsMap (named (Y:=Y) shape node)).pullbackProjection (requiredEndpoints f shape node)

private def pickedSource {d : Nat} (line : ((mappingDiagram f).carrier (shape.sort node)).At d) :
    (withSource f shape node).At d :=
  ⟨((liftMatch f shape node).apply line,line.val.1),rfl⟩

private theorem pickedEnds {d : Nat} (line : ((mappingDiagram f).carrier (shape.sort node)).At d) :
    (relativeEndsMap (named (Y:=Y) shape node)).apply line.val.2 =
      (requiredEndpoints f shape node).apply (pickedSource f shape node line) := by
  have points : (fun side : Bool => (endpoint (targetCarrier (Y:=Y) shape node) side).apply line.val.2) =
      (fun side : Bool => if side then (endpoint (targetCarrier (Y:=Y) shape node) true).apply line.val.2
        else (mapAt f shape node).apply line.val.1) := by
    funext side
    cases side
    · exact line.property
    · rfl
  exact RelativeEnds.ext (named (Y:=Y) shape node) rfl points

/-- The relative matching map of the actual path model first retains
its old matching data and source, then its entire target line. -/
private def toIterated : Map ((mappingDiagram f).carrier (shape.sort node)) (withLine f shape node) where
  apply line := ⟨(pickedSource f shape node line,line.val.2),pickedEnds f shape node line⟩
  natural line sub := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    ((liftMatch f shape node).natural line sub) rfl)) rfl)

private def fromIterated : Map (withLine f shape node) ((mappingDiagram f).carrier (shape.sort node)) where
  apply value := ⟨(value.val.1.val.2,value.val.2),
    congrArg (fun ends : (relativeEnds (named (Y:=Y) shape node)).At _ => ends.point false) value.property⟩
  natural _ _ := Subtype.ext rfl

private theorem sourceEquation {d : Nat} (value : (withLine f shape node).At d) {b : shape.Node}
    (edge : shape.Edge node b) :
    (X.arrow (shape.arrow edge)).apply value.val.1.val.2 = (value.val.1.val.1.val.2.val edge).val.1 :=
  congrArg (fun p : (oldInputs (X:=X) shape node).At d => p.val edge) value.val.1.property

private theorem lineEquation {d : Nat} (value : (withLine f shape node).At d) {b : shape.Node}
    (edge : shape.Edge node b) :
    (Y.arrow (shape.arrow edge)).apply value.val.2 = (value.val.1.val.1.val.2.val edge).val.2 :=
  congrArg (fun ends : (relativeEnds (named (Y:=Y) shape node)).At d => ends.named.val edge) value.property

private theorem finalEquation {d : Nat} (value : (withLine f shape node).At d) :
    (endpoint (targetCarrier (Y:=Y) shape node) true).apply value.val.2 = value.val.1.val.1.val.1 :=
  congrArg (fun ends : (relativeEnds (named (Y:=Y) shape node)).At d => ends.point true) value.property

private def iteratedIso : CubicalMaps.Iso ((mappingDiagram f).carrier (shape.sort node)) (withLine f shape node) where
  forward := toIterated f shape node
  backward := fromIterated f shape node
  backward_forward _ := Subtype.ext rfl
  forward_backward value := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext
        · exact finalEquation f shape node value
        · apply Subtype.ext
          funext b edge
          exact Subtype.ext (Prod.ext (sourceEquation f shape node value edge) (lineEquation f shape node value edge))
      · rfl
    · rfl

private theorem iteratedProject :
    (iteratedIso f shape node).over (liftMatch f shape node) =
      (forgetLine f shape node).thenMap (forgetSource f shape node) :=
  Map.equal_of_apply_eq fun {_} value => congrArg (fun point => point.val.1.val.1)
    ((iteratedIso f shape node).forward_backward value)

/-- The right leg of the actual cubical mapping path is a matching
fibration. First lift the source matching cube, then lift the target
line with both ends specified. The transported operation lives on
the literal relative matching map of the original path model. -/
def rightMatchingKan
    (sourceKan : Kan Cofibrations.original (sourceMatching (X:=X) shape node))
    (targetKan : Kan Cofibrations.original (named (Y:=Y) shape node)) :
    Kan Cofibrations.original (relativeMatching shape (rightDiagram f) node) := by
  let lower := pullbackKan (sourceMatching (X:=X) shape node) (priorSource f shape node) sourceKan
  let upper := pullbackKan (relativeEndsMap (named (Y:=Y) shape node)) (requiredEndpoints f shape node)
    (relativeEndsKan (named (Y:=Y) shape node) targetKan)
  exact (iteratedIso f shape node).readKan (liftMatch f shape node)
    ((iteratedProject f shape node).symm ▸ DependentSum.composedKan lower upper)

end MatchingFactorization

section PullbackMatching

variable {J : SortCategory.{m,m}} {X Y Z : Diagram.{m,m,m} J}
    (f : DiagramMap X Z) (g : DiagramMap Y Z) (shape : BrownWellFoundedMatching.Shape J) (node : shape.Node)

private abbrev pullTarget :=
  (matchingMap shape (DiagramPullback.left f g) node).pullback (matchingCone shape X node)

private abbrev liftedTarget :=
  (matchingMap shape g node).pullback (matchingCone shape Z node)

private def rightCoordinates : Map (pullTarget f g shape node) (matching shape Y node) where
  apply value := (matchingMap shape (DiagramPullback.right f g) node).apply value.val.2
  natural value sub := (matchingMap shape (DiagramPullback.right f g) node).natural value.val.2 sub

private def factorProjection : Map (pullTarget f g shape node) (liftedTarget g shape node) where
  apply value := ⟨((f.component (shape.sort node)).apply value.val.1, (rightCoordinates f g shape node).apply value),
    Subtype.ext (funext fun earlier => funext fun edge => by
      have source := congrArg (fun cube : (matching shape X node).At _ => cube.val edge) value.property
      exact ((value.val.2.val edge).property.trans ((congrArg (f.component (shape.sort earlier)).apply source).trans
        (f.commutes (shape.arrow edge) value.val.1).symm)))⟩
  natural value sub := Subtype.ext (Prod.ext
    ((f.component (shape.sort node)).natural value.val.1 sub)
    ((rightCoordinates f g shape node).natural value sub))

private abbrev pullLift :=
  (relativeMatching shape g node).pullback (factorProjection f g shape node)

private def packMatching : Map ((DiagramPullback.diagram f g).carrier (shape.sort node)) (pullLift f g shape node) where
  apply value := ⟨((relativeMatching shape (DiagramPullback.left f g) node).apply value,value.val.2), by
    apply Subtype.ext
    exact Prod.ext value.property rfl⟩
  natural value sub := Subtype.ext (Prod.ext
    ((relativeMatching shape (DiagramPullback.left f g) node).natural value sub) rfl)

private def unpackMatching : Map (pullLift f g shape node) ((DiagramPullback.diagram f g).carrier (shape.sort node)) where
  apply value := ⟨(value.val.1.val.1,value.val.2), congrArg (fun point => point.val.1) value.property⟩
  natural _ _ := Subtype.ext rfl

private def relativePullbackIso :
    CubicalMaps.Iso ((DiagramPullback.diagram f g).carrier (shape.sort node)) (pullLift f g shape node) where
  forward := packMatching f g shape node
  backward := unpackMatching f g shape node
  backward_forward _ := Subtype.ext rfl
  forward_backward value := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        funext earlier edge
        apply Subtype.ext
        exact Prod.ext
          (congrArg (fun point : (matching shape X node).At _ => point.val edge) value.val.1.property.symm)
          (congrArg (fun point : (liftedTarget g shape node).At _ => point.val.2.val edge) value.property)
    · rfl

private theorem relativePullbackOver :
    (relativePullbackIso f g shape node).over (relativeMatching shape (DiagramPullback.left f g) node) =
      (relativeMatching shape g node).pullbackProjection (factorProjection f g shape node) :=
  Map.equal_of_apply_eq fun {_} value => congrArg (fun point => point.val.1)
    ((relativePullbackIso f g shape node).forward_backward value)

/-- Relative matching for an actual pullback projection is a
pullback of the original relative matching map. -/
def pullbackMatchingKan (kan : Kan Cofibrations.original (relativeMatching shape g node)) :
    Kan Cofibrations.original (relativeMatching shape (DiagramPullback.left f g) node) :=
  (relativePullbackIso f g shape node).readKan _
    ((relativePullbackOver f g shape node).symm ▸ pullbackKan _ _ kan)

/-- The same literal comparison transports the uniform face
extensions, preserving the endpoint and all compatible index data. -/
def pullbackMatchingUniform {cof : Cofibrations}
    (uniform : UniformFillers (over := relativeMatching shape g node) cof) :
    UniformFillers (over := relativeMatching shape (DiagramPullback.left f g) node) cof := by
  let iso := relativePullbackIso f g shape node
  let base := pullTarget f g shape node
  refine UniformFillers.retract
    ⟨iso.forward, iso.backward, Map.identityMap base, Map.identityMap base, ?_, ?_, iso.backward_forward, fun _ => rfl⟩
    (uniform.pullback (factorProjection f g shape node))
  · intro d cube
    rfl
  · intro d value
    exact congrArg (fun map : Map (pullLift f g shape node) base => map.apply value)
      (relativePullbackOver f g shape node)

end PullbackMatching

section SplitHomotopies

variable {A B : Presheaf.{m}} (over : Map A B) (sectionMap : Map B A)
    (split : sectionMap.thenMap over = Map.identityMap B) (fibres : ContractedFibres over)

include split in
private theorem reads_split {d : Nat} (value : B.At d) : over.apply (sectionMap.apply value) = value :=
  congrArg (fun m : Map B B => m.apply value) split

private def fromSectionCentre : RelativeMapHomotopy over over where
  line value := fibres.line (sectionMap.apply (over.apply value))
  lineAt value := (fibres.overLine (sectionMap.apply (over.apply value))).trans
    (congrArg (fun point => B.restrict point CubeSub.weaken) (reads_split _ _ split (over.apply value)))
  natural value sub := (fibres.natural (sectionMap.apply (over.apply value)) sub).trans
    (congrArg fibres.line ((sectionMap.natural (over.apply value) sub).trans
      (congrArg sectionMap.apply (over.natural value sub))))

private def fromIdentityCentre : RelativeMapHomotopy over over :=
  ⟨fibres.line,fibres.overLine,fibres.natural⟩

include split fibres in
/-- The actual section of a split projection with contracted fibres
is a carrier homotopy inverse. Both paths in the inverse composite
are vertical over the original source. -/
theorem split_carrier_homotopy :
    ∃ fromSection fromIdentity : RelativeMapHomotopy over over,
      (fromSection.atEnd false).value = (fromIdentity.atEnd false).value ∧
      (fromSection.atEnd true).value = over.thenMap sectionMap ∧
      (fromIdentity.atEnd true).value = Map.identityMap A := by
  refine ⟨fromSectionCentre over sectionMap split fibres, fromIdentityCentre over fibres, ?_, ?_, ?_⟩
  · apply Map.equal_of_apply_eq
    intro d value
    exact (fibres.lower (sectionMap.apply (over.apply value))).trans
      ((congrArg fibres.centre.apply (reads_split _ _ split (over.apply value))).trans (fibres.lower value).symm)
  · exact Map.equal_of_apply_eq fun {_} value => fibres.upper (sectionMap.apply (over.apply value))
  · exact Map.equal_of_apply_eq fun {_} value => fibres.upper value

end SplitHomotopies

section StrictMaps

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq

variable {source target : Models} (checked : CheckedPathRows covers target)
  (arrow : Strict covers source target) (shape : BrownWellFoundedMatching.Shape J) (node : shape.Node)

/-- The right leg of the actual strict mapping path model is Kan at
each chosen relative matching map under the two indicated chart
fibrancy assumptions. No row is changed by the carrier calculation. -/
def strictRightMatchingKan
    (sourceKan : Kan Cofibrations.original (matchingCone shape source.carrier node))
    (targetKan : Kan Cofibrations.original (matchingCone shape target.carrier node)) :
    Kan Cofibrations.original (relativeMatching shape (checked.value covers arrow).carrier node) :=
  rightMatchingKan arrow.carrier shape node sourceKan targetKan

/-- On the very same actual paired-row model, the relative matching
maps of the source projection admit uniform face extensions. -/
def strictLeftMatchingUniform
    (targetKan : Kan Cofibrations.original (matchingCone shape target.carrier node)) :
    UniformFillers (over := relativeMatching shape (checked.project covers arrow).carrier node) Cofibrations.original :=
  pullbackMatchingUniform arrow.carrier (endpointDiagram target.carrier false) shape node
    (relativeLowerUniform (matchingCone shape target.carrier node) targetKan)

section AllCharts

variable (charts : ∀ sort, RootedChart J sort)
  (targetKan : ∀ sort (current : (charts sort).shape.Node),
    Kan Cofibrations.original (matchingCone (charts sort).shape target.carrier current))

include charts targetKan in
/-- The literal section and source projection witness the strict
factorization, and the section is a carrier homotopy equivalence. -/
theorem strictSectionCarrierHomotopy (sort : J.Obj) :
    let project := (checked.project covers arrow).carrier.component sort
    let entry := (checked.sectionMap covers arrow).carrier.component sort
    entry.thenMap project = Map.identityMap (source.carrier.carrier sort) ∧
      ∃ fromSection fromIdentity : RelativeMapHomotopy project project,
        (fromSection.atEnd false).value = (fromIdentity.atEnd false).value ∧
        (fromSection.atEnd true).value = project.thenMap entry ∧
        (fromIdentity.atEnd true).value = Map.identityMap _ := by
  let project := (checked.project covers arrow).carrier.component sort
  let entry := (checked.sectionMap covers arrow).carrier.component sort
  have split : entry.thenMap project = Map.identityMap (source.carrier.carrier sort) :=
    Map.equal_of_apply_eq fun {_} value =>
      congrArg (fun m : Strict covers source source => (m.carrier.component sort).apply value)
        (checked.section_project covers arrow)
  exact ⟨split, split_carrier_homotopy project entry split
    ((checked.project_uniform covers arrow charts targetKan sort).contractedFibres)⟩

end AllCharts

end StrictMaps

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
