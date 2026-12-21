import CubicalSignatureNativeCarrierClockCharacterization
import CubicalSignatureNativeFibrantPullbacks
import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.SignatureNativeDiagonalCarrierClock

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSortDisplays (identitySort toIdentity)
open SignatureNativeDependentSorts (matchingMap matchingTarget)
open SignatureNativeDependentFibrations (Chosen)
open SignatureNativePrefixPaths (Diagram Paths)
open SignatureNativeMixedPrefixes (Prefix Cone)
open SignatureNativePrefixMatchingLimits (Terminal)
open SignatureNativeGuardedTerminal (toUnit toUnit_unique toUnitKan)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeUniverseRoofs (Model Arrow category Marked chosenPullback pullbackUniform)
open SignatureNativeUniverseMappingPaths (triples first last graph firstUniform lastKan trajectory trajectory_first trajectory_last graph_first graph_last)
open SignatureNativeGuardedCellRoofRectification (jointMap jointIndex JointPoint)
open SignatureNativeCarrierClockCharacterization (SplitCarrier carrierClockLifts_of_split)
open SignatureNativePiClockReindex (CarrierClockLifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint constant)

universe u

noncomputable section
set_option maxHeartbeats 1600000

variable {B : Context.{u}}

private def isoUniform {A D : Context.{u}} (chart : Iso A D) :
    UniformFillers (over := chart.forward) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap D)
    { intoDomain := chart.forward
      backDomain := chart.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare := chart.forward_backward
      domainCancel := chart.backward_forward
      baseCancel _ := rfl }
    (UniformFillers.identity D Cofibrations.original)

/-- The earlier index is a varying small native family. Its total
    carrier is the literal identity sort over that index. -/
def carrier (B : Context.{u}) : Functor (category B) (SignatureNativeDependentSorts.category B) where
  obj X := identitySort X
  map f := toIdentity _ f
  map_id _ := SignatureNativeDependentSorts.Arrow.ext rfl rfl
  map_comp _ _ := SignatureNativeDependentSorts.Arrow.ext rfl rfl

variable {X Y Z : Model B} (f : Arrow X Y)

private def matchingIso : Iso X.family.total (matchingTarget ((carrier B).map f)) where
  forward := matchingMap ((carrier B).map f)
  backward := ⟨fun request => request.val.2, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward request := Subtype.ext (Prod.ext request.property rfl)

private theorem carrier_marked (marked : Marked f) : SignatureNativeDependentSorts.Marked ((carrier B).map f) :=
  ⟨marked, ⟨isoUniform (matchingIso f)⟩⟩

private def carrier_chosen (chosen : Kan Cofibrations.original f.value) : Chosen ((carrier B).map f) :=
  ⟨chosen, (isoUniform (matchingIso f)).kan⟩

private def jointIso {A X Y : Model B} (leftLeg : Arrow A X) (rightLeg : Arrow A Y) :
    Iso A.family.total (SignatureNativeGuardedCellRoofRectification.jointTarget
      ((carrier B).map leftLeg) ((carrier B).map rightLeg)) where
  forward := jointMap ((carrier B).map leftLeg) ((carrier B).map rightLeg)
  backward := jointIndex ((carrier B).map leftLeg) ((carrier B).map rightLeg)
  backward_forward _ := rfl
  forward_backward point := JointPoint.ext ((carrier B).map leftLeg) ((carrier B).map rightLeg) rfl point.leftAt point.rightAt

private abbrev motionLine : Map (triples f).family.total (paths Y.family.total) :=
  ⟨(trajectory f).line, (trajectory f).natural⟩

private theorem graph_motion :
    (graph f).value.thenMap (motionLine f) = f.value.thenMap (constant Y.family.total) := by
  apply Map.equal_of_apply_eq
  intro d point
  have exactPath {d : Nat} {parameter : (SignatureNativeUniverseMappingPaths.paired X Y).family.total.At d}
      (member : (SignatureNativeUniverseMappingPaths.line f).Member parameter) :
      ((SmallDisplayedPaths.Member.decode (family := Y) member).encode).value = member.value :=
    congrArg (fun (chosen : (SignatureNativeUniverseMappingPaths.line f).Member parameter) => chosen.value)
      (SmallDisplayedPaths.Member.encode_decode (family := Y) member)
  exact exactPath _

/-- Both original motions are the same actual index path. The path can
    vary while its relative carrier remains the diagonal family. -/
def pathDiagram : Diagram (carrier B) f where
  apex := triples f
  left := first f
  right := last f
  graph := graph f
  graph_left := graph_first f
  graph_right := graph_last f
  marked := carrier_marked (first f) ⟨firstUniform f⟩
  jointKan := (isoUniform (jointIso (first f) (last f))).kan
  indexLine := motionLine f
  totalLine := motionLine f
  index_lower := congrArg FamilyMap.value (trajectory_first f)
  index_upper := congrArg FamilyMap.value (trajectory_last f)
  index_graph := graph_motion f
  total_lower := congrArg FamilyMap.value (trajectory_first f)
  total_upper := congrArg FamilyMap.value (trajectory_last f)
  total_graph := graph_motion f
  projects := rfl
  read name := name.index
  read_index _ := rfl
  read_left name := name.over.symm
  read_line name := name.projects.symm
  ext same _ _ := same

private def terminal (B : Context.{u}) : Terminal (carrier B) where
  obj := unitFamily B
  arrow := toUnit
  unique f := toUnit_unique _ f
  fibration X := carrier_chosen (toUnit X) (toUnitKan X)
  sectionMap := Map.identityMap _
  section_over := rfl
  retract := rfl

private def regularCone (a : Arrow X Z) (b : Arrow Y Z) (kan : Kan Cofibrations.original b.value) :
    Cone (carrier B) a b :=
  ⟨SignatureNativeFibrantPullbacks.chosenPullback a b kan,
    SignatureNativeFibrantPullbacks.presheafPullback a b, SignatureNativeFibrantPullbacks.presheafPullback a b⟩

private def markedCone (a : Arrow X Z) (b : Arrow Y Z)
    (fills : UniformFillers (over := b.value) Cofibrations.original) : Cone (carrier B) a b :=
  ⟨chosenPullback a b fills, SignatureNativeFibrantPullbacks.presheafPullback a b,
    SignatureNativeFibrantPullbacks.presheafPullback a b⟩

/-- A concrete native prefix whose index varies over all small
    fibrant displays, with the actual original marked pullbacks and
    whole mapping paths of those displays. -/
def prefixModel (B : Context.{u}) : Prefix B where
  models := category B
  carrier := carrier B
  paths f := pathDiagram f
  Fibration f := Kan Cofibrations.original f.value
  Marked f := Marked f
  coreMarked := fun {_ _ f} h => carrier_marked f h
  coreFib := fun {_ _ f} kan => carrier_chosen f kan
  identityMarked := Marked.identity
  composeFib next first := DependentSum.composedKan first next
  composeMarked next first := Marked.thenMap next first
  isoMarked := Marked.ofInverse
  markedFib marked := (Classical.choice marked).kan
  terminal := terminal B
  terminalFib := toUnitKan
  pullback a b kan := ⟨regularCone a b kan, SignatureNativeFibrantPullbacks.legKan a b kan⟩
  markedPullback a b marked :=
    let fills := Classical.choice marked
    ⟨markedCone a b fills, ⟨pullbackUniform a b fills⟩⟩
  rightFib f := lastKan f
  leftMarked f := ⟨firstUniform f⟩

open SignatureNativePrefixDisplayPresentation (native)

def splitCarrier (B : Context.{u}) : SplitCarrier (prefixModel B) := fun X =>
  { centre := ((native (prefixModel B).paths).read X).backward
    over := (native (prefixModel B).paths).backward_over X
    retract := Map.equal_of_apply_eq fun point =>
      (congrArg ((native (prefixModel B).paths).read X).backward.apply
        (congrArg (fun (map : Map ((native (prefixModel B).paths).family X).family.total X.family.total) => map.apply point)
          ((native (prefixModel B).paths).over X).symm)).trans
        (((native (prefixModel B).paths).read X).backward_forward point) }

/-- The concrete varying-index prefix admits the global clock lifts. -/
def clockLifts (B : Context.{u}) : CarrierClockLifts (prefixModel B) :=
  carrierClockLifts_of_split (prefixModel B) (splitCarrier B)

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixProductBinderSections (positiveSite)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeCarrierClockCharacterization (lowerCartesian_of_carrierClockLifts)
open SignatureNativePiClockReindex (checkedMotions)

private abbrev strict (B : Context.{u}) : SignatureNativeCheckedPositivePi.lowerCartesian (P := prefixModel B) :=
  lowerCartesian_of_carrierClockLifts (prefixModel B) (clockLifts B)

/-- The actual checked positive Π has full motion at every model of
    the concrete varying-index diagonal prefix. -/
def positiveMotions {host : Host.{u}} {scope : Scope.{u}} {site : Site (prefixModel B).paths scope}
    {domain bodySource : RawTerm} (selected : CodeRead host site domain)
    (body : Meaning host (positiveSite selected) bodySource) (motion : Motions body.endpoint) :
    Motions (SignatureNativeCheckedPositivePi.endpoint selected body (strict B)) :=
  checkedMotions selected body motion (strict B) (clockLifts B)

section Nonstationary

open BoundSides (CubeSub)
open SignatureNativeUniverseMappingPaths (literal unpack pack_unpack)

private abbrev booleanBase : Context.{0} := SignatureNativeGuardedCellCorners.onePoint.{1}
private abbrev booleanIndex : Model booleanBase :=
  (VertexLabelKernel.family Bool).reindex (⟨fun _ => (), fun _ _ => rfl⟩ : Map booleanBase Russell.terminalContext)
private abbrev booleanIdentity : Arrow booleanIndex booleanIndex := FamilyMap.identityFamily booleanIndex.family.projection

private def changingCube : booleanIndex.family.total.At 1 :=
  ⟨PUnit.unit, fun vertex => vertex 0⟩

private def namedBooleanMotion : (literal booleanIdentity).At 0 :=
  ⟨(booleanIndex.family.total.restrict changingCube (CubeSub.close false), changingCube),
    Subtype.ext (Prod.ext rfl rfl)⟩

/-- This genuine clock-lift prefix has a nonstationary native index
    motion even over the identity arrow, with both original endpoints
    represented by different Boolean labels. -/
theorem moving_index :
    ∃ point : ((prefixModel booleanBase).paths booleanIdentity).apex.family.total.At 0,
      (endpoint booleanIndex.family.total false).apply
          (((prefixModel booleanBase).paths booleanIdentity).indexLine.apply point) ≠
      (endpoint booleanIndex.family.total true).apply
          (((prefixModel booleanBase).paths booleanIdentity).indexLine.apply point) := by
  let point := (unpack booleanIdentity).apply namedBooleanMotion
  have reads : (motionLine booleanIdentity).apply point = changingCube := by
    change (trajectory booleanIdentity).line ((unpack booleanIdentity).apply namedBooleanMotion) = changingCube
    exact congrArg (fun req : (literal booleanIdentity).At 0 => req.val.2) (pack_unpack booleanIdentity namedBooleanMotion)
  refine ⟨point, ?_⟩
  change (endpoint booleanIndex.family.total false).apply ((motionLine booleanIdentity).apply point) ≠
    (endpoint booleanIndex.family.total true).apply ((motionLine booleanIdentity).apply point)
  rw [reads]
  intro same
  exact Bool.noConfusion (congrArg (fun value : booleanIndex.family.total.At 0 => value.2 Fin.elim0) same)

end Nonstationary

end
end NatCubical.Glue.Sections.SignatureNativeDiagonalCarrierClock
