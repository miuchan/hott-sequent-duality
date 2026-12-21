import CubicalSignatureNativeUniverseRoofs
import CubicalSignatureGuardedCarrierReflection
import CubicalSignatureNativePointedMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeUniverseEquivalenceRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeAlgebraMaps (IdentityField)
open SignatureNativeUniverseMappingPaths
  (literal triples model model_family pack unpack pack_unpack unpack_pack trajectory trajectory_last
    last nativeFirst nativeLast nativeGraph nativeGraph_last readTriples nameTriples)
open SignatureNativeUniverseRoofs (Arrow Marked Roof mappingPathRoof mappingPath_represents includeGraphs hypercovers components)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)
open OperationalHypercovers (Cocycle HypercoverSystem)

universe u v w

noncomputable section

section RelativePaths

variable {B : Context.{u}} {source target : Fibrant.{u+1,u} B} (f : Arrow source target)

set_option hygiene false in
local notation "T" => target.family.total

private def reverse {d : Nat} (line : (T).At (d+1)) : (T).At (d+1) :=
  (T).restrict line (reverseLineSub d)

private theorem reverse_over {d : Nat} (line : (T).At (d+1)) (base : B.At d)
    (over : target.family.projection.apply line = B.restrict base CubeSub.weaken) :
    target.family.projection.apply (reverse (target := target) line) = B.restrict base CubeSub.weaken := by
  unfold reverse
  rw [← target.family.projection.natural, over, B.compose, reverseLine_weaken]

private theorem end_over {d : Nat} (line : (T).At (d+1)) (base : B.At d)
    (over : target.family.projection.apply line = B.restrict base CubeSub.weaken) (side : Bool) :
    target.family.projection.apply ((T).restrict line (CubeSub.close side)) = base := by
  rw [← target.family.projection.natural, over, restrict_weaken_close]

/-- The right endpoint of the original relative mapping-path presentation. -/
def literalLast : Map (literal f) target.family.total where
  apply point := (T).restrict point.val.2 (CubeSub.close true)
  natural point sub := by
    change (T).restrict ((T).restrict point.val.2 (CubeSub.close true)) sub =
      (T).restrict ((T).restrict point.val.2 sub.lift) (CubeSub.close true)
    exact Box.end_restrict (context := T) point.val.2 sub true

private def literalFirst : Map (literal f) source.family.total :=
  ⟨fun point => point.val.1, fun _ _ => rfl⟩

private theorem literal_over {d : Nat} (point : (literal f).At d) :
    target.family.projection.apply point.val.2 = B.restrict point.val.1.1 CubeSub.weaken :=
  congrArg (fun value => value.val.2) point.property

private theorem literal_lower {d : Nat} (point : (literal f).At d) :
    (T).restrict point.val.2 (CubeSub.close false) = f.value.apply point.val.1 :=
  congrArg (fun value => value.val.1) point.property

private theorem literalLast_over {d : Nat} (point : (literal f).At d) :
    target.family.projection.apply ((literalLast f).apply point) = point.val.1.1 :=
  end_over point.val.2 point.val.1.1 (literal_over f point) true

/-- Reverse the selected fibre line so it starts at the image of the
chosen source member. Its actual external base stays constant. -/
def fibrePointToLiteral {d : Nat} {goal : (T).At d}
    (selected : Data.FibrePoint (data := Data.fullFibreData f) goal) : (literal f).At d := by
  refine ⟨(selected.piece, reverse selected.path), Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (restrict_reverseLine_close (T) selected.path false).trans selected.upper
  · have based := end_over selected.path (target.family.projection.apply goal) selected.pathAt true
    have same := based.symm.trans
      ((congrArg target.family.projection.apply selected.upper).trans (f.over selected.piece))
    exact (reverse_over selected.path (target.family.projection.apply goal) selected.pathAt).trans
      (congrArg (fun value => B.restrict value CubeSub.weaken) same)

theorem fibrePointToLiteral_last {d : Nat} {goal : (T).At d}
    (selected : Data.FibrePoint (data := Data.fullFibreData f) goal) :
    (literalLast f).apply (fibrePointToLiteral f selected) = goal :=
  (restrict_reverseLine_close (T) selected.path true).trans selected.lower

section Boundary

variable {d : Nat} {face : Extent d} (goal : (T).At d)
  (boundary : Partial (literal f) face) (liesOver : CubeLifting.OnCube (literalLast f) goal boundary)

private def relativeBoundary : Data.FibreBoundary (data := Data.fullFibreData f) goal face where
  piece := CubeLifting.mapPartial (literalFirst f) boundary
  path := {
    value sub active := reverse (boundary.value sub active).val.2
    natural sub next active after :=
      (restrict_reverseLine_lift (T) (boundary.value sub active).val.2 next).trans
        (congrArg reverse (congrArg (fun point => point.val.2) (boundary.natural sub next active after)))
    congruent same active after := congrArg reverse (congrArg (fun point => point.val.2) (boundary.congruent same active after)) }
  pathAt sub active := by
    let actual := boundary.value sub active
    have pointed : actual.val.1.1 = target.family.projection.apply ((T).restrict goal sub) :=
      (literalLast_over f actual).symm.trans (congrArg target.family.projection.apply (liesOver sub active))
    exact (reverse_over actual.val.2 actual.val.1.1 (literal_over f actual)).trans
      ((congrArg (fun base => B.restrict base CubeSub.weaken) pointed).trans
        ((congrArg (fun base => B.restrict base CubeSub.weaken) (target.family.projection.natural goal sub).symm).trans
          (B.compose (target.family.projection.apply goal) sub CubeSub.weaken)))
  lower sub active :=
    (restrict_reverseLine_close (T) (boundary.value sub active).val.2 false).trans (liesOver sub active)
  upper sub active :=
    (restrict_reverseLine_close (T) (boundary.value sub active).val.2 true).trans
      (literal_lower f (boundary.value sub active))

private theorem relativeBoundary_pull {e : Nat} (sub : CubeSub d e)
    (reindexed : CubeLifting.OnCube (literalLast f) ((T).restrict goal sub) (boundary.pull sub)) :
    HEq ((relativeBoundary f goal boundary liesOver).pull sub)
      (relativeBoundary f ((T).restrict goal sub) (boundary.pull sub) reindexed) :=
  Data.FibreBoundary.heq_fields rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end Boundary

/-- Relative fibre extension fills the literal right endpoint by reversing
the chosen whole path. The specified original face data stay fixed. -/
def literalLastUniform (extension : Data.FibreExtension (data := Data.fullFibreData f) (cof := Cofibrations.original)) :
    UniformFillers (over := literalLast f) Cofibrations.original where
  lifts face allowed goal boundary liesOver := by
    let request := relativeBoundary f goal boundary liesOver
    let chosen := extension.extend goal face True.intro allowed request
    refine ⟨fibrePointToLiteral f chosen, fibrePointToLiteral_last f chosen, ?_⟩
    intro degree sub active
    apply Subtype.ext
    apply Prod.ext
    · exact extension.pieceBoundary goal face True.intro allowed request sub active
    · exact (restrict_reverseLine_lift (T) chosen.path sub).trans
        ((congrArg reverse (extension.pathBoundary goal face True.intro allowed request sub active)).trans
          (restrict_reverseLine_twice (T) (boundary.value sub active).val.2))
  natural allowed goal boundary liesOver sub reindexed := by
    let request := relativeBoundary f goal boundary liesOver
    let chosen := extension.extend goal _ True.intro allowed request
    let shifted := relativeBoundary f ((T).restrict goal sub) (boundary.pull sub) reindexed
    let next := extension.extend ((T).restrict goal sub) _ True.intro (Cofibrations.original.pull allowed sub) shifted
    have same := relativeBoundary_pull f goal boundary liesOver sub reindexed
    apply Subtype.ext
    apply Prod.ext
    · exact (extension.pieceNatural goal _ True.intro allowed request sub True.intro).trans
        (extension.piece_congr rfl rfl same True.intro True.intro _ _)
    · change (T).restrict (reverse chosen.path) sub.lift = reverse next.path
      exact (restrict_reverseLine_lift (T) chosen.path sub).trans
        (congrArg reverse ((extension.pathNatural goal _ True.intro allowed request sub True.intro).trans
          (extension.path_congr rfl rfl same True.intro True.intro _ _)))

end RelativePaths

section NativePaths

variable {B : Context.{u}} {source target : Fibrant.{u+1,u} B} (f : Arrow source target)

theorem literalLast_pack {d : Nat} (point : (triples f).family.total.At d) :
    (literalLast f).apply ((pack f).apply point) = (last f).value.apply point :=
  congrArg (fun arrow => arrow.value.apply point) (trajectory_last f)

theorem last_unpack {d : Nat} (point : (literal f).At d) :
    (last f).value.apply ((unpack f).apply point) = (literalLast f).apply point :=
  (literalLast_pack f ((unpack f).apply point)).symm.trans
    (congrArg (literalLast f).apply (pack_unpack f point))

/-- The actual compact right endpoint inherits the relative lift. -/
def lastUniform (extension : Data.FibreExtension (data := Data.fullFibreData f) (cof := Cofibrations.original)) :
    UniformFillers (over := (last f).value) Cofibrations.original :=
  UniformFillers.retract (larger := literalLast f) {
    intoDomain := pack f
    backDomain := unpack f
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := literalLast_pack f
    backSquare := last_unpack f
    domainCancel := unpack_pack f
    baseCancel := fun _ => rfl } (literalLastUniform f extension)

private def retagFamily {first next : Fibrant.{u+1,u} B} (same : first = next) : Arrow first next := by
  cases same
  exact FamilyMap.identityFamily first.family.projection

private theorem retag_cancel {first next : Fibrant.{u+1,u} B} (same : first = next) {d : Nat}
    (point : first.family.total.At d) :
    (retagFamily same.symm).value.apply ((retagFamily same).value.apply point) = point := by
  cases same
  rfl

/-- Uniform marking on the right leg of the existing small classified mapping-path model. -/
def nativeLastUniform (extension : Data.FibreExtension (data := Data.fullFibreData f) (cof := Cofibrations.original)) :
    UniformFillers (over := (nativeLast f).value) Cofibrations.original :=
  UniformFillers.retract (larger := (last f).value) {
    intoDomain := (readTriples f).value
    backDomain := (nameTriples f).value
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := fun point => congrArg (last f).value.apply (retag_cancel (model_family f).symm point)
    domainCancel := retag_cancel (model_family f)
    baseCancel := fun _ => rfl } (lastUniform f extension)

end NativePaths

section Roofs

open GuardedCarrierReflection (composeInverse)
open SignatureHypercoverLocalization (fraction inverts ofRoof)

variable {B : Context.{u}} {source target : Fibrant.{u+1,u} B}

/-- Both legs of this roof are the original legs of the existing
classified mapping path. The chosen relative extension marks the right leg. -/
def equivalenceRoof (equivalence : RelativeEquivalence source target) :
    {roof : Roof source target // Marked roof.right} :=
  ⟨mappingPathRoof equivalence.forward, ⟨nativeLastUniform equivalence.forward equivalence.fibreExtension⟩⟩

private def invertMarkedSpan {D : PrincipalMatching.SortCategory.{v,w}}
    {W : ∀ {X Y : D.Obj}, D.Hom X Y → Prop} (system : HypercoverSystem (D := D) W)
    {A C : D.Obj} (roof : Cocycle W A C) (rightMarked : W roof.right) :
    Inverse (E := SignatureHypercoverLocalization.category system) (ofRoof roof) := by
  let left := inverts system roof.left roof.cover
  let right := inverts system roof.right rightMarked
  let inverseLeft : Inverse (E := SignatureHypercoverLocalization.category system) left.inv :=
    ⟨(SignatureHypercoverLocalization.includeGraphs system).map roof.left, left.inv_forward, left.forward_inv⟩
  exact (fraction system roof).symm ▸ composeInverse inverseLeft right

private theorem inv_cast {D : PrincipalMatching.SortCategory.{v,w}} {A C : D.Obj}
    {old new : D.Hom A C} (same : old = new) (value : Inverse (E := D) old) :
    (same ▸ value : Inverse (E := D) new).inv = value.inv := by
  cases same
  rfl

/-- A roof whose two actual legs are marked is invertible in the fixed-base roof localization. -/
def invertRoof (roof : Roof source target) (rightMarked : Marked roof.right) :
    Inverse (E := components B) (ofRoof roof) :=
  invertMarkedSpan (hypercovers B) roof rightMarked

def reverseRoof (roof : Roof source target) (rightMarked : Marked roof.right) : Roof target source :=
  ⟨roof.apex, roof.right, roof.left, rightMarked⟩

theorem invertRoof_reads (roof : Roof source target) (rightMarked : Marked roof.right) :
    (invertRoof roof rightMarked).inv = ofRoof (reverseRoof roof rightMarked) := by
  unfold invertRoof invertMarkedSpan
  exact (inv_cast (fraction (hypercovers B) roof).symm _).trans
    (fraction (hypercovers B) (reverseRoof roof rightMarked)).symm

/-- The graph of the original forward map is represented by that exact double-marked roof. -/
def invertEquivalence (equivalence : RelativeEquivalence source target) :
    Inverse (E := components B) ((includeGraphs B).map equivalence.forward) :=
  (mappingPath_represents equivalence.forward).symm ▸
    invertRoof (equivalenceRoof equivalence).val (equivalenceRoof equivalence).property

def transportRoof (field : IdentityField.{u}) :
    {roof : Roof (field.endpoint false).family (field.endpoint true).family // Marked roof.right} :=
  equivalenceRoof field.transport

def transportInverse (field : IdentityField.{u}) :
    Inverse (E := components field.base) ((includeGraphs field.base).map field.transport.forward) :=
  invertEquivalence field.transport

theorem transportInverse_reads (field : IdentityField.{u}) :
    (transportInverse field).inv =
      ofRoof (reverseRoof (transportRoof field).val (transportRoof field).property) :=
  (inv_cast (mappingPath_represents field.transport.forward).symm _).trans
    (invertRoof_reads (transportRoof field).val (transportRoof field).property)

/-- The right leg applied to the original native graph computes transport
in the original named code line, with its literal endpoint names. -/
theorem transport_graph_decodes (field : IdentityField.{u}) {d : Nat}
    (member : (field.endpoint false).family.family.total.At d) :
    (Russell.decoded.reindexFamilyMap (field.line.endpoint true)).value.apply
      ((transportRoof field).val.right.value.apply ((nativeGraph field.transport.forward).value.apply member)) =
      Russell.decodedKan.lineForward (field.line.value member.1)
        ((Russell.decoded.reindexFamilyMap (field.line.endpoint false)).value.apply member)
        (((Russell.decoded.reindexFamilyMap (field.line.endpoint false)).over member).trans
          (field.line.end_at member.1 false).symm) := by
  have selected := congrArg (fun arrow : Arrow (field.endpoint false).family (field.endpoint true).family =>
    (Russell.decoded.reindexFamilyMap (field.line.endpoint true)).value.apply (arrow.value.apply member))
    (nativeGraph_last field.transport.forward)
  exact selected.trans (SignatureKaposiKovacsTerminalFields.equivalence_transports field.line member)

end Roofs

section Pointed

variable {B : Context.{u}} {source target : SignatureNativePointedRoofs.Model B}

/-- The same right-leg marking applies to the strictly pointed mapping path
of a coherent map, whose original point path is retained. -/
theorem pointedRightMarked (map : SignatureNativePointedMappingPaths.CoherentMap source target)
    (extension : Data.FibreExtension (data := Data.fullFibreData map.arrow) (cof := Cofibrations.original)) :
    SignatureNativePointedRoofs.Marked map.right :=
  ⟨nativeLastUniform map.arrow extension⟩

def invertPointedRoof (map : SignatureNativePointedMappingPaths.CoherentMap source target)
    (extension : Data.FibreExtension (data := Data.fullFibreData map.arrow) (cof := Cofibrations.original)) :
    Inverse (E := SignatureNativePointedRoofs.components B) (SignatureHypercoverLocalization.ofRoof map.toRoof) :=
  invertMarkedSpan (SignatureNativePointedRoofs.hypercovers B) map.toRoof (pointedRightMarked map extension)

end Pointed

end
end NatCubical.Glue.Sections.SignatureNativeUniverseEquivalenceRoofs
