import CubicalSignatureNativeCheckedTorusPathMatching
import CubicalSignatureNativeCheckedTorusRoofRetag
import CubicalSignatureNativeCheckedTorusConnectorReselection

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusChartRetag

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (familyArrow)
open SignatureNativeCheckedTorusWedge (readArrow writeArrow write_read_map)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusPathMatching (displayIso display_projects display_square)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusHornReplacement (Q)
open SignatureNativeCheckedTorusConnectorReselection (Chart)
open SignatureNativeJointMappingPathFactorization (Apex forget)
open SignatureNativeJointRefinementConnector (left right)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofRetag (recover_selected nativeLeg)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u v w

noncomputable section

section Transport

variable {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C)
  {A X Y : C.Obj} {source target : Context.{u}} (same : X = Y)

def retag (chart : Iso target (D.object X).E) : Iso target (D.object Y).E :=
  same ▸ chart

theorem square
    (srcChart : Iso source (D.object A).E) (dstChart : Iso target (D.object X).E)
    (move : Map source target) (f : C.Hom A X)
    (commutes : move.thenMap dstChart.forward = srcChart.forward.thenMap (D.family f).value) :
    move.thenMap (retag D same dstChart).forward =
      srcChart.forward.thenMap (D.family (cast (congrArg (C.Hom A) same) f)).value := by
  cases same
  exact commutes

end Transport

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option maxHeartbeats 1100000

private abbrev D := @diagram K P scope site host converts
private abbrev applied := attachment site.input Globular.{u}
private abbrev target (X : RecordedModel (D site host converts)) := (@global K P scope site host converts).obj X

/-- Read the exact geometric display in its recovered lexical chart. -/
abbrev recoveredIso (Z : Model (applied site)) :
    Iso Z.total ((D site host converts).object (recovered site host converts Z)).E :=
  displayIso site host converts Z

theorem projection_reads (Z : Model (applied site)) :
    (recoveredIso site host converts Z).forward.thenMap
      ((D site host converts).object (recovered site host converts Z)).projection = Z.project :=
  display_projects site host converts Z

/-- Read the geometric chart of an already selected name at its actual
    original lexical model, rather than at a fresh recovered index. -/
def recordedIso (X : RecordedModel (D site host converts)) :
    Iso (target site host converts X).total ((D site host converts).object X.old).E :=
  retag (D site host converts) (recover_selected site host converts X)
    (recoveredIso site host converts (target site host converts X))

variable {Z : Model (applied site)} {X : RecordedModel (D site host converts)}
  (f : Arrow Z (target site host converts X))

private abbrev lexicalLeg : (installed site host converts).models.Hom
    (recovered site host converts Z) X.old :=
  @nativeLeg K P scope site host converts Z X f

/-- Retagging the selected target retains the entire strict square
    between geometric and lexical display maps. -/
theorem leg_reads :
    f.value.thenMap (recordedIso site host converts X).forward =
      (recoveredIso site host converts Z).forward.thenMap
        ((D site host converts).family (X := recovered site host converts Z) (Y := X.old) (lexicalLeg site host converts f)).value :=
  square (D site host converts) (recover_selected site host converts X) (recoveredIso site host converts Z)
    (recoveredIso site host converts (target site host converts X)) f.value
    (checkedArrow site host converts f) (display_square site host converts f)

/-- Prefix arrows are determined by the unchanged strict display map.
    The point and the two name equations are proof fields. -/
theorem prefix_arrow_eq {X Y : (installed site host converts).models.Obj}
    {first next : (installed site host converts).models.Hom X Y}
    (same : familyArrow site host converts first = familyArrow site host converts next) : first = next := by
  have sameWedge : readArrow site host converts first = readArrow site host converts next :=
    Arrow.ext (congrArg (fun f => f.old) same) (congrArg (fun f => f.value.value) same)
  exact eq_of_heq ((write_read_map site host converts first).symm.trans
    ((heq_of_eq (congrArg (writeArrow site host converts) sameWedge)).trans
      (write_read_map site host converts next)))

section RawConnector

private def composeIso {A B C : Context.{u}} (first : Iso A B) (next : Iso B C) : Iso A C where
  forward := first.forward.thenMap next.forward
  backward := next.backward.thenMap first.backward
  backward_forward point := (congrArg first.backward.apply (next.backward_forward (first.forward.apply point))).trans
    (first.backward_forward point)
  forward_backward point := (congrArg next.forward.apply (first.forward_backward (next.backward.apply point))).trans
    (next.forward_backward point)

private theorem read_back {A B C : Context.{u}} (chart : Iso A B)
    {raw : Map A C} {lexical : Map B C} (over : chart.forward.thenMap lexical = raw) :
    chart.backward.thenMap raw = lexical :=
  Map.equal_of_apply_eq fun p =>
    (congrArg (fun map => map.apply (chart.backward.apply p)) over).symm.trans
      (congrArg lexical.apply (chart.forward_backward p))

variable {W : Model (applied site)} {A B : RecordedModel (D site host converts)}
  (toA : Arrow W (target site host converts A)) (toB : Arrow W (target site host converts B))
  {E₀ E₁ P₀ P₁ : Context.{u}} {over₀ : Map E₀ P₀} {over₁ : Map E₁ P₁}
  {base : Map P₀ P₁} (step : FamilyMap over₀ over₁ base)
  (source : Iso (Apex step) W.total)
  (first : Iso E₀ (target site host converts A).total)
  (next : Iso E₁ (target site host converts B).total)
  (arity : Map P₀ (Q ((D site host converts).object (recovered site host converts W))))
  (raw_arity : source.backward.thenMap (((forget step).thenMap over₀).thenMap arity) = W.project)
  (raw_first : source.backward.thenMap ((left step).value.thenMap first.forward) = toA.value)
  (raw_next : source.backward.thenMap ((right step).value.thenMap next.forward) = toB.value)

/-- Compose the original small-display isomorphisms with the recovered
    lexical charts of a connector. Each equality retains the raw map,
    including the two original fixed endpoint values. -/
def connectorChart :
    Chart (D site host converts) (X := A) (Y := B)
      (lexicalLeg site host converts toA) (lexicalLeg site host converts toB) step where
  source := composeIso source (recoveredIso site host converts W)
  first := composeIso first (recordedIso site host converts A)
  next := composeIso next (recordedIso site host converts B)
  arity := arity
  arity_reads :=
    (congrArg (recoveredIso site host converts W).backward.thenMap raw_arity).trans
      (read_back (recoveredIso site host converts W) (projection_reads site host converts W))
  first_reads :=
    (congrArg (fun map => ((recoveredIso site host converts W).backward.thenMap map).thenMap
      (recordedIso site host converts A).forward) raw_first).trans
      (read_back (recoveredIso site host converts W) (leg_reads site host converts toA).symm)
  next_reads :=
    (congrArg (fun map => ((recoveredIso site host converts W).backward.thenMap map).thenMap
      (recordedIso site host converts B).forward) raw_next).trans
      (read_back (recoveredIso site host converts W) (leg_reads site host converts toB).symm)

end RawConnector

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusChartRetag
