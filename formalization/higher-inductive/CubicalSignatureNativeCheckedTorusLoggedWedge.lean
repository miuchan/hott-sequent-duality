import CubicalSignatureNativeCheckedTorusAnchorNameReadback

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedWedge

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusAnchorNameReadback (localObject physical lexical_original_reads)
open SignatureNativeCheckedTorusRoofRetag (original)
open SignatureNativeCheckedTorusWedgeAgreement (lexical_seed)
open SignatureNativeTorusCheckedHornNames (wedgeMap)
open SignatureNativeCheckedTorusHornReplacement (atQ wedgeIn)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativePrefixRelativeMapSpaces (Product)

universe u

noncomputable section

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) (W : Model (attachment site.input Globular.{u}))

private abbrev checker := localObject site host converts W
private def swap {A C : Context.{u}} : Map (Product A C) (Product C A) := ⟨Prod.swap, fun _ _ => rfl⟩

/-- The recovered lexical wedge reads exactly the geometric
    restriction of the original whole name. -/
theorem read_wedge : (wedgeMap (checker site host converts W).reader).thenMap (physical site host converts W).forward =
    (atQ (checker site host converts W) wedgeIn).thenMap (swap.thenMap W.name.value) := by
  have exactWedge : (atQ (checker site host converts W) wedgeIn).thenMap (original site host converts W).map.value =
      wedgeMap (checker site host converts W).reader :=
    ((original site host converts W).wedge).trans (lexical_seed (checker site host converts W).reader)
  exact (congrArg (fun m => m.thenMap (physical site host converts W).forward) exactWedge).symm.trans
    (congrArg ((atQ (checker site host converts W) wedgeIn).thenMap) (lexical_original_reads site host converts W))


/-- Pointwise wedge reading with an explicit comparison of the
    recovered and geometric arity values. -/
theorem read_wedge_at {d : Nat} (tick : Wedge.{u}.At d)
    (localPoint : (checker site host converts W).scope.total.At d)
    (geometricPoint : (site.input.space W.old).At d) (same : HEq localPoint geometricPoint) :
    (physical site host converts W).forward.apply ((wedgeMap (checker site host converts W).reader).apply (tick, localPoint)) =
      W.name.value.apply (geometricPoint, wedgeIn.apply tick) := by
  have samePoint : localPoint = geometricPoint := eq_of_heq same
  have recorded := congrArg (fun map => map.apply (tick, localPoint)) (read_wedge site host converts W)
  exact recorded.trans (congrArg (fun point => W.name.value.apply (point, wedgeIn.apply tick)) samePoint)

theorem read_name_at {d : Nat} (point : Globular.{u}.At d)
    (localPoint : (checker site host converts W).scope.total.At d)
    (geometricPoint : (site.input.space W.old).At d) (same : HEq localPoint geometricPoint) :
    (physical site host converts W).forward.apply ((original site host converts W).map.value.apply (point, localPoint)) =
      W.name.value.apply (geometricPoint, point) := by
  have samePoint : localPoint = geometricPoint := eq_of_heq same
  have named := congrArg (fun map => map.apply (point, localPoint)) (lexical_original_reads site host converts W)
  exact named.trans (congrArg (fun p => W.name.value.apply (p, point)) samePoint)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedWedge
