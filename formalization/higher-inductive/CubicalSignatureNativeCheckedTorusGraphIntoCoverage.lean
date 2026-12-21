import CubicalSignatureNativeCheckedTorusGraphIntoChart

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphIntoCoverage

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusGraphGeometry (anchorOld targetOld)
open SignatureNativeCheckedTorusGraphIntoChart
  (sourceBase targetBase lexicalBase indices anchor_display factor_display)
open SignatureNativeCheckedTorusGraphCharts (base_surjective base_injective)
open SignatureNativeRelativeKanSmallness (Small)

universe u
noncomputable section

private theorem onto_from_square {A B C : Context.{u}} {d : Nat}
    (source : Map A C) (target : Map B C) (move : Map A B)
    (same : source = move.thenMap target)
    (onto : Function.Surjective (@source.apply d)) (faithful : Function.Injective (@target.apply d)) :
    Function.Surjective (@move.apply d) := by
  intro point
  obtain ⟨earlier, reads⟩ := onto (target.apply point)
  exact ⟨earlier, faithful ((congrArg (fun (m : Map A C) => m.apply earlier) same).symm.trans reads)⟩

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev D := @diagram K P scope site host converts
private abbrev view := @global K P scope site host converts

variable {X Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y)
  (smallX : Small.{u} ((view site host converts).obj X).total)
  (smallY : Small.{u} ((view site host converts).obj Y).total)

private abbrev source_onto (d : Nat) :=
  base_surjective site host converts (anchorOld site host converts f smallX smallY)
    (anchor_display site host converts f smallX smallY) d

private abbrev target_monic (d : Nat) :=
  base_injective site host converts (targetOld site host converts f smallX smallY)
    (factor_display site host converts f smallX smallY) d

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

/-- Reading the outgoing earlier arrow covers every exterior cube of
    its actual completion scope. Both charts have the same exact
    original arity on the geometric side. -/
abbrev covers (d : Nat) :=
  @onto_from_square
    ((D site host converts).object (anchorOld site host converts f smallX smallY)).scope.total
    ((D site host converts).object (targetOld site host converts f smallX smallY)).scope.total
    (site.input.space ((view site host converts).obj X).old) d
    (sourceBase site host converts f smallX smallY)
    (targetBase site host converts f smallX smallY) (lexicalBase site host converts f smallX smallY)
    (@indices K P scope site host converts X Y f smallX smallY)
    (source_onto site host converts f smallX smallY d) (target_monic site host converts f smallX smallY d)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphIntoCoverage
