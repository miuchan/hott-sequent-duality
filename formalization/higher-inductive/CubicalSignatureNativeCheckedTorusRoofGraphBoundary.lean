import CubicalSignatureNativeCheckedTorusRoofGraphFunctor
import CubicalSignatureNativeCheckedTorusSelectedCotensorArrows

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofGraphBoundary

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusRoofGraphFunctor (postComparison graph_post)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  (small : ∀ M : P.models.Obj, Small.{u} (site.input.space M))

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.fifthGlobal
set_option backward.isDefEq.respectTransparency false

private abbrev attached := attachment site.input Globular.{u}

variable (X Y : (fifth site host converts).Obj)

private abbrev source := (@fifthGlobal K P scope site host converts).obj X
private abbrev target := (@fifthGlobal K P scope site host converts).obj Y

section Restriction

variable {rank degree : Nat} (sub : CubeSub rank degree)

private abbrev restrict := @SignatureNativeSmallAttachmentCotensor.restrict
  K P site.input (attached site) (target site host converts Y) rank degree sub

/-- The actual cotensor substitution gives a comparison of graph pushes on
    the entire ambient roof diagram at the two parameter ranks. -/
abbrev restrictComparison :=
  @postComparison K P scope site small (source site host converts X) _ _ (restrict site host converts Y sub)

/-- The original strict graph edge commutes with the cotensor substitution
    comparison before taking any quotient of refinements. -/
abbrev graph_restrict :=
  @graph_post K P scope site small (source site host converts X) _ _ (restrict site host converts Y sub)

end Restriction

section Evaluation

variable {rank : Nat} (vertex : CubeSub rank 0)

private abbrev evaluate := @SignatureNativeSmallAttachmentCotensor.evaluate
  K P site.input (attached site) (target site host converts Y) rank vertex

/-- Evaluate the whole graph diagram at the specified vertex of the actual
    cotensor, including either signed endpoint when the rank is one. -/
abbrev evaluateComparison :=
  @postComparison K P scope site small (source site host converts X) _ _ (evaluate site host converts Y vertex)

/-- Evaluation retains the original strict graph triangle. -/
abbrev graph_evaluate :=
  @graph_post K P scope site small (source site host converts X) _ _ (evaluate site host converts Y vertex)

end Evaluation

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofGraphBoundary
