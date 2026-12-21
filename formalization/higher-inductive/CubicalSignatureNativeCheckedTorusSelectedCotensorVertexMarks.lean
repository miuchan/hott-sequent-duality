import CubicalSignatureNativeSmallAttachmentCotensorVertexMarks
import CubicalSignatureNativeCheckedTorusSelectedCotensorArrows

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedCotensorVertexMarks

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal fifth_mark_agrees)
open SignatureNativeCheckedTorusSelectedCotensor (native native_reads)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentCotensor (model)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section

private theorem mark_reindex {B : Context.{u}} {P : Prefix B} {arity : SignatureNativePrefixExpressions.Shape P.paths}
    {attached : Attachment arity} {X Y X' Y' : Model attached} (source : X = X') (target : Y = Y')
    (arrow : Arrow X Y) (read : Arrow X' Y')
    (same : read = MarkedComma.castArrow (A := category attached) source target arrow)
    (marked : Marked attached arrow) : Marked attached read := by
  cases source
  cases target
  cases same
  exact marked

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev attached := attachment site.input Globular.{u}
private abbrev S := fifth site host converts
private abbrev view := @fifthGlobal K P scope site host (@converts)

variable (Y : (S site host converts).Obj)

private abbrev N (rank : Nat) := @native K P scope site host (@converts) rank Y
private abbrev fixed := (view site host converts).obj Y
private abbrev G (rank : Nat) := model (attached site) (fixed site host converts Y) rank
private abbrev reads (rank : Nat) := @native_reads K P scope site host (@converts) rank Y

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.fifthGlobal

private abbrev original {rank : Nat} (vertex : CubeSub rank 0) :=
  @SignatureNativeCheckedTorusSelectedCotensorArrows.evaluate K P scope site host (@converts) Y rank vertex

/-- The rendered original evaluation has the actual marked matching lift. -/
abbrev evaluate_rendered_marked {rank : Nat} (vertex : CubeSub rank 0) :=
  @mark_reindex K P site.input (attached site) (G site host converts Y rank) (fixed site host converts Y)
    ((view site host converts).obj (N site host converts Y rank)) (fixed site host converts Y)
    (reads site host converts Y rank).symm rfl
    (@SignatureNativeSmallAttachmentCotensor.evaluate K P site.input (attached site)
      (fixed site host converts Y) rank vertex)
    ((view site host converts).map (@original K P scope site host (@converts) Y rank vertex))
    (@SignatureNativeCheckedTorusSelectedCotensorArrows.evaluate_reads K P scope site host (@converts) Y rank vertex)
    (@SignatureNativeSmallAttachmentCotensor.evaluate_marked K P site.input (attached site)
      (fixed site host converts Y) rank vertex)

/-- The strict evaluation is marked in the original five-declaration category. -/
abbrev evaluate_marked {rank : Nat} (vertex : CubeSub rank 0) :=
  (@fifth_mark_agrees K P scope site host (@converts) (N site host converts Y rank) Y
    (@original K P scope site host (@converts) Y rank vertex)).mp
      (@evaluate_rendered_marked K P scope site host (@converts) Y rank vertex)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedCotensorVertexMarks
