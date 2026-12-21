import CubicalSignatureNativeSmallAttachmentCotensorKan
import CubicalSignatureNativeCheckedTorusSelectedCotensorArrows

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedCotensorKan

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal)
open SignatureNativeCheckedTorusSelectedCotensor (native native_reads)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentCotensor (model)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section

private abbrev PreservesKan {B : Context.{u}} {P : Prefix B} {arity : SignatureNativePrefixExpressions.Shape P.paths}
    {attached : Attachment arity} {X Y : Model attached} (f : Arrow X Y) :=
  f.display.value.Preserves X.family.kan Y.family.kan

private theorem preserves_retag {B : Context.{u}} {P : Prefix B} {arity : SignatureNativePrefixExpressions.Shape P.paths}
    {attached : Attachment arity} {X Y X' Y' : Model attached} (source : X = X') (target : Y = Y')
    (arrow : Arrow X Y) (read : Arrow X' Y')
    (same : read = MarkedComma.castArrow (A := category attached) source target arrow)
    (keeps : PreservesKan arrow) : PreservesKan read := by
  cases source
  cases target
  cases same
  intro d box allowed
  exact keeps box allowed

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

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

/-- The original strict vertex evaluation preserves exactly the chosen
    displayed Kan operation after rendering to the native model. -/
abbrev evaluate_kan {rank : Nat} (vertex : CubeSub rank 0) :=
  @preserves_retag K P site.input (attached site) (G site host converts Y rank) (fixed site host converts Y)
    ((view site host converts).obj (N site host converts Y rank)) (fixed site host converts Y)
    (reads site host converts Y rank).symm rfl
    (@SignatureNativeSmallAttachmentCotensor.evaluate K P site.input (attached site)
      (fixed site host converts Y) rank vertex)
    ((view site host converts).map (@SignatureNativeCheckedTorusSelectedCotensorArrows.evaluate K P scope
      site host (@converts) Y rank vertex))
    (@SignatureNativeCheckedTorusSelectedCotensorArrows.evaluate_reads K P scope site host (@converts) Y rank vertex)
    (@SignatureNativeSmallAttachmentCotensor.evaluate_kan rank K P site.input (attached site)
      (fixed site host converts Y) vertex)

/-- Every original strict cubical restriction preserves that operation over
    the two actual selected cotensors. -/
abbrev restrict_kan {rank degree : Nat} (sub : CubeSub rank degree) :=
  @preserves_retag K P site.input (attached site) (G site host converts Y rank) (G site host converts Y degree)
    ((view site host converts).obj (N site host converts Y rank))
    ((view site host converts).obj (N site host converts Y degree))
    (reads site host converts Y rank).symm (reads site host converts Y degree).symm
    (@SignatureNativeSmallAttachmentCotensor.restrict K P site.input (attached site)
      (fixed site host converts Y) rank degree sub)
    ((view site host converts).map (@SignatureNativeCheckedTorusSelectedCotensorArrows.restrict K P scope
      site host (@converts) Y rank degree sub))
    (@SignatureNativeCheckedTorusSelectedCotensorArrows.restrict_reads K P scope site host (@converts) Y rank degree sub)
    (@SignatureNativeSmallAttachmentCotensor.restrict_kan rank degree K P site.input (attached site)
      (fixed site host converts Y) sub)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedCotensorKan
