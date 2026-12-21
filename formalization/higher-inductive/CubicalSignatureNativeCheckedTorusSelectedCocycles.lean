import CubicalSignatureSelectedCocycleComparison
import CubicalSignatureNativeCheckedTorusSelectedCotensorArrows

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedCocycles

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal fifth_mark_agrees)
open SignatureNativeCheckedTorusSelectedCotensor (native native_reads)
open SignatureNativeCheckedTorusFifthRoofCriterion (geometric geometricMarks selectedLift)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentCotensor (model)
open SignatureSelectedCocycleComparison
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open GuardedCarrierReflection
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev S := fifth site host converts
private abbrev C := geometric site
private abbrev view := @fifthGlobal K P scope site host (@converts)
private abbrev weak := @SignatureNativeCheckedTorusRecordedArrows.Native.Marked K P scope site host (@converts)
private abbrev marked := @geometricMarks K P scope site
private abbrev agrees := @fifth_mark_agrees K P scope site host (@converts)
private abbrev strict := @selectedLift K P scope site host (@converts)
private abbrev attached := attachment site.input Globular.{u}

variable (X Y : (S site host converts).Obj)

private abbrev target (rank : Nat) := @native K P scope site host (@converts) rank Y

abbrev original (rank : Nat) := @Original (S site host converts) (weak site host converts) X
  (target site host converts Y rank)

abbrev selected (rank : Nat) := @Geometric (S site host converts) (C site) (view site host converts)
  (marked site) X (target site host converts Y rank)

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.fifthGlobal

/-- The original WithHorns roofs render as geometric roofs with their chosen apex labels. -/
abbrev render (rank : Nat) : Functor (original site host converts X Y rank) (selected site host converts X Y rank) :=
  @SignatureSelectedCocycleComparison.render (S site host converts) (C site) (view site host converts)
    (marked site) (weak site host converts) (agrees site host converts) X (target site host converts Y rank)

/-- Read both geometric refinement triangles back into the original category. -/
abbrev read (rank : Nat) : Functor (selected site host converts X Y rank) (original site host converts X Y rank) :=
  @SignatureSelectedCocycleComparison.read (S site host converts) (C site) (view site host converts)
    (marked site) (weak site host converts) (agrees site host converts) (strict site host converts)
    X (target site host converts Y rank)

abbrev render_then_read (rank : Nat) :=
  @SignatureSelectedCocycleComparison.render_then_read (S site host converts) (C site) (view site host converts)
    (marked site) (weak site host converts) (agrees site host converts) (strict site host converts)
    X (target site host converts Y rank)

abbrev read_then_render (rank : Nat) :=
  @SignatureSelectedCocycleComparison.read_then_render (S site host converts) (C site) (view site host converts)
    (marked site) (weak site host converts) (agrees site host converts) (strict site host converts)
    X (target site host converts Y rank)

private abbrev geometricTarget (rank : Nat) : (C site).Obj :=
  model (attached site) ((view site host converts).obj Y) rank

abbrev ambient (rank : Nat) := Cocycle.category (D := C site) (marked site)
  ((view site host converts).obj X) (geometricTarget site host converts Y rank)

/-- The right leg is named at the literal full geometric cotensor of Y. -/
abbrev forget (rank : Nat) : Functor (selected site host converts X Y rank) (ambient site host converts X Y rank) :=
  @forgetAt (S site host converts) (C site) (view site host converts) (marked site)
    X (target site host converts Y rank) ((view site host converts).obj X)
    (geometricTarget site host converts Y rank) rfl (@native_reads K P scope site host (@converts) rank Y)

/-- Every ambient roof at the cotensor with a chosen apex equality is readable. -/
abbrev label (rank : Nat) :=
  @labelAt (S site host converts) (C site) (view site host converts) (marked site)
    X (target site host converts Y rank) ((view site host converts).obj X)
    (geometricTarget site host converts Y rank) rfl (@native_reads K P scope site host (@converts) rank Y)

abbrev forget_label (rank : Nat) :=
  @forgetAt_labelAt (S site host converts) (C site) (view site host converts) (marked site)
    X (target site host converts Y rank) ((view site host converts).obj X)
    (geometricTarget site host converts Y rank) rfl (@native_reads K P scope site host (@converts) rank Y)

/-- The exact comparison holds in every cubical rank and simplicial degree. -/
abbrev renderChain (rank : Nat) {degree : Nat} :=
  @SignatureSelectedCocycleComparison.renderChain (S site host converts) (C site) (view site host converts)
    (marked site) (weak site host converts) (agrees site host converts) X (target site host converts Y rank) degree

abbrev readChain (rank : Nat) {degree : Nat} :=
  @SignatureSelectedCocycleComparison.readChain (S site host converts) (C site) (view site host converts)
    (marked site) (weak site host converts) (agrees site host converts) (strict site host converts)
    X (target site host converts Y rank) degree

abbrev read_render_chain (rank : Nat) {degree : Nat} :=
  @SignatureSelectedCocycleComparison.read_render_chain (S site host converts) (C site) (view site host converts)
    (marked site) (weak site host converts) (agrees site host converts) (strict site host converts)
    X (target site host converts Y rank) degree

abbrev render_read_chain (rank : Nat) {degree : Nat} :=
  @SignatureSelectedCocycleComparison.render_read_chain (S site host converts) (C site) (view site host converts)
    (marked site) (weak site host converts) (agrees site host converts) (strict site host converts)
    X (target site host converts Y rank) degree

variable {rank next : Nat}

private abbrev restrictArrow (sub : CubeSub rank next) :=
  @SignatureNativeCheckedTorusSelectedCotensorArrows.restrict K P scope site host (@converts) Y rank next sub

abbrev restrictOriginal (sub : CubeSub rank next) :
    Functor (original site host converts X Y rank) (original site host converts X Y next) :=
  @post (S site host converts) (weak site host converts) X (target site host converts Y rank)
    (target site host converts Y next) (restrictArrow site host converts Y sub)

abbrev restrictSelected (sub : CubeSub rank next) :
    Functor (selected site host converts X Y rank) (selected site host converts X Y next) :=
  @post (Image (view site host converts)) (@ImageMark (S site host converts) (C site) (view site host converts) (marked site))
    X (target site host converts Y rank) (target site host converts Y next)
    ((view site host converts).map (restrictArrow site host converts Y sub))

/-- Cubical parameter substitution commutes with rendering the entire roof category. -/
abbrev render_restrict (sub : CubeSub rank next) :=
  @render_post (S site host converts) (C site) (view site host converts) (marked site) (weak site host converts)
    (agrees site host converts) X (target site host converts Y rank) (target site host converts Y next)
    (restrictArrow site host converts Y sub)

private abbrev restrictGeom (sub : CubeSub rank next) :=
  @SignatureNativeSmallAttachmentCotensor.restrict K P site.input (attached site)
    ((view site host converts).obj Y) rank next sub

abbrev restrictAmbient (sub : CubeSub rank next) :
    Functor (ambient site host converts X Y rank) (ambient site host converts X Y next) :=
  @post (C site) (marked site) ((view site host converts).obj X) (geometricTarget site host converts Y rank)
    (geometricTarget site host converts Y next) (restrictGeom site host converts Y sub)

/-- Forgetting labels commutes with restriction at the literal geometric cotensor. -/
abbrev forget_restrict (sub : CubeSub rank next) :=
  @forgetAt_post (S site host converts) (C site) (view site host converts) (marked site) X
    (target site host converts Y rank) ((view site host converts).obj X) (geometricTarget site host converts Y rank)
    rfl (@native_reads K P scope site host (@converts) rank Y)
    (target site host converts Y next) (geometricTarget site host converts Y next)
    (@native_reads K P scope site host (@converts) next Y)
    ((view site host converts).map (restrictArrow site host converts Y sub))
    (restrictGeom site host converts Y sub)
    (@SignatureNativeCheckedTorusSelectedCotensorArrows.restrict_reads K P scope site host (@converts) Y rank next sub)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedCocycles
