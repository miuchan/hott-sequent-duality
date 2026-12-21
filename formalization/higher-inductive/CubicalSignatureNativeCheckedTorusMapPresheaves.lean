import CubicalSignatureNativeCheckedTorusCotensorMapComparison
import CubicalSignatureNativeCheckedTorusSelectedCotensorArrows
import CubicalSignatureNativeSmallAttachmentCotensorMaps
import CubicalSignatureAdaptiveCoverLifting

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMapPresheaves

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal)
open SignatureNativeCheckedTorusSelectedCotensor (native)
open SignatureNativeCheckedTorusCotensorMapComparison (read select read_select select_read read_post)
open SignatureNativeSmallAttachmentCotensor (model)
open SignatureNativeSmallAttachmentModels (category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u v w

noncomputable section

private def postcomposition {D : SortCategory.{v,w}} (source : D.Obj) (targets : Nat → D.Obj)
    (change : ∀ {d e}, CubeSub d e → D.Hom (targets d) (targets e))
    (id : ∀ d, change (CubeSub.identity : CubeSub d d) = D.id (targets d))
    (comp : ∀ {d e f} (first : CubeSub d e) (next : CubeSub e f),
      D.thenDo (change first) (change next) = change (first.thenDo next))
    (congruent : ∀ {d e} {first next : CubeSub d e}, CubeEquivalent first next → change first = change next) :
    Presheaf.{w} where
  At rank := D.Hom source (targets rank)
  restrict f sub := D.thenDo f (change sub)
  identity f := (congrArg (D.thenDo f) (id _)).trans (D.then_id f)
  compose f first next := (D.assoc _ _ _).trans (congrArg (D.thenDo f) (comp first next))
  congruent := by
    intro _ _ f first next same
    exact congrArg (D.thenDo f) (congruent (first := first) (next := next) same)

private def pointwiseIso {P : Presheaf.{v}} {Q : Presheaf.{w}} (forward : Map P Q)
    (backward : ∀ {d}, Q.At d → P.At d)
    (backward_forward : ∀ {d} (p : P.At d), backward (forward.apply p) = p)
    (forward_backward : ∀ {d} (q : Q.At d), forward.apply (backward q) = q) : Iso P Q where
  forward := forward
  backward := ⟨backward, fun q sub =>
    ((congrArg backward ((congrArg (fun point => Q.restrict point sub) (forward_backward q)).symm.trans
      (forward.natural (backward q) sub))).trans (backward_forward (P.restrict (backward q) sub))).symm⟩
  backward_forward := backward_forward
  forward_backward := forward_backward

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.fifthGlobal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev S := @fifth K P scope site host converts
private abbrev shape := attachment site.input Globular.{u}
private abbrev C := category (shape site)
private abbrev view := @fifthGlobal K P scope site host converts

variable (A B : (S site host converts).Obj)

/-- The strict original native maps into all selected cotensors of the target. -/
abbrev nativeMaps :=
  @postcomposition (S site host converts) A (fun rank => @native K P scope site host converts rank B)
    (fun {_ _} sub => SignatureNativeCheckedTorusSelectedCotensorArrows.restrict site host converts B sub)
    (SignatureNativeCheckedTorusSelectedCotensorArrows.restrict_id site host converts B)
    (fun {_ _ _} first next => SignatureNativeCheckedTorusSelectedCotensorArrows.restrict_comp site host converts B first next)
    (fun {_ _ _ _} same => SignatureNativeCheckedTorusSelectedCotensorArrows.restrict_congruent site host converts B same)

/-- The strict geometric maps into all literal cotensors of the target. -/
abbrev geometricMaps :=
  let target := (view site host converts).obj B
  @postcomposition (C site) ((view site host converts).obj A) (model (shape site) target)
    (fun {_ _} sub => SignatureNativeSmallAttachmentCotensor.restrict (shape site) target sub)
    (fun d => @SignatureNativeSmallAttachmentCotensor.restrict_id K P site.input (shape site) target d)
    (fun {_ _ _} first next => SignatureNativeSmallAttachmentCotensor.restrict_comp (shape site) target first next)
    (fun {_ _ _ _} same => SignatureNativeSmallAttachmentCotensor.restrict_congruent (shape site) target same)

private def readMaps : Map (nativeMaps site host converts A B) (geometricMaps site host converts A B) where
  apply := fun {rank} f => read site host converts A B rank f
  natural := fun {d e} f sub =>
    (read_post site host converts A B d e f
      (SignatureNativeCheckedTorusSelectedCotensorArrows.restrict site host converts B sub)
      (SignatureNativeSmallAttachmentCotensor.restrict (shape site) ((view site host converts).obj B) sub)
      (SignatureNativeCheckedTorusSelectedCotensorArrows.restrict_reads site host converts B sub)).symm

/-- The two strict mapping presheaves agree in every cubical degree,
    including all identifications and substitutions of exterior cubes. -/
def comparison : Iso (nativeMaps site host converts A B) (geometricMaps site host converts A B) :=
  pointwiseIso (readMaps site host converts A B)
    (fun {rank} f => select site host converts A B rank f)
    (fun {rank} f => select_read site host converts A B rank f)
    (fun {rank} f => read_select site host converts A B rank f)

variable {Arity : Presheaf.{v}} {Base : Presheaf.{w}} {over : Map (nativeMaps site host converts A B) Arity}
  (line : PathLine Base over)

/-- Relative paths of strict maps retain their chosen endpoints under the
    same comparison, at every exterior cube. -/
abbrev relativePaths := (comparison site host converts A B).pathIso line

theorem relativePaths_value {d : Nat} (member : line.displayed.total.At d) :
    ((relativePaths site host converts A B line).forward.apply member).2.value =
      (comparison site host converts A B).forward.apply member.2.value :=
  (comparison site host converts A B).pathIso_value line member

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMapPresheaves
