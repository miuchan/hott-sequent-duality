import CubicalSignatureNativeAttachmentAnchoredFactor
import CubicalSignatureNativePreservingPathFactorization

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentPreservationReflection

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeSmallAttachmentModels (Attachment Arrow Marked Model)
open SignatureNativePreservingPathFactorization (compose_keeps)
open SignatureNativeAttachmentAnchoredFactor
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}

/-- A relative matching cover covers the entire displayed family when the
    earlier arity map is surjective. -/
theorem surjective_of_marked {X Y : Model attached} (f : Arrow X Y)
    (mark : Marked attached f) (arityOnto : ∀ d, Function.Surjective (@(arity.change f.old).apply d))
    (d : Nat) : Function.Surjective (@f.value.apply d) := by
  let contract := (Classical.choice mark.2).contractedFibres
  intro target
  obtain ⟨base, covers⟩ := arityOnto d (Y.project.apply target)
  let request := (⟨(target, base), covers⟩ : (SignatureNativePrefixUniverseModels.matchingTarget f.display).At d)
  exact ⟨contract.centre.apply request, congrArg (fun point => point.val.1) (contract.sectionAt request)⟩

private theorem boxes_then {X Y Z : Model attached} (f : Arrow X Y) (g : Arrow Y Z)
    {d : Nat} (box : Box X.project d) :
    (f.display.value.thenFamily g.display.value).mapBox box = (f.thenDo g).display.value.mapBox box :=
  Box.ext_components (congrArg (fun map => map.apply box.parameter) (arity.change_comp f.old g.old).symm)
    rfl rfl (fun _ _ _ => rfl)

/-- The original chosen operation can be recovered after precomposition
    by a chosen-preserving, degreewise surjective displayed map. -/
theorem cancel_left {X Y Z : Model attached} (f : Arrow X Y) (g : Arrow Y Z)
    (onto : ∀ d, Function.Surjective (@f.value.apply d))
    (first : f.display.value.Preserves X.family.kan Y.family.kan)
    (composite : (f.thenDo g).display.value.Preserves X.family.kan Z.family.kan) :
    g.display.value.Preserves Y.family.kan Z.family.kan := by
  apply FamilyMap.Preserves.cancel_surjective_left onto first
  intro d box allowed
  exact (composite box allowed).trans (Z.family.kan.compose_equal (boxes_then f g box).symm allowed allowed)

/-- A strict naturality square whose upper edge and two vertical maps
    preserve the operations reflects preservation along the lower edge
    if the source vertical map covers every displayed cube. -/
theorem reflects_square {A B X Y : Model attached} (source : Arrow A X) (target : Arrow B Y)
    (upper : Arrow A B) (lower : Arrow X Y) (square : upper.thenDo target = source.thenDo lower)
    (onto : ∀ d, Function.Surjective (@source.value.apply d))
    (keepSource : source.display.value.Preserves A.family.kan X.family.kan)
    (keepTarget : target.display.value.Preserves B.family.kan Y.family.kan)
    (keepUpper : upper.display.value.Preserves A.family.kan B.family.kan) :
    lower.display.value.Preserves X.family.kan Y.family.kan := by
  have keeps : (source.thenDo lower).display.value.Preserves A.family.kan Y.family.kan := by
    rw [← square]
    exact compose_keeps attached keepUpper keepTarget
  intro d box allowed
  exact cancel_left source lower onto keepSource keeps box allowed

variable {X Y : Model attached} (f : Arrow X Y) (smallX : Small.{u} X.total) (smallY : Small.{u} Y.total)
  (name : FamilyMap (attached.project X.old) (anchorFamily f smallX smallY).family.projection
    (Map.identityMap (arity.space X.old)))
  (reads : name.value.thenMap (anchorMap f smallX smallY).value = X.name.value)

include reads in
/-- If the strict bridge between the two canonical graph roofs preserves
    chosen Kan, the original arrow already preserves chosen Kan. -/
theorem graph_bridge_reflects
    (keeps : (into f smallX smallY name).display.value.Preserves
      (anchor f smallX smallY name).family.kan (model f smallX smallY name).family.kan) :
    f.display.value.Preserves X.family.kan Y.family.kan := by
  let first := anchorLeft f smallX smallY name reads
  have baseOnto (d : Nat) : Function.Surjective (@(arity.change first.old).apply d) := by
    change Function.Surjective (@(arity.change (P.models.id X.old)).apply d)
    rw [arity.change_id]
    exact fun point => ⟨point, rfl⟩
  intro d box allowed
  exact reflects_square first (right f smallX smallY name reads) (into f smallX smallY name) f
    (into_right f smallX smallY name reads) (surjective_of_marked first (anchor_marked f smallX smallY name reads) baseOnto)
    (anchor_preserves f smallX smallY name reads) (right_preserves f smallX smallY name reads) keeps box allowed

/-- Preservation of the chosen operations makes the two exact graph
    comparisons compatible with all displayed Kan boxes. -/
theorem graph_bridge_preserves
    (keeps : f.display.value.Preserves X.family.kan Y.family.kan) :
    (into f smallX smallY name).display.value.Preserves
      (anchor f smallX smallY name).family.kan (model f smallX smallY name).family.kan := by
  intro d box allowed
  let map := intoMap f smallX smallY
  let ancestral := (anchorMap f smallX smallY).mapBox box
  have read := FamilyMap.Preserves.filling f.display.value keeps
    (fun d => Extent.newest_allowed d false) ancestral allowed
  have works := SignatureNativeKanGraphFactorization.nativeAnchorInto_compose
    f.display.value X.family.kan Y.family.kan smallX smallY box allowed read
  have same : map.mapBox box = (into f smallX smallY name).display.value.mapBox box :=
    Box.ext_components (congrArg (fun map => map.apply box.parameter) (arity.change_id X.old)).symm
      rfl rfl (fun _ _ _ => rfl)
  exact works.trans ((model f smallX smallY name).family.kan.compose_equal same allowed allowed)

include reads in
/-- Exact characterization of when the canonical strict bridge is itself
    an arrow in the chosen-Kan preserving category. -/
theorem graph_bridge_iff :
    (into f smallX smallY name).display.value.Preserves
        (anchor f smallX smallY name).family.kan (model f smallX smallY name).family.kan ↔
      f.display.value.Preserves X.family.kan Y.family.kan :=
  ⟨graph_bridge_reflects f smallX smallY name reads, graph_bridge_preserves f smallX smallY name⟩

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentPreservationReflection
