import CubicalSignatureNativeCheckedTorusShapeKanBridge
import CubicalSignatureNativeJointMappingPathFactorization

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPathReification

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativeCheckedTorusShapeModels (forgetPrefix marked_prefix)
open SignatureNativeCheckedTorusShapeKanBridge
  (nameModel nameArrow nameArrow_preserves nameArrow_marked rawMatch checkedArrow preserves_horns)
open SignatureNativeJointMappingPathFactorization
  (Apex forget graph graph_forget graph_left graph_right matchLeft jointKan simultaneousKan
    simultaneous_left simultaneous_right refinedLeft refinedRight refinedLeftUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

private abbrev attached := attachment site.input Globular.{u}

variable {old left right : Model (attached site)} (f : Arrow old left) (g : Arrow old right)

private abbrev leftMap := f.display.value
private abbrev rightMap := g.display.value

variable (marked : Marked (attached site) f)

private abbrev uniformLeft : UniformFillers (over := matchLeft (leftMap site f)) Cofibrations.original :=
  Classical.choice marked.2

abbrev rawApex := Apex (rightMap site g)
abbrev rawProjection := (forget (rightMap site g)).thenMap old.project

variable (smallOld : Small.{u} old.total) (smallRight : Small.{u} right.total)

abbrev smallApex := SignatureNativeJointMappingPathFactorization.apexSmall (rightMap site g) smallOld smallRight

/-- The joint mapping-path factorization is chosen over the two
    actual native displayed families. -/
def chosen : Kan Cofibrations.original (rawProjection site g) :=
  simultaneousKan (leftMap site f) (rightMap site g) left.family.kan right.family.kan (uniformLeft site f marked)

def rawJointKan := jointKan (leftMap site f) (rightMap site g) (uniformLeft site f marked) right.family.kan

private def swap {A D : Context.{u}} : Map (Product A D) (Product D A) := ⟨Prod.swap, fun _ _ => rfl⟩

private def rawName : FamilyMap (snd Globular.{u} (site.input.space old.old)) (rawProjection site g) (Map.identityMap _) where
  value := (swap.thenMap old.name.value).thenMap (graph (rightMap site g))
  over := by
    intro d point
    change old.project.apply (((graph (rightMap site g)).thenMap (forget (rightMap site g))).apply
      (old.name.value.apply point.swap)) = point.2
    rw [graph_forget]
    exact old.name.over point.swap

/-- Reify the refined small display on the original apex parameter.
    Its recorded whole name is the strict graph image of the old name. -/
def apex : Model (attached site) :=
  nameModel site.input Globular.{u} old.old (rawProjection site g) (smallApex site g smallOld smallRight)
    (chosen site f g marked) (rawName site g)

abbrev rawLeft := refinedLeft (leftMap site f) (rightMap site g)
abbrev rawRight := refinedRight (rightMap site g)

private theorem left_reads :
    (rawName site g).value.thenMap (rawLeft site f g).value =
      (tensor (Map.identityMap Globular.{u}) (site.input.change f.display.old)).thenMap (swap.thenMap left.name.value) :=
  (congrArg (swap.thenMap old.name.value).thenMap (graph_left (leftMap site f) (rightMap site g))).trans
    (congrArg swap.thenMap f.reads)

private theorem right_reads :
    (rawName site g).value.thenMap (rawRight site g).value =
      (tensor (Map.identityMap Globular.{u}) (site.input.change g.display.old)).thenMap (swap.thenMap right.name.value) :=
  (congrArg (swap.thenMap old.name.value).thenMap (graph_right (rightMap site g))).trans
    (congrArg swap.thenMap g.reads)

/-- The actual strict left leg out of the reified globular model. -/
def leftLeg : Arrow (apex site f g marked smallOld smallRight) left :=
  nameArrow site.input Globular.{u} old.old (rawProjection site g) (smallApex site g smallOld smallRight)
    (chosen site f g marked) (rawName site g) f.display.old (rawLeft site f g) (left_reads site f g)

def rightLeg : Arrow (apex site f g marked smallOld smallRight) right :=
  nameArrow site.input Globular.{u} old.old (rawProjection site g) (smallApex site g smallOld smallRight)
    (chosen site f g marked) (rawName site g) g.display.old (rawRight site g) (right_reads site g)

theorem left_preserves : (leftLeg site f g marked smallOld smallRight).display.value.Preserves
    (apex site f g marked smallOld smallRight).family.kan left.family.kan :=
  nameArrow_preserves site.input Globular.{u} old.old (rawProjection site g) (smallApex site g smallOld smallRight)
    (chosen site f g marked) (rawName site g) f.display.old (rawLeft site f g) (left_reads site f g)
    (simultaneous_left (leftMap site f) (rightMap site g) left.family.kan right.family.kan (uniformLeft site f marked))

theorem right_preserves : (rightLeg site f g marked smallOld smallRight).display.value.Preserves
    (apex site f g marked smallOld smallRight).family.kan right.family.kan :=
  nameArrow_preserves site.input Globular.{u} old.old (rawProjection site g) (smallApex site g smallOld smallRight)
    (chosen site f g marked) (rawName site g) g.display.old (rawRight site g) (right_reads site g)
    (simultaneous_right (leftMap site f) (rightMap site g) left.family.kan right.family.kan (uniformLeft site f marked))

theorem left_marked : Marked (attached site) (leftLeg site f g marked smallOld smallRight) :=
  nameArrow_marked site.input Globular.{u} old.old (rawProjection site g) (smallApex site g smallOld smallRight)
    (chosen site f g marked) (rawName site g) f.display.old (rawLeft site f g) (left_reads site f g) marked.1
    (refinedLeftUniform (leftMap site f) (rightMap site g) (uniformLeft site f marked) right.family.kan)

abbrev nativeApex := (forgetPrefix site host converts globularWedge).obj (apex site f g marked smallOld smallRight)

abbrev nativeLeft := checkedArrow site host converts (leftLeg site f g marked smallOld smallRight)
abbrev nativeRight := checkedArrow site host converts (rightLeg site f g marked smallOld smallRight)

theorem nativeLeft_marked : (SignatureNativeCheckedTorusPrefix.installed site host converts).Marked
    (nativeLeft site host converts f g marked smallOld smallRight) :=
  (marked_prefix site host converts globularWedge (leftLeg site f g marked smallOld smallRight)).mpr
    (left_marked site f g marked smallOld smallRight)

/-- Both actual native arrows preserve the checker-selected whole
    horn seeds because they preserve the prescribed Kan choices. -/
abbrev left_horns := preserves_horns site host converts (leftLeg site f g marked smallOld smallRight)
  (left_preserves site f g marked smallOld smallRight)

abbrev right_horns := preserves_horns site host converts (rightLeg site f g marked smallOld smallRight)
  (right_preserves site f g marked smallOld smallRight)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPathReification
