import CubicalSignatureNativeVerticalEndpointRigidity
import CubicalSignatureBrownRelativeLimitKan
import CubicalSignatureNativePrefixDirectedBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeLocalSystemKan

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixDirectedSlice (isoOfBijective)
open SignatureNativeVerticalEndpointRigidity (VerticalEndpointsEqual)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint relativeLower)
open BrownDenominators (UniformFillers)
open BrownRelativeLimitKan (kanOfLowerUniform)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} (F : Displayed.{u+1,u} A)

/-- Each selected lower value determines a unique whole lift over a
given base path. This condition holds for any strict displayed
local system whose restriction functions are bijections. -/
abbrev LowerBijections :=
  ∀ {d : Nat} (base : A.At (d+1)),
    Function.Injective (fun v : F.fibre base => F.restrict v (CubeSub.close false)) ∧
      Function.Surjective (fun v : F.fibre base => F.restrict v (CubeSub.close false))

variable (fibres : LowerBijections F)

include fibres in
private theorem lower_injective {d : Nat} : Function.Injective (@(relativeLower F.projection).apply d) := by
  intro first next same
  obtain ⟨a, x⟩ := first
  obtain ⟨b, y⟩ := next
  have base : a = b := congrArg (fun p => p.val.2) same
  subst b
  have face : F.restrict x (CubeSub.close false) = F.restrict y (CubeSub.close false) :=
    eq_of_heq ((Sigma.ext_iff.mp (congrArg (fun p => p.val.1) same)).2)
  exact Sigma.ext rfl (heq_of_eq ((fibres a).1 face))

include fibres in
private theorem lower_surjective {d : Nat} : Function.Surjective (@(relativeLower F.projection).apply d) := by
  rintro ⟨⟨⟨point, value⟩, base⟩, reads⟩
  change A.restrict base (CubeSub.close false) = point at reads
  subst point
  obtain ⟨original, agrees⟩ := (fibres base).2 value
  exact ⟨⟨base, original⟩, Subtype.ext (Prod.ext (Sigma.ext rfl (heq_of_eq agrees)) rfl)⟩

/-- The actual relative lower evaluation is a strict isomorphism
on all original cubes. -/
def lowerIso : Iso (paths F.total) ((endpoint A false).pullback F.projection) :=
  isoOfBijective (relativeLower F.projection) (fun _ => ⟨lower_injective F fibres, lower_surjective F fibres⟩)

def lowerUniform : UniformFillers (over := relativeLower F.projection) Cofibrations.original :=
  let chart := lowerIso F fibres
  UniformFillers.retract (larger := Map.identityMap _) {
    intoDomain := chart.forward
    backDomain := chart.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := chart.forward_backward
    domainCancel := chart.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity _ Cofibrations.original)

/-- Literal relative lift uniqueness supplies chosen CCHM Kan
operations on the original local system, without changing its
display. -/
def fibrant : Fibrant.{u+1,u} A :=
  ⟨F, kanOfLowerUniform (lowerUniform F fibres)⟩

include fibres in
/-- A vertical path is equal to the degeneracy of its original
lower value. Consequently its two endpoints are strictly equal. -/
theorem rigid : VerticalEndpointsEqual F.projection := by
  intro d line base over
  let point := F.total.restrict line (CubeSub.close false)
  have pointBase : point.1 = base :=
    (congrArg (A.restrict · (CubeSub.close false)) over).trans (restrict_weaken_close A base false)
  let constant := F.total.restrict point CubeSub.weaken
  have equal : line = constant := lower_injective F fibres (Subtype.ext (Prod.ext
    (restrict_weaken_close F.total point false).symm
    (over.trans (congrArg (A.restrict · CubeSub.weaken) pointBase.symm))))
  exact (congrArg (F.total.restrict · (CubeSub.close true)) equal).trans
    (restrict_weaken_close F.total point true) |>.symm

end
end NatCubical.Glue.Sections.SignatureNativeLocalSystemKan
