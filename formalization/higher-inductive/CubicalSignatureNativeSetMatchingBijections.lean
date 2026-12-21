import CubicalSignatureNativeSetProfileRows

namespace NatCubical.Glue.Sections.SignatureNativeSetMatchingBijections

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSetTransportProfiles (discrete)
open SignatureNativeSetProfileModels (SetEndpoints)
open SignatureNativeCodeLineTableMatching (matching matchingIso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A B : Context.{u}} {D E : Type u} {base : Map A B}
  (f : FamilyMap (discrete A D).family.projection (discrete B E).family.projection base)

/-- The actual arrow on labels over the original arity cube. -/
def onFibre {d : Nat} (p : A.At d) : D → E :=
  fun value => (f.value.apply ⟨p, value⟩).2

abbrev Bijections :=
  ∀ {d : Nat} (p : A.At d), Function.Injective (onFibre f p) ∧ Function.Surjective (onFibre f p)

theorem onFibre_restrict {d e : Nat} (p : A.At d) (sub : BoundSides.CubeSub d e) :
    onFibre f (A.restrict p sub) = onFibre f p := by
  funext value
  exact (congrArg (fun q : (discrete B E).family.total.At e => q.2) (f.value.natural ⟨p, value⟩ sub)).symm

/-- Any vertex of a cube reads exactly the same label function. -/
theorem bijectionsAtVertices :
    Bijections f ↔ ∀ p : A.At 0, Function.Injective (onFibre f p) ∧ Function.Surjective (onFibre f p) := by
  refine ⟨fun h p => h p, fun h {d} p => ?_⟩
  let vertex : BoundSides.CubeSub d 0 := fun _ => .bottom
  exact (onFibre_restrict f p vertex) ▸ h (A.restrict p vertex)

private theorem matching_injective (uniform : UniformFillers (over := matching f) Cofibrations.original)
    {d : Nat} : Function.Injective (@(matching f).apply d) := by
  intro p q same
  let contract := uniform.contractedFibres
  have baseEq := congrArg (fun x => x.val.2) same
  have payload (x : (discrete A D).family.total.At d) :
      x.2 = (contract.centre.apply ((matching f).apply x)).2 := by
    have hi : (contract.line x).2 = x.2 :=
      congrArg (fun e : (discrete A D).family.total.At d => e.2) (contract.upper x)
    have lo : (contract.line x).2 = (contract.centre.apply ((matching f).apply x)).2 :=
      congrArg (fun e : (discrete A D).family.total.At d => e.2) (contract.lower x)
    exact hi.symm.trans lo
  exact Sigma.ext baseEq (heq_of_eq ((payload p).trans
    ((congrArg (fun x => (contract.centre.apply x).2) same).trans (payload q).symm)))

/-- Original uniform relative fillers of a discrete map force
literal fibrewise bijections, even if the base map is noninvertible. -/
theorem bijectionsOfUniform (uniform : UniformFillers (over := matching f) Cofibrations.original) :
    Bijections f := by
  intro d p
  constructor
  · intro x y equal
    let here : (discrete A D).family.total.At d := ⟨p, x⟩
    let there : (discrete A D).family.total.At d := ⟨p, y⟩
    have output : f.value.apply here = f.value.apply there :=
      Sigma.ext ((f.over here).trans (f.over there).symm) (heq_of_eq equal)
    have comparable : (matching f).apply here = (matching f).apply there :=
      Subtype.ext (Prod.ext output rfl)
    exact congrArg (fun e : (discrete A D).family.total.At d => e.2) (matching_injective f uniform comparable)
  · intro label
    let goal : (base.pullback (discrete B E).family.projection).At d := ⟨(⟨base.apply p, label⟩, p), rfl⟩
    let original := uniform.contractedFibres.centre.apply goal
    have reads := uniform.contractedFibres.sectionAt goal
    have sameBase : original.1 = p := congrArg (fun t => t.val.2) reads
    have atLabel := congrArg (fun t => t.val.1.2) reads
    exact ⟨original.2, (congrArg (fun q => onFibre f q original.2) sameBase).symm.trans atLabel⟩

private def fromBijections (bijective : Bijections f) : f.Lift where
  lift p point _ := ⟨p, Classical.choose ((bijective p).2 point.2)⟩
  lift_parameter _ _ _ := rfl
  lift_value p point over := Sigma.ext ((f.over _).trans over.symm)
    (heq_of_eq (Classical.choose_spec ((bijective p).2 point.2)))
  ext {d} {first next} baseSame valueSame := by
    obtain ⟨base, left⟩ := first
    obtain ⟨other, right⟩ := next
    change base = other at baseSame
    subst other
    exact Sigma.ext rfl (heq_of_eq ((bijective base).1
      (congrArg (fun e : (discrete B E).family.total.At d => e.2) valueSame)))

/-- Fibrewise bijection yields original uniform relative fillers,
using the strict inverse of the entire matching map. -/
def uniformOfBijections (bijective : Bijections f) :
    UniformFillers (over := matching f) Cofibrations.original :=
  let chart := matchingIso f (fromBijections f bijective)
  UniformFillers.retract (larger := Map.identityMap _) {
    intoDomain := chart.forward
    backDomain := chart.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := chart.forward_backward
    domainCancel := chart.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity _ Cofibrations.original)

theorem matching_uniform_iff : Nonempty (UniformFillers (over := matching f) Cofibrations.original) ↔ Bijections f :=
  ⟨fun ⟨uniform⟩ => bijectionsOfUniform f uniform, fun h => ⟨uniformOfBijections f h⟩⟩

section Earlier

variable {K : Context.{u}} {P : Prefix K} {S : Shape P.paths} (E : SetEndpoints S)

/-- The hypothesis used for the original moving-set comparison
amounts exactly to bijection on each lower label fibre of an earlier
marked arrow. The old arity map itself need not be invertible. -/
theorem lowerFills_iff :
    Nonempty (SignatureNativeSetProfileRows.LowerFills E) ↔
      ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → Bijections (E.change false f) :=
  ⟨fun ⟨fill⟩ {_ _} f mark => bijectionsOfUniform _ (fill f mark),
    fun proof => ⟨fun f mark => uniformOfBijections _ (proof f mark)⟩⟩

theorem lowerFills_iff_vertices :
    Nonempty (SignatureNativeSetProfileRows.LowerFills E) ↔
      ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → ∀ p : (S.space X).At 0,
        Function.Injective (onFibre (E.change false f) p) ∧ Function.Surjective (onFibre (E.change false f) p) := by
  rw [lowerFills_iff]
  exact ⟨fun h {_ _} f mark => (bijectionsAtVertices (E.change false f)).mp (h f mark),
    fun h {_ _} f mark => (bijectionsAtVertices (E.change false f)).mpr (h f mark)⟩

end Earlier

end
end NatCubical.Glue.Sections.SignatureNativeSetMatchingBijections
