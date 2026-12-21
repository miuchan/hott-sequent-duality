import CubicalSignatureLexicalTypeClosure
import CubicalPresheafPiBaseChange
import CubicalSignatureLocatedSourceReindex

namespace NatCubical.Glue.Sections.SignatureFormationProductReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeApplication (Over)

universe u

noncomputable section

variable {Γ Δ : Context.{u}}

/-- A formed type retains its actual chosen Kan operation at either
fibre size. -/
def chosenKan {Γ : Context.{u}} : (formation : Formed Γ) → Kan Cofibrations.original formation.projection
  | .small family => family.kan
  | .large family => family.kan

/-- A Cartesian comparison of formed types records the concrete total
map and its exact pullback lift. -/
structure Cartesian (change : Map Δ Γ) (old : Formed Γ) (next : Formed Δ) where
  map : FamilyMap next.projection old.projection change
  lift : map.Lift

/-- A Cartesian comparison can also preserve the actual chosen Kan
composition of both formed types. -/
structure Chart (change : Map Δ Γ) (old : Formed Γ) (next : Formed Δ)
    extends Cartesian change old next where
  preserves : map.Preserves (chosenKan next) (chosenKan old)

namespace Cartesian

variable {change : Map Δ Γ} {oldDomain : Fibrant.{u+1,u} Γ} {nextDomain : Fibrant.{u+1,u} Δ}
  (domains : Cartesian change (.small oldDomain) (.small nextDomain))
  {oldBody : Formed oldDomain.family.total} {nextBody : Formed nextDomain.family.total}
  (body : Cartesian domains.map.value oldBody nextBody)

/-- Cartesian domain and codomain charts induce a Cartesian
comparison of their actual dependent products. -/
def product :
    Cartesian change (Formed.product oldDomain oldBody) (Formed.product nextDomain nextBody) := by
  cases oldBody <;> cases nextBody <;>
    exact ⟨DependentProduct.productMap domains.map body.map domains.lift,
      DependentProduct.productLift domains.map body.map domains.lift body.lift⟩

/-- Cutting the formed dependent product commutes with the displayed
comparison on actual selected function and argument names. -/
theorem cut {Ω : Context.{u}} (parameters : Map Ω Δ)
    (first : Term Ω (Formed.product oldDomain oldBody).total)
    (next : Term Ω (Formed.product nextDomain nextBody).total)
    (firstOver : Over (Formed.product oldDomain oldBody).projection (parameters.thenMap change) first)
    (nextOver : Over (Formed.product nextDomain nextBody).projection parameters next)
    (oldArgument : Term Ω oldDomain.family.total) (nextArgument : Term Ω nextDomain.family.total)
    (oldAt : Over oldDomain.family.projection (parameters.thenMap change) oldArgument)
    (nextAt : Over nextDomain.family.projection parameters nextArgument)
    (namedFunction : next.name.thenMap (domains.product body).map.value = first.name)
    (namedArgument : nextArgument.name.thenMap domains.map.value = oldArgument.name) :
    (SignatureLargeApplication.apply parameters nextBody next nextOver nextArgument nextAt).name.thenMap body.map.value =
      (SignatureLargeApplication.apply (parameters.thenMap change) oldBody first firstOver oldArgument oldAt).name := by
  cases oldBody <;> cases nextBody
  all_goals
    apply Map.equal_of_apply_eq
    intro d point
    let fit := (nextAt point).trans (nextOver point).symm
    let map := (domains.product body).map
    let currentFunction := next.name.apply point
    let currentArgument := nextArgument.name.apply point
    have mappedFit : oldDomain.family.projection.apply (domains.map.value.apply currentArgument) =
        (map.value.apply currentFunction).1 :=
      (domains.map.over currentArgument).trans (congrArg change.apply fit)
    have sameFunction := congrArg (fun map => map.apply point) namedFunction
    have sameArgument := congrArg (fun map => map.apply point) namedArgument
    exact (DependentProduct.productMap_evaluate domains.map body.map domains.lift
      currentFunction currentArgument fit mappedFit).trans
      (DependentProduct.evaluate_eq sameFunction sameArgument mappedFit ((oldAt point).trans (firstOver point).symm))

end Cartesian

namespace Chart

def smallReindex (change : Map Δ Γ) (family : Fibrant.{u+1,u} Γ) :
    Chart change (.small family) (.small (family.reindex change)) :=
  ⟨⟨family.family.reindexFamilyMap change, family.family.reindexLift change⟩, family.reindex_preserves change⟩

def largeReindex (change : Map Δ Γ) (family : Fibrant.{u+1,u+1} Γ) :
    Chart change (.large family) (.large (family.reindex change)) :=
  ⟨⟨family.family.reindexFamilyMap change, family.family.reindexLift change⟩, family.reindex_preserves change⟩

private def smallOfReindex (change : Map Δ Γ) (first : Fibrant.{u+1,u} Γ)
    (next : Fibrant.{u+1,u} Δ) (same : first.reindex change = next) :
    Chart change (.small first) (.small next) :=
  same ▸ smallReindex change first

private theorem smallOfReindex_map (change : Map Δ Γ) (first : Fibrant.{u+1,u} Γ)
    (next : Fibrant.{u+1,u} Δ) (same : first.reindex change = next) :
    (smallOfReindex change first next same).map =
      first.family.realizedMap change (congrArg Fibrant.family same) := by
  cases same
  rfl

private def decodedName (change : Map Δ Γ) (first : Map Γ russellUniverse.{u})
    (next : Map Δ russellUniverse.{u}) (same : next = change.thenMap first) :
    Chart change (.small (Russell.decodeFibrant first)) (.small (Russell.decodeFibrant next)) :=
  smallOfReindex change _ _ ((Russell.decodeFibrant_reindex first change).trans
    (congrArg Russell.decodeFibrant same.symm))

/-- Compare the actual decoded positive domains when the checked
Russell name is transported along the base change. -/
def decoded (change : Map Δ Γ) (old : Term Γ russellUniverse.{u}) (next : Term Δ russellUniverse.{u})
    (code : next.name = change.thenMap old.name) : Chart change (Formed.decoded old) (Formed.decoded next) :=
  decodedName change old.name next.name code

variable {change : Map Δ Γ} {oldDomain : Fibrant.{u+1,u} Γ} {nextDomain : Fibrant.{u+1,u} Δ}
  (domains : Chart change (.small oldDomain) (.small nextDomain))
  {oldBody : Formed oldDomain.family.total} {nextBody : Formed nextDomain.family.total}
  (body : Chart domains.map.value oldBody nextBody)

/-- The Cartesian comparison preserves the product's chosen Kan
structure when both input comparisons preserve theirs. -/
def product :
    Chart change (Formed.product oldDomain oldBody) (Formed.product nextDomain nextBody) where
  toCartesian := domains.toCartesian.product body.toCartesian
  preserves := by
    cases oldBody <;> cases nextBody <;>
      exact DependentProduct.productMap_preserves domains.map body.map domains.lift domains.preserves body.preserves

end Chart

/-- The chosen family of an actual formed dependent product. Both
formation branches use the same product construction. -/
def productFamily (domain : Fibrant.{u+1,u} Γ) : Formed domain.family.total → Fibrant.{u+1,u+1} Γ
  | .small body => domain.pi body
  | .large body => domain.pi body

theorem productFamily_formed (domain : Fibrant.{u+1,u} Γ) (body : Formed domain.family.total) :
    Formed.product domain body = .large (productFamily domain body) := by
  cases body <;> rfl

namespace Chart

variable {change : Map Δ Γ} {oldDomain : Fibrant.{u+1,u} Γ} {nextDomain : Fibrant.{u+1,u} Δ}
  (domains : Chart change (.small oldDomain) (.small nextDomain))
  {oldBody : Formed oldDomain.family.total} {nextBody : Formed nextDomain.family.total}
  (body : Chart domains.map.value oldBody nextBody)

/-- The product chart gives a chosen-Kan isomorphism to the Cartesian
pullback of the old product family. -/
def productIso :
    FibrantIso (productFamily nextDomain nextBody) ((productFamily oldDomain oldBody).reindex change) := by
  cases oldBody <;> cases nextBody <;>
    exact Fibrant.reindexIso (domains.product body).map (domains.product body).lift (domains.product body).preserves

/-- Positive constructor binders use the actual decoded domain chart. -/
def positive {oldCode : Term Γ russellUniverse.{u}} {nextCode : Term Δ russellUniverse.{u}}
    (codes : nextCode.name = change.thenMap oldCode.name)
    {oldType : TypeForm (Russell.decodeFibrant oldCode.name).family.total}
    {nextType : TypeForm (Russell.decodeFibrant nextCode.name).family.total}
    (codomain : Chart ((decoded change oldCode nextCode codes).map.value) oldType.formed nextType.formed) :
    Chart change (TypeForm.inductiveProduct oldCode oldType).formed (TypeForm.inductiveProduct nextCode nextType).formed :=
  (decoded change oldCode nextCode codes).product codomain

/-- Large external binders use the displayed comparison of the two
externally checked domain families. -/
def external {oldType : TypeForm oldDomain.family.total} {nextType : TypeForm nextDomain.family.total}
    (codomain : Chart domains.map.value oldType.formed nextType.formed) :
    Chart change (TypeForm.externalProduct oldDomain oldType).formed (TypeForm.externalProduct nextDomain nextType).formed :=
  domains.product codomain

end Chart

namespace Cartesian

def decoded (change : Map Δ Γ) (old : Term Γ russellUniverse.{u}) (next : Term Δ russellUniverse.{u})
    (code : next.name = change.thenMap old.name) : Cartesian change (Formed.decoded old) (Formed.decoded next) :=
  (Chart.decoded change old next code).toCartesian

/-- Product formation and declaration scoping use the same
decoded-domain comparison, including when the checked terms have
different expression syntax. -/
theorem decoded_map (change : Map Δ Γ) (old : Term Γ russellUniverse.{u}) (next : Term Δ russellUniverse.{u})
    (codes : next.name = change.thenMap old.name) :
    (decoded change old next codes).map = SignatureLocatedSourceReindex.decodedSquare old next codes := by
  rcases next with ⟨nextName, nextExpr⟩
  change nextName = change.thenMap old.name at codes
  subst nextName
  exact Chart.smallOfReindex_map _ _ _ _

/-- Forming a positive dependent product only needs the Cartesian
comparison of the codomain along the actual decoded-domain chart. -/
def positive {change : Map Δ Γ} {oldCode : Term Γ russellUniverse.{u}} {nextCode : Term Δ russellUniverse.{u}}
    (codes : nextCode.name = change.thenMap oldCode.name)
    {oldType : TypeForm (Russell.decodeFibrant oldCode.name).family.total}
    {nextType : TypeForm (Russell.decodeFibrant nextCode.name).family.total}
    (codomain : Cartesian ((decoded change oldCode nextCode codes).map.value) oldType.formed nextType.formed) :
    Cartesian change (TypeForm.inductiveProduct oldCode oldType).formed (TypeForm.inductiveProduct nextCode nextType).formed :=
  (decoded change oldCode nextCode codes).product codomain

/-- An external host's Cartesian domain lift suffices for external
dependent product formation. -/
def external {change : Map Δ Γ} {oldDomain : Fibrant.{u+1,u} Γ} {nextDomain : Fibrant.{u+1,u} Δ}
    (domains : Cartesian change (.small oldDomain) (.small nextDomain))
    {oldType : TypeForm oldDomain.family.total} {nextType : TypeForm nextDomain.family.total}
    (codomain : Cartesian domains.map.value oldType.formed nextType.formed) :
    Cartesian change (TypeForm.externalProduct oldDomain oldType).formed (TypeForm.externalProduct nextDomain nextType).formed :=
  domains.product codomain

end Cartesian

end
end NatCubical.Glue.Sections.SignatureFormationProductReplay
