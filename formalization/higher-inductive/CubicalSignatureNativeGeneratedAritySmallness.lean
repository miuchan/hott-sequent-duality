import CubicalSignatureNativeSmallTableArities
import CubicalSignatureNativePrefixExactExpressions

namespace NatCubical.Glue.Sections.SignatureNativeGeneratedAritySmallness

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape indices totals)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeSmallTableArities (SlotsSmall sigma_small section_small_at fibres_small_of_total)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

/-- The size conditions for a generated expression refer to its reached
    model. A table uses the original external base and the fibres of its
    actual slots at restricted parameters. -/
def Bounds (X : C.Obj) : {S : Shape P} → Generated P S → Prop
  | _, .index => Small.{u} ((indices P).space X)
  | _, .total => Small.{u} ((totals P).space X)
  | _, .fixed K => Small.{u} K
  | _, .paths body => Bounds X body
  | _, .products _ children => ∀ j, Bounds X (children j)
  | _, .compatible _ _ left right _ => Bounds X left ∧ Bounds X right
  | _, .table (K := K) q _ body =>
    Small.{u} K ∧ (∀ {d : Nat} (parameter : K.At d), SlotsSmall.{u} q parameter) ∧ Bounds X body
  | _, .guard _ _ body => Bounds X body

private theorem function_small {J : Type u} {values : J → Type (u+1)}
    (each : ∀ j, SmallAt.{u,u+1} (values j)) : SmallAt.{u,u+1} ((j : J) → values j) := by
  let charts (j : J) := Classical.choice (each j)
  refine ⟨⟨(∀ j, (charts j).names), fun names j => (charts j).read (names j), ?_⟩⟩
  intro value
  exact ⟨fun j => (charts j).name (value j), funext fun j => (charts j).reads_name (value j)⟩

/-- Every generated native arity satisfying its reached size bounds
    has lower-universe presentations in all degrees. Compatibility and
    guards restrict small data without increasing its size. -/
theorem small (X : C.Obj) {S : Shape P} (derivation : Generated P S) (bounded : Bounds X derivation) :
    Small.{u} (S.space X) := by
  induction derivation with
  | index | total | fixed => exact bounded
  | paths _ body => exact fun d => body bounded (d+1)
  | products _ _ bodies => exact fun d => function_small (fun j => bodies j (bounded j) d)
  | compatible _ _ _ _ _ left right _ =>
    intro d
    exact SmallAt.of_injective Subtype.val (fun _ _ eq => Subtype.ext eq)
      ((left bounded.1 d).product (right bounded.2 d))
  | table q coordinate _ body =>
    intro d
    exact sigma_small (bounded.1 d) (fun parameter => section_small_at q (coordinate.map X) parameter
      (bounded.2.1 parameter) (fibres_small_of_total (coordinate.map X) (body bounded.2.2)))
  | guard _ _ _ body =>
    intro d
    exact SmallAt.of_injective Subtype.val (fun _ _ eq => Subtype.ext eq) (body bounded d)

end
end NatCubical.Glue.Sections.SignatureNativeGeneratedAritySmallness
