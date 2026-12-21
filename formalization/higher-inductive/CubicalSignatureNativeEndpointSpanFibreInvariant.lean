import CubicalSignatureNativeEndpointSpanHypercovers

namespace NatCubical.Glue.Sections.SignatureNativeEndpointSpanFibreInvariant

open SignatureIdentityCompiler (Context)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove spans)
open SignatureNativeEndpointSpanHypercovers (marks)
open SignatureNativeUniverseRoofs (Model)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection.Localization (category descend)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {d : Nat}
  (endpoints : ∀ side, (ends side).family.total.At d)

/-- Existence of a cube with the two prescribed strict endpoint images. -/
def Realizes (span : EndpointSpan ends) : Prop :=
  ∃ point : span.apex.family.total.At d, ∀ side, (span.leg side).value.apply point = endpoints side

private def truths : SortCategory where
  Obj := Prop
  Hom first next := PLift (first → next)
  id _ := ⟨id⟩
  thenDo first next := ⟨next.down ∘ first.down⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private theorem forward {X Y : EndpointSpan ends} (f : SpanMove ends X Y) : Realizes endpoints X → Realizes endpoints Y :=
  fun ⟨point, signed⟩ => ⟨f.value.value.apply point, fun side =>
    (congrArg (fun map => map.value.apply point) (f.commutes side)).trans (signed side)⟩

private def strict : Functor (spans ends) truths where
  obj := Realizes endpoints
  map f := ⟨forward endpoints f⟩
  map_id _ := @Subsingleton.elim (PLift (_ → _)) inferInstance _ _
  map_comp _ _ := @Subsingleton.elim (PLift (_ → _)) inferInstance _ _

private def inverse {X Y : EndpointSpan ends} (f : SpanMove ends X Y) (marked : marks f) :
    Inverse ((strict endpoints).map f) where
  inv := ⟨fun ⟨point, signed⟩ =>
    let lift := (Classical.choice marked).contractedFibres
    let before := lift.centre.apply point
    ⟨before, fun side => (congrArg (fun map => map.value.apply before) (f.commutes side)).symm.trans
      ((congrArg (Y.leg side).value.apply (lift.sectionAt point)).trans (signed side))⟩⟩
  forward_inv := @Subsingleton.elim (PLift (_ → _)) inferInstance _ _
  inv_forward := @Subsingleton.elim (PLift (_ → _)) inferInstance _ _

abbrev Localized (ends : Bool → Model A) := category (D := spans ends) marks

/-- A word of original span refinements and inverted apex covers still
    propagates existence of the exact strict two-endpoint fibre. -/
theorem ofArrow {X Y : EndpointSpan ends} (arrow : (Localized ends).Hom X Y) :
    Realizes endpoints X → Realizes endpoints Y :=
  ((descend marks (strict endpoints) (fun {_ _} f marked => inverse endpoints f marked)).map arrow).down

end
end NatCubical.Glue.Sections.SignatureNativeEndpointSpanFibreInvariant
