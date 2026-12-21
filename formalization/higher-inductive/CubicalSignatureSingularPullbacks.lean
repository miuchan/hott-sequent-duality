import CubicalSignatureCubicalSingularSlices

namespace NatCubical.Glue.Sections.SignatureSingularPullbacks

open SignatureIdentityCompiler (Context)
open SignatureCubicalElementsAdjunction (singular singularMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDependentSections (pullback left right)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u
noncomputable section

variable {E A B : Simplicial.{u+1}} (q : Simplicial.Map E B) (g : Simplicial.Map A B)

private abbrev P := pullback q g
private abbrev Q := (singularMap q).pullback (singularMap g)

private def split : Map (singular (P q g)) (Q q g) where
  apply x := ⟨(x.thenMap (right q g), x.thenMap (left q g)), Simplicial.Map.ext fun z => (x.apply z).property⟩
  natural _ _ := rfl

private def join : Map (Q q g) (singular (P q g)) where
  apply x :=
    ⟨fun y => ⟨(x.val.2.apply y, x.val.1.apply y), congrArg (fun m => m.apply y) x.property⟩,
      fun a y => Subtype.ext (Prod.ext (x.val.2.natural a y) (x.val.1.natural a y))⟩
  natural _ _ := Simplicial.Map.ext fun _ => Subtype.ext rfl

/-- Singular families preserve strict pullbacks, with their original
    two projections. The isomorphism acts probe by probe on whole maps. -/
def comparison : Iso (singular (P q g)) (Q q g) where
  forward := split q g
  backward := join q g
  backward_forward _ := Simplicial.Map.ext fun _ => Subtype.ext rfl
  forward_backward _ := rfl

theorem comparison_parameter :
    (comparison q g).forward.thenMap ((singularMap q).pullbackProjection (singularMap g)) =
      singularMap (right q g) :=
  rfl

theorem comparison_total :
    (comparison q g).forward.thenMap ((singularMap q).pullbackForget (singularMap g)) =
      singularMap (left q g) :=
  rfl

end
end NatCubical.Glue.Sections.SignatureSingularPullbacks
