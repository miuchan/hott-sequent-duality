import CubicalSignaturePreservingRoofReduction
import CubicalSignatureInverseFlagFunctors

namespace NatCubical.Glue.Sections.SignaturePreservingRoofDiagrams

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open SignatureNativePullbackDescent (restricted forget)

universe u v w x

variable {C : SortCategory.{u,v}} {J : SortCategory.{w,x}} (mark good : ∀ {A B}, C.Hom A B → Prop)
  (identity : ∀ A, good (C.id A))
  (comp : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, good f → good g → good (C.thenDo f g))

private abbrev subcategory := restricted good identity (@comp)
private abbrev inherited {A B : (subcategory good identity (@comp)).Obj}
    (f : (subcategory good identity (@comp)).Hom A B) := mark f.val

variable {X Y : C.Obj} (D : Functor J (Cocycle.category mark X Y))
  (left : ∀ i, good (D.obj i).left) (right : ∀ i, good (D.obj i).right)
  (along : ∀ {i j} (e : J.Hom i j), good (D.map e).value)

private def roof (i : J.Obj) : Cocycle (@inherited _ mark good identity (@comp)) X Y :=
  ⟨(D.obj i).apex, ⟨(D.obj i).left, left i⟩, ⟨(D.obj i).right, right i⟩, (D.obj i).cover⟩

private def edge {i j : J.Obj} (e : J.Hom i j) :
    Cocycle.Refinement (@inherited _ mark good identity (@comp))
      (roof mark good identity (@comp) D left right i) (roof mark good identity (@comp) D left right j) :=
  ⟨⟨(D.map e).value, along e⟩, Subtype.ext (D.map e).left, Subtype.ext (D.map e).right⟩

/-- Retain all strict triangles of a roof diagram in the preserving
    subcategory once both roof legs and every refined arrow preserve. -/
def lift : Functor J (Cocycle.category (@inherited _ mark good identity (@comp)) X Y) where
  obj := roof mark good identity (@comp) D left right
  map := edge mark good identity (@comp) D left right (@along)
  map_id i := Cocycle.Refinement.ext (@inherited _ mark good identity (@comp))
    (Subtype.ext (congrArg Cocycle.Refinement.value (D.map_id i)))
  map_comp first next := Cocycle.Refinement.ext (@inherited _ mark good identity (@comp))
    (Subtype.ext (congrArg Cocycle.Refinement.value (D.map_comp first next)))

/-- Forgetting preservation proofs gives the original entire diagram. -/
theorem reads : (lift mark good identity (@comp) D left right (@along)).comp
    (SignatureGraphRoofPostcomparison.render (forget good identity (@comp)) (@inherited _ mark good identity (@comp))
      mark (fun {_ _} _ covered => covered) X Y) = D := by
  cases D
  rfl

end NatCubical.Glue.Sections.SignaturePreservingRoofDiagrams
