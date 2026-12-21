import CubicalSignaturePreservingRoofDiagrams

namespace NatCubical.Glue.Sections.SignaturePreservingRoofFlagDiagrams

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open SignatureSubdivisionBoundaryAnchor (Flag category inverseShape)
open SignatureInverseFlagFunctors (Data functor map_proper)

set_option allowUnsafeReducibility true in
attribute [local reducible] category inverseShape

universe u v w

variable {V : Type w} {precedes : V → V → Prop} {C : SortCategory.{u,v}}
  (mark good : ∀ {A B}, C.Hom A B → Prop) (identity : ∀ A, good (C.id A))
  (comp : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, good f → good g → good (C.thenDo f g))
  {X Y : C.Obj} (D : SignatureInverseFlagFunctors.Data precedes (Cocycle.category mark X Y))
  (left : ∀ i, good (D.obj i).left) (right : ∀ i, good (D.obj i).right)
  (proper : ∀ {i j} (move : (inverseShape precedes).Edge i j), good (D.properMap move).value)

private theorem flag_ext {i j : Flag precedes} (lists : i.vertices = j.vertices) : i = j := by
  cases i
  cases j
  cases lists
  rfl

include identity proper in
private theorem maps_good {i j : Flag precedes} (move : (category precedes).Hom i j) :
    good ((functor D).map move).value := by
  by_cases strict : j.vertices.length < i.vertices.length
  · let edge : (inverseShape precedes).Edge i j := ⟨⟨move.down.down, strict⟩⟩
    rw [show (functor D).map move = D.properMap edge from map_proper D edge]
    exact proper edge
  · have same : i = j := flag_ext
      (move.down.down.eq_of_length (Nat.le_antisymm move.down.down.length_le (Nat.le_of_not_gt strict))).symm
    cases same
    have isIdentity : move = (category precedes).id i := Subsingleton.elim _ _
    rw [isIdentity, (functor D).map_id]
    exact identity (D.obj i).apex

/-- The complete flag diagram is preserving as soon as its two exterior
    maps and all of its proper refinements are preserving. -/
abbrev lift := SignaturePreservingRoofDiagrams.lift mark good identity (@comp) (functor D) left right
  (fun {_ _} move => maps_good mark good identity D (@proper) move)

theorem reads : (lift mark good identity (@comp) D left right (@proper)).comp
    (SignatureGraphRoofPostcomparison.render (SignatureNativePullbackDescent.forget good identity (@comp))
      (fun {_ _} f => mark f.val) mark (fun {_ _} _ checked => checked) X Y) = functor D :=
  SignaturePreservingRoofDiagrams.reads mark good identity (@comp) (functor D) left right
    (fun {_ _} move => maps_good mark good identity D (@proper) move)

end NatCubical.Glue.Sections.SignaturePreservingRoofFlagDiagrams
