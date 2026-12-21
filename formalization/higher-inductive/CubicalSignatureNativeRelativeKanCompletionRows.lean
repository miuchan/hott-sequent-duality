import CubicalSignatureCubicalLeftMapsRealization
import CubicalSignatureNativeRelativeKanForward
import CubicalSignatureMarkedDiagramRows
import SyntacticCwFHammockRelativeRoundTrip

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanCompletionRows

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free seedUnit chosenKan)
open SignatureNativeRelativeKanForward (forward forward_seed forward_id forward_comp)
open SignatureCubicalLeftMapsRealization (relativeCompletionInverse)
open SignatureCubicalElementPushout (elementMap Weak)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock (Marking)
open SyntacticCwF.Hammock.RelativeRoundTrip (inverseOfUnits)

universe u v
noncomputable section

/-- A display varies in both its original cubical base and its
    original total presheaf. -/
structure Display where
  base : Context.{u}
  data : Object base

structure Arrow (X Y : Display.{u}) where
  base : Map X.base Y.base
  total : FamilyMap X.data.project Y.data.project base

namespace Arrow

variable {X Y Z : Display.{u}}

theorem ext {f g : Arrow X Y} (base : f.base = g.base) (total : f.total.value = g.total.value) : f = g := by
  cases f
  cases g
  cases base
  cases FamilyMap.equal_of_value_eq (fun point => congrArg (fun m => m.apply point) total)
  rfl

def identity (X : Display.{u}) : Arrow X X :=
  ⟨Map.identityMap X.base, FamilyMap.identityFamily X.data.project⟩

def thenDo (f : Arrow X Y) (g : Arrow Y Z) : Arrow X Z :=
  ⟨f.base.thenMap g.base, f.total.thenFamily g.total⟩

end Arrow

private abbrev arrows (X Y : Display.{u}) := ULift.{u+2} (Arrow X Y)

def original : SortCategory.{u+2,u+2} where
  Obj := Display
  Hom := arrows
  id X := ⟨Arrow.identity X⟩
  thenDo f g := ⟨f.down.thenDo g.down⟩
  id_then _ := congrArg ULift.up (Arrow.ext rfl rfl)
  then_id _ := congrArg ULift.up (Arrow.ext rfl rfl)
  assoc _ _ _ := congrArg ULift.up (Arrow.ext rfl rfl)

abbrev KanDisplay := {X : Display.{u} // Nonempty (Kan Cofibrations.original X.data.project)}

def fibrant : SortCategory.{u+2,u+2} where
  Obj := KanDisplay
  Hom X Y := arrows X.val Y.val
  id X := original.id X.val
  thenDo := original.thenDo
  id_then := original.id_then
  then_id := original.then_id
  assoc := original.assoc

def includeKan : Functor fibrant.{u} original.{u} where
  obj := Subtype.val
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

def completed (X : Display.{u}) : Display.{u} :=
  ⟨X.base, (free X.data).carrier⟩

def completedArrow {X Y : Display.{u}} (f : Arrow X Y) : Arrow (completed X) (completed Y) :=
  ⟨f.base, forward f.total⟩

def complete : Functor original.{u} fibrant.{u} where
  obj X := ⟨completed X, ⟨chosenKan X.data⟩⟩
  map f := ⟨completedArrow f.down⟩
  map_id X := congrArg ULift.up (Arrow.ext rfl (congrArg FamilyMap.value (forward_id X.data)))
  map_comp f g := congrArg ULift.up (Arrow.ext rfl (congrArg FamilyMap.value (forward_comp f.down.total g.down.total)))

/-- The original chosen unit keeps its base exactly and is strictly
    natural in arbitrary varying-base squares. -/
def unit : Transformation (Nerve.identity original.{u}) (complete.comp includeKan) where
  component X := ⟨⟨Map.identityMap X.base, ⟨(seedUnit X.data).val, fun point =>
    congrArg (fun m => m.apply point) (seedUnit X.data).property⟩⟩⟩
  natural f := congrArg ULift.up (Arrow.ext rfl (forward_seed f.down.total).symm)

private theorem weakIdentity (A : Context.{u}) : Weak (Map.identityMap A) := by
  have reads : elementMap (Map.identityMap A) = Simplicial.Map.identity _ :=
    congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id A)
  exact ⟨reads.symm ▸ nativeRealization.strictInverse (Simplicial.Map.identity _) (Simplicial.Map.identity _) rfl rfl⟩

private theorem weakComp {A B C : Context.{u}} (f : Map A B) (g : Map B C)
    (first : Weak f) (next : Weak g) : Weak (f.thenMap g) := by
  have reads : (elementMap f).thenMap (elementMap g) = elementMap (f.thenMap g) := rfl
  exact ⟨reads ▸ nativeRealization.composed (f := elementMap f) (g := elementMap g)
    (Classical.choice first) (Classical.choice next)⟩

abbrev WeakArrow {X Y : Display.{u}} (f : Arrow X Y) := Weak f.base ∧ Weak f.total.value

def originalMarks : Marking original.{u} where
  weak f := WeakArrow f.down
  identity X := ⟨weakIdentity X.base, weakIdentity X.data.total⟩
  compose {_ _ _} {f g} first next :=
    ⟨weakComp f.down.base g.down.base first.1 next.1, weakComp f.down.total.value g.down.total.value first.2 next.2⟩

def fibrantMarks : Marking fibrant.{u} where
  weak := originalMarks.weak
  identity X := originalMarks.identity X.val
  compose first next := originalMarks.compose first next

theorem unit_marked (X : Display.{u}) : originalMarks.weak (unit.component X) :=
  ⟨weakIdentity X.base, ⟨relativeCompletionInverse X.data⟩⟩

theorem complete_marked {X Y : Display.{u}} (f : original.Hom X Y) (mark : originalMarks.weak f) :
    fibrantMarks.weak (complete.map f) := by
  refine ⟨mark.1, ⟨?_⟩⟩
  let eval := nativeRealization.functor
  let source := elementMap (seedUnit X.data).val
  let target := elementMap (seedUnit Y.data).val
  let original := elementMap f.down.total.value
  let resolved := elementMap (forward f.down.total).value
  have reads : original.thenMap target = source.thenMap resolved :=
    congrArg elementMap (forward_seed f.down.total).symm
  have square := (eval.map_comp original target).symm.trans ((congrArg eval.map reads).trans (eval.map_comp source resolved))
  exact GuardedCarrierReflection.InvertibleSquare.bottom square
    (relativeCompletionInverse X.data) (relativeCompletionInverse Y.data) (Classical.choice mark.2)

private def fibUnit : Transformation (Nerve.identity fibrant.{u}) (includeKan.comp complete) where
  component X := unit.component X.val
  natural f := unit.natural (includeKan.map f)

def row (J : SortCategory.{v,v}) :=
  SignatureMarkedDiagramRows.map J originalMarks.{u} fibrantMarks.{u} complete complete_marked

theorem row_restrict {I J : SortCategory.{v,v}} (restriction : Functor I J) :
    (row.{u,v} J).comp (SignatureMarkedDiagramRows.restrict J fibrantMarks.{u} restriction) =
      (SignatureMarkedDiagramRows.restrict J originalMarks.{u} restriction).comp (row.{u,v} I) :=
  SignatureMarkedDiagramRows.map_restrict _ _ _ _ _ restriction

/-- Relative Kan fibrant displays present the same realized marked
    classification rows as all cubical displays with varying bases.
    Both weak tests use the original cube-element realization. -/
def realizedRow (J : SortCategory.{v,v}) : Inverse (nativeRealization.nerveFunctor.map (row.{u,v} J)) :=
  SignatureMarkedDiagramRows.realizedInverse J originalMarks.{u} fibrantMarks.{u}
    (F := complete) (G := includeKan) complete_marked (fun _ marked => marked)
    unit unit_marked fibUnit (fun X => unit_marked X.val)

/-- The same units give an actual inverse on every reduced hammock
    mapping space after native realization. -/
def realizedHammock (X Y : Display.{u}) :
    Inverse (nativeRealization.functor.map
      (SyntacticCwF.Hammock.mapMappingSpace fibrantMarks.{u} complete complete_marked X Y)) :=
  inverseOfUnits nativeRealization originalMarks.{u} fibrantMarks.{u} complete includeKan
    complete_marked (fun _ marked => marked) unit unit_marked fibUnit (fun X => unit_marked X.val) X Y

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanCompletionRows
