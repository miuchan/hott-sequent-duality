import CubicalSignatureNativeSmallKanForward
import CubicalSignatureNativeSmallGuardedCellCompletion

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCompletionForward

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixGuardedCellAttachment (includeGuard guardValue oldLeg newLeg base index)
open SignatureNativePrefixCellAttachment (descend ext glue)
open SignatureNativeSaturatedGuardedCells (raw seedName cellName)
open SignatureNativePrefixGuardedCellFree (seedUnit cellUnit)
open SignatureNativeRelativeKanCompletion (free chosen chosenKan)
open SignatureNativeRelativeKanForward (forward forward_seed forward_fillers forward_kan KeepsFillers
  forward_unique forward_id forward_comp forward_congr)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallGuardedCellCompletion (replacement attachment_small)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion)
  {X Y Z : C.Obj}

section Literal

variable (f : C.Hom X Y)

private theorem glued :
    (guardValue rule X).thenMap ((entry.change f).value.thenMap (oldLeg rule Y)) =
      (includeGuard rule X).thenMap ((rule.input.change f).thenMap (newLeg rule Y)) :=
  (congrArg (fun map => map.thenMap (oldLeg rule Y)) (rule.boundary.natural f)).trans
    ((congrArg (rule.guard.change f).thenMap (glue (includeGuard rule Y) (guardValue rule Y))).trans
      (congrArg (fun map => map.thenMap (newLeg rule Y)) (rule.includeGuard.natural f).symm))

/-- An earlier arrow maps the raw pushout by the original result
    family map on the seed and the original arity map on the new cell. -/
def rawMap : FamilyMap (base rule X) (base rule Y) (D.change f) where
  value := descend (includeGuard rule X) (guardValue rule X)
    ((entry.change f).value.thenMap (oldLeg rule Y))
    ((rule.input.change f).thenMap (newLeg rule Y)) (glued rule f)
  over point := by
    have square : (descend (includeGuard rule X) (guardValue rule X)
        ((entry.change f).value.thenMap (oldLeg rule Y)) ((rule.input.change f).thenMap (newLeg rule Y))
          (glued rule f)).thenMap (base rule Y) = (base rule X).thenMap (D.change f) := by
      apply ext (includeGuard rule X) (guardValue rule X)
      · exact Map.equal_of_apply_eq (entry.change f).over
      · exact (rule.result.natural f).symm
    exact congrArg (fun name => name.apply point) square

theorem raw_seed :
    (oldLeg rule X).thenMap (rawMap rule f).value = (entry.change f).value.thenMap (oldLeg rule Y) := rfl

theorem raw_cell :
    (newLeg rule X).thenMap (rawMap rule f).value = (rule.input.change f).thenMap (newLeg rule Y) := rfl

theorem raw_id (X : C.Obj) : (rawMap rule (C.id X)).value = Map.identityMap _ := by
  apply ext (includeGuard rule X) (guardValue rule X)
  · exact congrArg (fun name => name.thenMap (oldLeg rule X)) (entry.map_id X)
  · exact congrArg (fun name => name.thenMap (newLeg rule X)) (rule.input.change_id X)

theorem raw_comp (g : C.Hom Y Z) :
    (rawMap rule (C.thenDo f g)).value = (rawMap rule f).value.thenMap (rawMap rule g).value := by
  apply ext (includeGuard rule X) (guardValue rule X)
  · exact (congrArg (fun name => name.thenMap (oldLeg rule Z)) (entry.map_comp f g)).trans
      ((congrArg (entry.change f).value.thenMap (raw_seed rule g)).trans
        (congrArg (fun name => name.thenMap (rawMap rule g).value) (raw_seed rule f))).symm
  · exact (congrArg (fun name => name.thenMap (newLeg rule Z)) (rule.input.change_comp f g)).trans
      ((congrArg (rule.input.change f).thenMap (raw_cell rule g)).trans
        (congrArg (fun name => name.thenMap (rawMap rule g).value) (raw_cell rule f))).symm

/-- Map the literal completed guarded attachment over the given old
    arrow. The choice preserves every whole original box filler. -/
def completedMap :
    FamilyMap (free (raw rule X)).carrier.project (free (raw rule Y)).carrier.project (D.change f) :=
  forward (X := raw rule X) (Y := raw rule Y) (rawMap rule f)

theorem completed_seed :
    (seedName rule X).thenMap (completedMap rule f).value = (entry.change f).value.thenMap (seedName rule Y) :=
  (congrArg (oldLeg rule X).thenMap (forward_seed (X := raw rule X) (Y := raw rule Y) (rawMap rule f))).trans
    (congrArg (fun name => name.thenMap (SignatureNativeRelativeKanCompletion.seedUnit (raw rule Y)).val) (raw_seed rule f))

theorem completed_cell :
    (cellName rule X).thenMap (completedMap rule f).value = (rule.input.change f).thenMap (cellName rule Y) :=
  (congrArg (newLeg rule X).thenMap (forward_seed (X := raw rule X) (Y := raw rule Y) (rawMap rule f))).trans
    (congrArg (fun name => name.thenMap (SignatureNativeRelativeKanCompletion.seedUnit (raw rule Y)).val) (raw_cell rule f))

theorem completed_fillers :
    KeepsFillers (completedMap rule f) (chosen (raw rule X)) (chosen (raw rule Y)) :=
  forward_fillers (X := raw rule X) (Y := raw rule Y) (rawMap rule f)

theorem completed_kan :
    (completedMap rule f).Preserves (chosenKan (raw rule X)) (chosenKan (raw rule Y)) :=
  forward_kan (X := raw rule X) (Y := raw rule Y) (rawMap rule f)

theorem completed_unique (other : FamilyMap (free (raw rule X)).carrier.project
    (free (raw rule Y)).carrier.project (D.change f))
    (old : (seedName rule X).thenMap other.value = (entry.change f).value.thenMap (seedName rule Y))
    (cell : (cellName rule X).thenMap other.value = (rule.input.change f).thenMap (cellName rule Y))
    (chosen : KeepsFillers other (chosen (raw rule X)) (chosen (raw rule Y))) :
    other = completedMap rule f := by
  apply forward_unique (X := raw rule X) (Y := raw rule Y) (rawMap rule f) other _ chosen
  exact ext (includeGuard rule X) (guardValue rule X) old cell

theorem completed_id (X : C.Obj) : (completedMap rule (C.id X)).value = Map.identityMap _ :=
  (forward_congr (X := raw rule X) (Y := raw rule X) (D.change_id X) (rawMap rule (C.id X)) (FamilyMap.identityFamily (base rule X))
    (raw_id rule X)).trans (congrArg FamilyMap.value (forward_id (raw rule X)))

theorem completed_comp (g : C.Hom Y Z) :
    (completedMap rule (C.thenDo f g)).value = (completedMap rule f).value.thenMap (completedMap rule g).value :=
  (forward_congr (X := raw rule X) (Y := raw rule Z) (D.change_comp f g) (rawMap rule (C.thenDo f g))
    ((rawMap rule f).thenFamily (rawMap rule g)) (raw_comp rule f g)).trans
      (congrArg FamilyMap.value (forward_comp (X := raw rule X) (Y := raw rule Y) (Z := raw rule Z) (rawMap rule f) (rawMap rule g)))

end Literal

section Small

/-- Map two small guarded completions. Smallness is needed at the
    actual source and target of this arrow. -/
def smallMapAt (sourceBase : Small.{u} (D.space X)) (sourceInput : Small.{u} (rule.input.space X))
    (targetBase : Small.{u} (D.space Y)) (targetInput : Small.{u} (rule.input.space Y)) (f : C.Hom X Y) :
    FamilyMap (replacement rule X sourceBase sourceInput).family.family.projection
      (replacement rule Y targetBase targetInput).family.family.projection (D.change f) :=
  SignatureNativeSmallKanForward.forward (X := raw rule X) (Y := raw rule Y)
    sourceBase (attachment_small rule X sourceBase sourceInput)
    targetBase (attachment_small rule Y targetBase targetInput) (rawMap rule f)

variable (smallBase : ∀ X, Small.{u} (D.space X)) (smallInput : ∀ X, Small.{u} (rule.input.space X))

abbrev small (X : C.Obj) := replacement rule X (smallBase X) (smallInput X)

private abbrev size (X : C.Obj) := attachment_small rule X (smallBase X) (smallInput X)

variable (f : C.Hom X Y)

abbrev smallMap := smallMapAt rule (smallBase X) (smallInput X) (smallBase Y) (smallInput Y) f

private theorem small_unit :
    (small rule smallBase smallInput X).unitMap.value.thenMap (smallMap rule smallBase smallInput f).value =
      (rawMap rule f).value.thenMap (small rule smallBase smallInput Y).unitMap.value :=
  SignatureNativeSmallKanForward.forward_seed (X := raw rule X) (Y := raw rule Y)
    (smallBase X) (size rule smallBase smallInput X) (smallBase Y) (size rule smallBase smallInput Y) (rawMap rule f)

theorem small_seed :
    (seedUnit rule X (small rule smallBase smallInput X)).thenMap (smallMap rule smallBase smallInput f).value =
      (entry.change f).value.thenMap (seedUnit rule Y (small rule smallBase smallInput Y)) :=
  (congrArg (oldLeg rule X).thenMap (small_unit rule smallBase smallInput f)).trans
    (congrArg (fun name => name.thenMap (small rule smallBase smallInput Y).unitMap.value) (raw_seed rule f))

theorem small_cell :
    (cellUnit rule X (small rule smallBase smallInput X)).thenMap (smallMap rule smallBase smallInput f).value =
      (rule.input.change f).thenMap (cellUnit rule Y (small rule smallBase smallInput Y)) :=
  (congrArg (newLeg rule X).thenMap (small_unit rule smallBase smallInput f)).trans
    (congrArg (fun name => name.thenMap (small rule smallBase smallInput Y).unitMap.value) (raw_cell rule f))

theorem small_kan :
    (smallMap rule smallBase smallInput f).Preserves (small rule smallBase smallInput X).family.kan
      (small rule smallBase smallInput Y).family.kan :=
  SignatureNativeSmallKanForward.forward_kan (X := raw rule X) (Y := raw rule Y)
    (smallBase X) (size rule smallBase smallInput X) (smallBase Y) (size rule smallBase smallInput Y) (rawMap rule f)

theorem small_id (X : C.Obj) :
    (smallMap rule smallBase smallInput (C.id X)).value = Map.identityMap _ :=
  (SignatureNativeSmallKanForward.forward_congr (X := raw rule X) (Y := raw rule X)
    (smallBase X) (size rule smallBase smallInput X) (smallBase X) (size rule smallBase smallInput X)
    (rawMap rule (C.id X)) (D.change_id X) (FamilyMap.identityFamily (base rule X)) (raw_id rule X)).trans
      (congrArg FamilyMap.value (SignatureNativeSmallKanForward.forward_id (X := raw rule X)
        (smallBase X) (size rule smallBase smallInput X)))

theorem small_comp (g : C.Hom Y Z) :
    (smallMap rule smallBase smallInput (C.thenDo f g)).value =
      (smallMap rule smallBase smallInput f).value.thenMap (smallMap rule smallBase smallInput g).value :=
  (SignatureNativeSmallKanForward.forward_congr (X := raw rule X) (Y := raw rule Z)
    (smallBase X) (size rule smallBase smallInput X) (smallBase Z) (size rule smallBase smallInput Z)
    (rawMap rule (C.thenDo f g)) (D.change_comp f g) ((rawMap rule f).thenFamily (rawMap rule g))
    (raw_comp rule f g)).trans (congrArg FamilyMap.value (SignatureNativeSmallKanForward.forward_comp
      (X := raw rule X) (Y := raw rule Y) (Z := raw rule Z)
      (smallBase X) (size rule smallBase smallInput X) (smallBase Y) (size rule smallBase smallInput Y) (rawMap rule f)
      (smallBase Z) (size rule smallBase smallInput Z) (rawMap rule g)))

/-- With small input and result charts at each model, the completed
    output is a covariant endpoint over the original result arity. -/
def endpoint : Endpoint D where
  family X := (small rule smallBase smallInput X).family
  change f := smallMap rule smallBase smallInput f
  map_id X := small_id rule smallBase smallInput X
  map_comp f g := small_comp rule smallBase smallInput f g

end Small

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCompletionForward
