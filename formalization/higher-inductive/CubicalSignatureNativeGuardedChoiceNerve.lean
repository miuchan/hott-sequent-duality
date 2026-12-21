import CubicalSignatureNativeGuardedRefinementChoices

namespace NatCubical.Glue.Sections.SignatureNativeGuardedChoiceNerve

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow EarlierRoof GuardedRoof Choices Apex choiceApex forgetRoof forgetRefinement)
open SignatureNativeGuardedRefinementChoices (inputMap Compatible ofCompatible refinementAtZero refinementAtZero_reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport (ChoiceIso)
open SignatureAlgebraMapCubes (Parameters time forget)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule)

/-- The exterior cubical degree records the whole family of choices
    over each original earlier roof, including its two strict legs. -/
abbrev Object (degree : Nat) := Σ roof : EarlierRoof source target, (Choices source target roof).At degree

variable {source target} {degree : Nat}

structure Refinement (before after : Object source target degree) where
  old : Cocycle.Refinement old.Marked before.1 after.1
  preserves : before.2.val.2.thenMap (entry.change old.value).value = (inputMap old degree).thenMap after.2.val.2

namespace Refinement

variable {before after last : Object source target degree}

theorem ext {one next : Refinement before after} (same : one.old.value = next.old.value) : one = next := by
  cases one
  cases next
  cases Cocycle.Refinement.ext old.Marked same
  rfl

theorem heq_of_old {first₁ next₁ first₂ next₂ : Object source target degree}
    (start : first₁ = first₂) (finish : next₁ = next₂)
    {one : Refinement first₁ next₁} {next : Refinement first₂ next₂}
    (same : HEq one.old.value next.old.value) : HEq one next := by
  cases start
  cases finish
  exact heq_of_eq (ext (eq_of_heq same))

private theorem parameter_id (object : Object source target degree) :
    inputMap (Cocycle.Refinement.identity old.Marked object.1) degree = Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (rule.input.change_id object.1.apex)) rfl

def id (object : Object source target degree) : Refinement object object where
  old := Cocycle.Refinement.identity old.Marked object.1
  preserves := (congrArg object.2.val.2.thenMap (entry.map_id object.1.apex)).trans
    (congrArg (fun map => map.thenMap object.2.val.2) (parameter_id object)).symm

private theorem parameter_comp (first : Refinement before after) (next : Refinement after last) :
    inputMap (Cocycle.Refinement.compose old.Marked first.old next.old) degree =
      (inputMap first.old degree).thenMap (inputMap next.old degree) :=
  Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (rule.input.change_comp first.old.value next.old.value)) rfl

def compose (first : Refinement before after) (next : Refinement after last) : Refinement before last where
  old := Cocycle.Refinement.compose old.Marked first.old next.old
  preserves := (congrArg before.2.val.2.thenMap (entry.map_comp first.old.value next.old.value)).trans
    ((congrArg (fun map => map.thenMap (entry.change next.old.value).value) first.preserves).trans
      ((congrArg (inputMap first.old degree).thenMap next.preserves).trans
        (congrArg (fun map => map.thenMap last.2.val.2) (parameter_comp first next)).symm))

end Refinement

variable (source target) in
def category (degree : Nat) : SortCategory where
  Obj := Object source target degree
  Hom := Refinement
  id := Refinement.id
  thenDo := Refinement.compose
  id_then f := Refinement.ext (old.models.id_then f.old.value)
  then_id f := Refinement.ext (old.models.then_id f.old.value)
  assoc first next last := Refinement.ext (old.models.assoc first.old.value next.old.value last.old.value)

def forget (degree : Nat) : Functor (category source target degree)
    (Cocycle.category (D := old.models) old.Marked source.old target.old) where
  obj object := object.1
  map move := move.old
  map_id _ := rfl
  map_comp _ _ := rfl

variable {nextDegree : Nat} (sub : CubeSub degree nextDegree)

private def restrictObject (object : Object source target degree) : Object source target nextDegree :=
  ⟨object.1, (Choices source target object.1).restrict object.2 sub⟩

private def restrictMap {first next : Object source target degree} (move : Refinement first next) :
    Refinement (restrictObject sub first) (restrictObject sub next) where
  old := move.old
  preserves := congrArg (time (rule.input.space first.1.apex) sub).thenMap move.preserves

/-- Restrictions of the exterior coordinates commute with the original
    strict earlier refinement; only the named field cubes are reindexed. -/
def restrict : Functor (category source target degree) (category source target nextDegree) where
  obj := restrictObject sub
  map := restrictMap sub
  map_id _ := Refinement.ext rfl
  map_comp _ _ := Refinement.ext rfl

theorem restrict_id : restrict (source := source) (target := target) (CubeSub.identity : CubeSub degree degree) =
    Nerve.identity (category source target degree) := by
  have objects (object : Object source target degree) :
      (restrict CubeSub.identity).obj object = object :=
    Sigma.ext rfl (heq_of_eq ((Choices source target object.1).identity object.2))
  exact Functor.ext_pointwise objects (fun {a b} f => Refinement.heq_of_old (objects a) (objects b) HEq.rfl)

theorem restrict_comp {lastDegree : Nat} (next : CubeSub nextDegree lastDegree) :
    (restrict (source := source) (target := target) sub).comp (restrict next) = restrict (sub.thenDo next) := by
  have objects (object : Object source target degree) :
      ((restrict sub).comp (restrict next)).obj object = (restrict (sub.thenDo next)).obj object :=
    Sigma.ext rfl (heq_of_eq ((Choices source target object.1).compose object.2 sub next))
  exact Functor.ext_pointwise objects (fun {a b} f => Refinement.heq_of_old (objects a) (objects b) HEq.rfl)

theorem restrict_congruent {next : CubeSub degree nextDegree} (same : CubeEquivalent sub next) :
    restrict (source := source) (target := target) sub = restrict next := by
  have objects (object : Object source target degree) : (restrict sub).obj object = (restrict next).obj object :=
    Sigma.ext rfl (heq_of_eq ((Choices source target object.1).congruent object.2 same))
  exact Functor.ext_pointwise objects (fun {a b} f => Refinement.heq_of_old (objects a) (objects b) HEq.rfl)

variable (source target) in
/-- The original ordinal directions and independent exterior-cubical
    directions are both recorded, with the original strict refinements. -/
def nerve (length : Nat) : Context.{u} where
  At degree := Nerve.Simplex (category source target degree) length
  restrict value sub := Nerve.map (restrict sub) value
  identity value := congrArg (fun functor => Nerve.map functor value) restrict_id
  compose value first next := congrArg (fun functor => Nerve.map functor value) (restrict_comp first next)
  congruent := by
    intro fromRank toRank value first next same
    exact congrArg (fun functor => Nerve.map functor value) (restrict_congruent first same)

theorem nerve_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) (value : (nerve source target m).At degree) :
    Nerve.restrict ((nerve source target m).restrict value sub) shape =
      (nerve source target n).restrict (Nerve.restrict value shape) sub := rfl

section Zero

variable (source target) in
private abbrev strict := Cocycle.category (D := SignatureNativePrefixGuardedEndpoints.category rule)
  (fun {_ _} move => old.Marked move.old) source target

def readRoof (object : Object source target 0) : GuardedRoof source target :=
  ((choiceApex source target object.1).forward object.2).strictRoof

def read : Functor (category source target 0) (strict source target) where
  obj := readRoof
  map {first next} move := refinementAtZero move.old (ofCompatible move.old
    (⟨(first.2, next.2), move.preserves⟩ : Compatible move.old 0))
  map_id _ := Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category rule)
    (fun {_ _} f => old.Marked f.old) (Arrow.ext rfl)
  map_comp _ _ := Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category rule)
    (fun {_ _} f => old.Marked f.old) (Arrow.ext rfl)

def nameRoof (roof : GuardedRoof source target) : Object source target 0 :=
  ⟨forgetRoof source target roof, (choiceApex source target (forgetRoof source target roof)).backward (Apex.fromStrict roof)⟩

def name : Functor (strict source target) (category source target 0) where
  obj := nameRoof
  map {first _} move := ⟨forgetRefinement source target move,
    congrArg (SignatureAlgebraMapCubes.forget (rule.input.space first.apex.old) 0).thenMap move.value.preserves⟩
  map_id _ := Refinement.ext rfl
  map_comp _ _ := Refinement.ext rfl

theorem read_nameRoof (roof : GuardedRoof source target) : readRoof (nameRoof roof) = roof :=
  (congrArg Apex.strictRoof ((choiceApex source target (forgetRoof source target roof)).forward_back (Apex.fromStrict roof))).trans
    (Apex.strictRoof_fromStrict roof)

theorem name_readRoof (object : Object source target 0) : nameRoof (readRoof object) = object := by
  obtain ⟨roof, chosen⟩ := object
  exact Sigma.ext rfl (heq_of_eq ((congrArg (fun apex => (choiceApex source target roof).backward apex)
    (Apex.fromStrict_strictRoof ((choiceApex source target roof).forward chosen))).trans
      ((choiceApex source target roof).back_forward chosen)))

private theorem strict_heq {A B C D : GuardedRoof source target} (start : A = C) (finish : B = D)
    {one : (strict source target).Hom A B} {next : (strict source target).Hom C D}
    (same : HEq one.value.old next.value.old) : HEq one next := by
  cases start
  cases finish
  exact heq_of_eq (Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category rule)
    (fun {_ _} move => old.Marked move.old) (Arrow.ext (eq_of_heq same)))

theorem read_name : (name (source := source) (target := target)).comp read = Nerve.identity (strict source target) :=
  Functor.ext_pointwise read_nameRoof (fun {a b} _ => strict_heq (read_nameRoof a) (read_nameRoof b) HEq.rfl)

theorem name_read : (read (source := source) (target := target)).comp name = Nerve.identity (category source target 0) :=
  Functor.ext_pointwise name_readRoof
    (fun {a b} _ => Refinement.heq_of_old (name_readRoof a) (name_readRoof b) HEq.rfl)

/-- The objects in rank zero are exactly the original strict roofs,
    with inverse actual strict refinements recorded by `read` and `name`. -/
def originalObjects : ChoiceIso (Object source target 0) (GuardedRoof source target) where
  forward := readRoof
  backward := nameRoof
  back_forward := name_readRoof
  forward_back := read_nameRoof

end Zero

end
end NatCubical.Glue.Sections.SignatureNativeGuardedChoiceNerve
